import WeakTotalColoringMathlib.NibbleWitnesses
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import WeakTotalColoring.NibbleLocality

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

/-- The proposal and trial coordinates are separate coordinates, one
of each kind for every item. -/
structure RoundCoordinates.Separated (coordinates : RoundCoordinates I n) : Prop where
  proposals : Function.Injective coordinates.proposal
  trials : Function.Injective coordinates.trial
  disjoint : ∀ i j, coordinates.proposal i ≠ coordinates.trial j

private theorem filter_card_le_of_false (row : Finset I) (p : I → Prop)
    (absent : ∀ i, p i → False) (K : Nat) : (row.filter p).card ≤ K := by
  have he : row.filter p = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun hi => absent i hi.2
  rw [he, Finset.card_empty]
  exact Nat.zero_le _

private theorem filter_card_le_of_decidable {row : Finset I} {p : I → Prop}
    (d₁ d₂ : DecidablePred p) {K : Nat} (h : (@Finset.filter _ p d₁ row).card ≤ K) :
    (@Finset.filter _ p d₂ row).card ≤ K := by
  have he : d₁ = d₂ := funext fun _ => Subsingleton.elim _ _
  exact he ▸ h

variable (incident : I → Slot → Prop) (slots : I → Finset Slot)

/-- A fixed item can reach at most k times the maximum row codegree
by sharing one of its eligible slots. -/
theorem touchThrough_card_le (row : Finset I) (allowed : Slot → Prop) {k L : Nat}
    (complete : ∀ i z, incident i z → z ∈ slots i) (size : ∀ i, (slots i).card ≤ k)
    (through : ∀ z, allowed z → (row.filter (fun i => incident i z)).card ≤ L)
    (j : I) :
    (row.filter (fun i => touchThrough incident allowed i j)).card ≤ k * L := by
  let available := (slots j).filter allowed
  let throughAt := fun z => row.filter (fun i => incident i z)
  have subset : row.filter (fun i => touchThrough incident allowed i j) ⊆
      available.biUnion throughAt := by
    intro i hi
    obtain ⟨inRow, z, hz, hi, hj⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨complete j z hj, hz⟩,
      Finset.mem_filter.mpr ⟨inRow, hi⟩⟩
  exact (Finset.card_le_card subset).trans
    ((Finset.card_biUnion_le_card_mul available throughAt L
      (fun z hz => through z (Finset.mem_filter.mp hz).2)).trans
      (Nat.mul_le_mul_right L ((Finset.card_filter_le _ _).trans (size j))))

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)

/-- A slot-test coordinate is charged to at most kL row items. -/
theorem slotSupport_degree_le (separated : coordinates.Separated) (row : Finset I)
    (allowed : Slot → Prop) {k L : Nat}
    (complete : ∀ i z, incident i z → z ∈ slots i) (size : ∀ i, (slots i).card ≤ k)
    (through : ∀ z, allowed z → (row.filter (fun i => incident i z)).card ≤ L)
    (x : BitOutcome n) (c : Fin n) :
    (row.filter (fun i => slotSupport coordinates state incident allowed x i c)).card ≤ k * L := by
  by_cases h : ∃ j, c = coordinates.proposal j
  · obtain ⟨j, hj⟩ := h
    apply le_trans (Finset.card_le_card ?_)
      (touchThrough_card_le incident slots row allowed complete size through j)
    intro i hi
    obtain ⟨inRow, q, touch, _, hq⟩ := Finset.mem_filter.mp hi
    have eq : q = j := separated.proposals (hq.symm.trans hj)
    exact Finset.mem_filter.mpr ⟨inRow, eq ▸ touch⟩
  · apply filter_card_le_of_false
    rintro i ⟨j, _, _, hj⟩
    exact h ⟨j, hj⟩

/-- Each trial coordinate is charged to at most one item. A proposal
coordinate is charged only to its permitted conflict neighbours. -/
theorem trialSupport_degree_le (separated : coordinates.Separated) (row : Finset I)
    (allowed : I → Prop) {L : Nat}
    (through : ∀ j, allowed j → (row.filter (fun i => R.conflicts i j)).card ≤ L)
    (x : BitOutcome n) (c : Fin n) :
    (row.filter (fun i => trialSupport coordinates state allowed x i c)).card ≤ max 1 L := by
  by_cases ht : ∃ j, c = coordinates.trial j
  · obtain ⟨j, hj⟩ := ht
    have sub : row.filter (fun i => trialSupport coordinates state allowed x i c) ⊆ {j} := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hc, _⟩ | ⟨q, _, _, _, hc⟩
      · exact Finset.mem_singleton.mpr (separated.trials (hc.symm.trans hj))
      · exact (separated.disjoint q j (hc.symm.trans hj)).elim
    exact (Finset.card_le_card sub).trans (by simp)
  by_cases hp : ∃ j, c = coordinates.proposal j ∧ allowed j
  · obtain ⟨j, hj, allow⟩ := hp
    apply le_trans (Finset.card_le_card ?_) ((through j allow).trans (le_max_right 1 L))
    intro i hi
    obtain ⟨inRow, h⟩ := Finset.mem_filter.mp hi
    rcases h with ⟨hc, _⟩ | ⟨q, conflict, _, _, hq⟩
    · exact (ht ⟨i, hc⟩).elim
    · have eq : q = j := separated.proposals (hq.symm.trans hj)
      exact Finset.mem_filter.mpr ⟨inRow, eq ▸ conflict⟩
  · apply filter_card_le_of_false
    rintro i (⟨hc, _⟩ | ⟨q, _, allowed, _, hc⟩)
    · exact ht ⟨i, hc⟩
    · exact hp ⟨q, hc, allowed⟩

theorem support_union_degree_le (row : Finset I) (a b : I → Prop) {A B : Nat}
    (acap : (row.filter a).card ≤ A) (bcap : (row.filter b).card ≤ B) :
    (row.filter (fun i => a i ∨ b i)).card ≤ A + B := by
  have h : row.filter (fun i => a i ∨ b i) = row.filter a ∪ row.filter b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, and_or_left]
  rw [h]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add acap bcap)

/-- With at most Q live proposals per slot and per conflict
neighbourhood, each bit affects at most 1 + (k+1)Q proposed items. -/
theorem affectedProposal_degree_le (separated : coordinates.Separated) (items : Finset I)
    {k Q : Nat} (complete : ∀ i z, incident i z → z ∈ slots i)
    (size : ∀ i, (slots i).card ≤ k)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (x : BitOutcome n) (c : Fin n)
    (through : ∀ j, c = coordinates.proposal j → ∀ z ∈ slots j, (items.filter (fun i => incident i z ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q)
    (conflicts : ∀ j, c = coordinates.proposal j → (items.filter (fun i => R.conflicts j i ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q) :
    (items.filter (affectedProposal coordinates state x c)).card ≤ 1 + (k+1) * Q := by
  by_cases ht : ∃ j, c = coordinates.trial j
  · obtain ⟨j, hj⟩ := ht
    have sub : items.filter (affectedProposal coordinates state x c) ⊆ {j} := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2.2 with base | (trial | overlap)
      · exact (separated.disjoint i j (base.symm.trans hj)).elim
      · rcases trial with ⟨trial, _⟩ | ⟨q, _, _, _, proposal⟩
        · exact Finset.mem_singleton.mpr (separated.trials (trial.symm.trans hj))
        · exact (separated.disjoint q j (proposal.symm.trans hj)).elim
      · obtain ⟨q, _, _, _, proposal⟩ := overlap
        exact (separated.disjoint q j (proposal.symm.trans hj)).elim
    apply le_trans (Finset.card_le_card sub)
    simp
  by_cases hp : ∃ j, c = coordinates.proposal j
  · obtain ⟨j, hj⟩ := hp
    let conflictItems := items.filter (fun i => R.conflicts j i ∧
      state.Proposed (coordinates.input x).proposal i)
    let proposedAt := fun z => items.filter (fun i => incident i z ∧
      state.Proposed (coordinates.input x).proposal i)
    let intersectionItems := (slots j).biUnion proposedAt
    have sub : items.filter (affectedProposal coordinates state x c) ⊆
        ({j} ∪ conflictItems) ∪ intersectionItems := by
      intro i hi
      obtain ⟨inItems, proposed, base | (trial | overlap)⟩ := Finset.mem_filter.mp hi
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
          (Finset.mem_singleton.mpr (separated.proposals (base.symm.trans hj))))))
      · rcases trial with ⟨trial, _⟩ | ⟨q, conflict, _, _, proposal⟩
        · exact (ht ⟨i, trial⟩).elim
        · have eq : q = j := separated.proposals (proposal.symm.trans hj)
          exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
            (Finset.mem_filter.mpr ⟨inItems, R.conflicts_symm (eq ▸ conflict), proposed⟩))))
      · obtain ⟨q, _, shares, _, proposal⟩ := overlap
        have eq : q = j := separated.proposals (proposal.symm.trans hj)
        obtain ⟨z, hzi, hzj⟩ := (intersection i j).mp (eq ▸ shares)
        exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
          ⟨z, complete j z hzj, Finset.mem_filter.mpr ⟨inItems, hzi, proposed⟩⟩))
    have joinBound : intersectionItems.card ≤ k * Q :=
      (Finset.card_biUnion_le_card_mul _ _ Q (through j hj)).trans
        (Nat.mul_le_mul_right Q (size j))
    have singleBound : ({j} ∪ conflictItems).card ≤ 1 + Q :=
      (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add_left (conflicts j hj) 1)
    apply le_trans (Finset.card_le_card sub)
    apply (Finset.card_union_le _ _).trans
    calc
      _ ≤ (1 + Q) + k * Q := Nat.add_le_add singleBound joinBound
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; omega
  · apply filter_card_le_of_false
    intro i hi
    rcases hi.2 with base | (trial | overlap)
    · exact hp ⟨i, base⟩
    · rcases trial with ⟨trial, _⟩ | ⟨q, _, _, _, proposal⟩
      · exact ht ⟨i, trial⟩
      · exact hp ⟨q, proposal⟩
    · obtain ⟨q, _, _, _, proposal⟩ := overlap
      exact hp ⟨q, proposal⟩

/-- Each affected proposal reaches at most kL targets in the row. -/
theorem deferredSupport_degree_le (row items : Finset I) (allowed : Slot → Prop)
    {k L C : Nat} (complete : ∀ i z, incident i z → z ∈ slots i)
    (size : ∀ i, (slots i).card ≤ k)
    (through : ∀ z, allowed z → (row.filter (fun i => incident i z)).card ≤ L)
    (live : ∀ i, state.live i → i ∈ items) (x : BitOutcome n) (c : Fin n)
    (affected : (items.filter (affectedProposal coordinates state x c)).card ≤ C) :
    (row.filter (fun i => deferredSupport coordinates state incident allowed x i c)).card ≤ C * (k * L) := by
  let affectedItems := items.filter (affectedProposal coordinates state x c)
  let reached := fun j => row.filter (fun i => touchThrough incident allowed i j)
  have sub : row.filter (fun i => deferredSupport coordinates state incident allowed x i c) ⊆
      affectedItems.biUnion reached := by
    intro i hi
    obtain ⟨inRow, j, touch, witness⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨live j witness.1.1, witness⟩,
      Finset.mem_filter.mpr ⟨inRow, touch⟩⟩
  exact (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le_card_mul affectedItems reached (k * L)
      (fun j _ => touchThrough_card_le incident slots row allowed complete size through j)).trans
      (Nat.mul_le_mul_right (k * L) affected))

/-- A proposal coordinate charged to a row item is within two item
steps of it. Slots of that coordinate's item add one incidence step. -/
theorem deferredSupport_proposal_live_within (separated : coordinates.Separated)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (allowed : Slot → Prop) (x : BitOutcome n) {i j : I}
    (support : deferredSupport coordinates state incident allowed x i (coordinates.proposal j)) :
    state.live j ∧ R.Within 2 i j := by
  obtain ⟨a, ⟨z, _, hzi, hza⟩, proposed, base | (trial | overlap)⟩ := support
  all_goals have first : R.Neighbor i a := .inl ((intersection i a).mpr ⟨z, hzi, hza⟩)
  · have eq : a = j := separated.proposals base.symm
    exact ⟨eq ▸ proposed.1, R.within_two first (eq ▸ R.neighbor_refl a)⟩
  · rcases trial with ⟨badTrial, _⟩ | ⟨b, conflict, _, blocking, proposal⟩
    · exact (separated.disjoint j a badTrial).elim
    · have eq : b = j := separated.proposals proposal.symm
      exact ⟨eq ▸ blocking.1, R.within_two first (.inr (eq ▸ conflict))⟩
  · obtain ⟨b, _, shares, blocking, proposal⟩ := overlap
    have eq : b = j := separated.proposals proposal.symm
    exact ⟨eq ▸ blocking.1, R.within_two first (.inl (eq ▸ shares))⟩

theorem deferredSupport_proposal_within (separated : coordinates.Separated)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (allowed : Slot → Prop) (x : BitOutcome n) {i j : I}
    (support : deferredSupport coordinates state incident allowed x i (coordinates.proposal j)) :
    R.Within 2 i j :=
  (deferredSupport_proposal_live_within incident coordinates state separated intersection allowed x support).2

/-- Incidence caps on all three types of witness and the simultaneous test. -/
structure RowWitnessBounds (row : Finset I) (allowedSlot : Slot → Prop)
    (allowedConflict : I → Prop) (good : BitOutcome n → Prop) (W : Nat) : Prop where
  slot : ∀ x, good x → ∀ c,
    (row.filter (fun i => slotSupport coordinates state incident allowedSlot x i c)).card ≤ W
  trial : ∀ x, good x → ∀ c,
    (row.filter (fun i => trialSupport coordinates state allowedConflict x i c)).card ≤ W
  both : ∀ x, good x → ∀ c, (row.filter (fun i =>
    slotSupport coordinates state incident allowedSlot x i c ∨
      trialSupport coordinates state allowedConflict x i c)).card ≤ W
  deferred : ∀ x, good x → ∀ c,
    (row.filter (fun i => deferredSupport coordinates state incident allowedSlot x i c)).card ≤ W

/-- The geometric incidence and local proposal caps supply the four
certificate multiplicity bounds. -/
theorem rowWitnessBounds_of_live_geometry (separated : coordinates.Separated) (row items : Finset I)
    (allowedSlot : Slot → Prop) (allowedConflict : I → Prop) (good : BitOutcome n → Prop)
    {k L M Q W : Nat} (complete : ∀ i z, incident i z → z ∈ slots i)
    (size : ∀ i, (slots i).card ≤ k)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (live : ∀ i, state.live i → i ∈ items)
    (row_slot : ∀ z, allowedSlot z → (row.filter (fun i => incident i z)).card ≤ L)
    (row_conflict : ∀ j, allowedConflict j → (row.filter (fun i => R.conflicts i j)).card ≤ M)
    (good_slots : ∀ x, good x → ∀ j, state.live j → (∃ i ∈ row, R.Within 2 i j) →
      ∀ z ∈ slots j, (items.filter (fun i => incident i z ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q)
    (good_conflicts : ∀ x, good x → ∀ j, state.live j → (∃ i ∈ row, R.Within 2 i j) →
      (items.filter (fun i => R.conflicts j i ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q)
    (joint_le : k * L + max 1 M ≤ W) (deferred_le : (1 + (k+1)*Q) * (k*L) ≤ W) :
    RowWitnessBounds incident coordinates state row allowedSlot allowedConflict good W := by
  have hs x c := slotSupport_degree_le incident slots coordinates state separated row allowedSlot
    complete size row_slot x c
  have ht x c := trialSupport_degree_le coordinates state separated row allowedConflict row_conflict x c
  refine ⟨fun x _ c => (hs x c).trans (Nat.le_trans (Nat.le_add_right _ _) joint_le),
    fun x _ c => (ht x c).trans (Nat.le_trans (Nat.le_add_left _ _) joint_le), ?_, ?_⟩
  · intro x _ c
    exact (support_union_degree_le row _ _ (hs x c) (ht x c)).trans joint_le
  · intro x hx c
    by_cases hasCharge : ∃ i ∈ row, deferredSupport coordinates state incident allowedSlot x i c
    · obtain ⟨i, hi, charge⟩ := hasCharge
      have near (j : I) (hc : c = coordinates.proposal j) : state.live j ∧ ∃ i ∈ row, R.Within 2 i j := by
        have h := deferredSupport_proposal_live_within incident coordinates state separated intersection
          allowedSlot x (hc ▸ charge)
        exact ⟨h.1, i, hi, h.2⟩
      have affected := affectedProposal_degree_le incident slots coordinates state separated items
        complete size intersection x c (fun j hj => good_slots x hx j (near j hj).1 (near j hj).2)
        (fun j hj => good_conflicts x hx j (near j hj).1 (near j hj).2)
      exact (deferredSupport_degree_le incident slots coordinates state row items allowedSlot
        complete size row_slot live x c affected).trans deferred_le
    · have he : (row.filter (fun i => deferredSupport coordinates state incident allowedSlot x i c)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => hasCharge ⟨i, h.1, h.2⟩
      rw [he, Finset.card_empty]
      exact Nat.zero_le _

theorem rowWitnessBounds_of_geometry (separated : coordinates.Separated) (row items : Finset I)
    (allowedSlot : Slot → Prop) (allowedConflict : I → Prop) (good : BitOutcome n → Prop)
    {k L M Q W : Nat} (complete : ∀ i z, incident i z → z ∈ slots i)
    (size : ∀ i, (slots i).card ≤ k)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (live : ∀ i, state.live i → i ∈ items)
    (row_slot : ∀ z, allowedSlot z → (row.filter (fun i => incident i z)).card ≤ L)
    (row_conflict : ∀ j, allowedConflict j → (row.filter (fun i => R.conflicts i j)).card ≤ M)
    (good_slots : ∀ x, good x → ∀ j, (∃ i ∈ row, R.Within 2 i j) →
      ∀ z ∈ slots j, (items.filter (fun i => incident i z ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q)
    (good_conflicts : ∀ x, good x → ∀ j, (∃ i ∈ row, R.Within 2 i j) →
      (items.filter (fun i => R.conflicts j i ∧
      state.Proposed (coordinates.input x).proposal i)).card ≤ Q)
    (joint_le : k * L + max 1 M ≤ W) (deferred_le : (1 + (k+1)*Q) * (k*L) ≤ W) :
    RowWitnessBounds incident coordinates state row allowedSlot allowedConflict good W :=
  rowWitnessBounds_of_live_geometry incident slots coordinates state separated row items allowedSlot
    allowedConflict good complete size intersection live row_slot row_conflict
    (fun x hx j _ => good_slots x hx j) (fun x hx j _ => good_conflicts x hx j) joint_le deferred_le

/-- The manuscript's W bounds the certificate multiplicities for both
root types when L ≤ 3(Q+1) and M ≤ Q+1. -/
theorem manuscript_witness_cap {k L M Q : Nat} (slot_le : L ≤ 3 * (Q + 1))
    (conflict_le : M ≤ Q + 1) :
    k * L + max 1 M ≤ 100 * (k+1)^3 * (Q+1)^3 ∧
      (1 + (k+1)*Q) * (k*L) ≤ 100 * (k+1)^3 * (Q+1)^3 := by
  let U := (k+1)*(Q+1)
  have Upos : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have slot : k * L ≤ 3 * U := by
    calc
      _ ≤ (k+1) * (3 * (Q+1)) := Nat.mul_le_mul (by omega) slot_le
      _ = _ := by unfold U; ring
  have trial : max 1 M ≤ U := by
    apply max_le Upos
    exact conflict_le.trans (by
      unfold U
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have affected : 1 + (k+1)*Q ≤ U := by
    unfold U
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have U2 : U ≤ U^2 := by nlinarith
  have U3 : U^2 ≤ U^3 := by nlinarith
  have target : 100 * U^3 = 100 * (k+1)^3 * (Q+1)^3 := by unfold U; ring
  rw [← target]
  constructor
  · calc
      _ ≤ 3*U + U := Nat.add_le_add slot trial
      _ ≤ 100 * U^3 := by omega
  · calc
      _ ≤ U * (3*U) := Nat.mul_le_mul affected slot
      _ = 3 * U^2 := by ring
      _ ≤ 100 * U^3 := by omega

open RealFiniteProbability

/-- Fixed-slot concentration obtained from coordinate-incidence caps. -/
theorem fixed_slot_degree_failure_of_bounds (items : Finset I) (slot : Slot)
    (trials : Fin n → RealFiniteProbability Bool)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (good : BitOutcome n → Prop) {W : Nat} (Wpos : 0 < W)
    (caps : RowWitnessBounds incident coordinates state (slotRow state incident items slot)
      (· ≠ slot) (fun _ => True) good W)
    {B θ t : ℝ} (row_bound : ((slotRow state incident items slot).card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 1000 * Real.sqrt ((W : ℝ) * B) + 2000 * (W : ℝ) + 1000 * θ * B < t) :
    let P := independentTrials trials
    let EA := P.expectation (cleanRowCount state incident items coordinates.input slot)
    let ED := P.expectation (deferredRowCount state incident items coordinates.input slot)
    P.mass (fun x => ¬ state.Covered incident (coordinates.input x).proposal
      (coordinates.input x).trial slot ∧
      (nextDegree state incident items coordinates.input slot x < EA - t ∨
        EA + ED + 2*t < nextDegree state incident items coordinates.input slot x)) ≤
      100 * Real.exp (-(t ^ 2 / (10000 * (W : ℝ) * B))) + 100 * θ := by
  let slotWitness := fixed_slot_test_has_witness coordinates state incident slot
  let trialWitness := fixed_slot_trial_has_witness coordinates state
  let deferredWitness := fixed_slot_deferred_has_witness coordinates state incident slot
  exact fixed_slot_degree_failure_le state incident items coordinates.input slot trials intersection good Wpos
    ((slotWitness.mono (by decide : 1 ≤ 2)).localCertificates _ _ caps.slot)
    ((trialWitness.mono (by decide : 1 ≤ 2)).localCertificates _ _ caps.trial)
    ((slotWitness.and trialWitness).localCertificates _ _ (fun x hx c =>
      filter_card_le_of_decidable _ _ (caps.both x hx c)))
    (deferredWitness.localCertificates _ _ caps.deferred) row_bound exception large

/-- Fixed-item conflict-degree concentration obtained from
coordinate-incidence caps. -/
theorem fixed_item_degree_failure_of_bounds (items : Finset I) (root : I)
    (trials : Fin n → RealFiniteProbability Bool)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (good : BitOutcome n → Prop) {W : Nat} (Wpos : 0 < W)
    (caps : RowWitnessBounds incident coordinates state (conflictRow state items root)
      (fun _ => True) (· ≠ root) good W)
    {B θ t : ℝ} (row_bound : ((conflictRow state items root).card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 1000 * Real.sqrt ((W : ℝ) * B) + 2000 * (W : ℝ) + 1000 * θ * B < t) :
    let P := independentTrials trials
    let EA := P.expectation (cleanConflictCount state incident items coordinates.input root)
    let ED := P.expectation (deferredConflictCount state incident items coordinates.input root)
    P.mass (fun x => EA + ED + 2*t < nextConflictDegree state items coordinates.input root x) ≤
      100 * Real.exp (-(t ^ 2 / (10000 * (W : ℝ) * B))) + 100 * θ := by
  let slotWitness := fixed_item_test_has_witness coordinates state incident
  let trialWitness := fixed_item_trial_has_witness coordinates state root
  let deferredWitness := fixed_item_deferred_has_witness coordinates state incident
  exact fixed_item_degree_failure_le state incident items coordinates.input root trials intersection good Wpos
    ((slotWitness.mono (by decide : 1 ≤ 2)).localCertificates _ _ caps.slot)
    ((trialWitness.mono (by decide : 1 ≤ 2)).localCertificates _ _ caps.trial)
    ((slotWitness.and trialWitness).localCertificates _ _ (fun x hx c =>
      filter_card_le_of_decidable _ _ (caps.both x hx c)))
    (deferredWitness.localCertificates _ _ caps.deferred) row_bound exception large

end
end WeakTotalColoring.Talagrand.NibbleConcentration
