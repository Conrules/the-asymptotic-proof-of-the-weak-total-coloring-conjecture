import WeakTotalColoringMathlib.NibbleExpectations

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

private theorem filter_eq_of_decidable (p : Slot → Prop) (a b : DecidablePred p) (s : Finset Slot) :
    @Finset.filter _ p a s = @Finset.filter _ p b s := by
  have he : a = b := funext fun _ => Subsingleton.elim _ _
  subst b
  rfl

private theorem countingStatistic_congr_on (row : Finset I)
    (a b : BitOutcome n → I → Prop) (agree : ∀ x i, i ∈ row → (a x i ↔ b x i)) :
    countingStatistic row a = countingStatistic row b := by
  funext x
  change ((row.filter (a x)).card : ℝ) = ((row.filter (b x)).card : ℝ)
  have he : row.filter (a x) = row.filter (b x) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (agree x i h.1).mp h.2⟩,
      fun h => ⟨h.1, (agree x i h.1).mpr h.2⟩⟩
  rw [he]

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)
variable (incident : I → Slot → Prop) (slots : I → Finset Slot) (items : Finset I)
variable (P : RealFiniteProbability (BitOutcome n))

/-- The distinct live intersection competitors of an item. -/
def liveIntersectionCompetitors (i : I) : Finset I :=
  items.filter (fun j => state.live j ∧ i ≠ j ∧ R.intersects i j)

/-- The count of intersection competitors is bounded by the number of
items touching the tested item through any of its slots. -/
theorem liveIntersectionCompetitors_card_le (i : I)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z)
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    {k : Nat} {h : ℝ} (itemRank : (slots i).card ≤ k) (h0 : 0 ≤ h)
    (slotCap : ∀ z ∈ slots i, ((liveThrough state items incident z).card : ℝ) ≤ 2*h) :
    ((liveIntersectionCompetitors state items i).card : ℝ) ≤ 2 * (k : ℝ) * h := by
  let through := liveThrough state items incident
  have subset : liveIntersectionCompetitors state items i ⊆ (slots i).biUnion through := by
    intro j hj
    obtain ⟨fromHost, liveJ, _, overlap⟩ := Finset.mem_filter.mp hj
    obtain ⟨z, hi, hj⟩ := (intersection i j).mp overlap
    exact Finset.mem_biUnion.mpr ⟨z, (slots_exact i z).mpr hi,
      Finset.mem_filter.mpr ⟨fromHost, liveJ, hj⟩⟩
  have natBound : (liveIntersectionCompetitors state items i).card ≤
      ∑ z ∈ slots i, (through z).card :=
    (Finset.card_le_card subset).trans Finset.card_biUnion_le
  have castBound : ((liveIntersectionCompetitors state items i).card : ℝ) ≤
      ∑ z ∈ slots i, ((through z).card : ℝ) := by exact_mod_cast natBound
  calc
    _ ≤ ∑ z ∈ slots i, ((through z).card : ℝ) := castBound
    _ ≤ ∑ _z ∈ slots i, 2*h := Finset.sum_le_sum slotCap
    _ = ((slots i).card : ℝ) * (2*h) := by simp [nsmul_eq_mul]
    _ ≤ (k : ℝ) * (2*h) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast itemRank) (by positivity)
    _ = _ := by ring

/-- A proposed item can be rejected by the F test or by another
proposal in its live intersection row. -/
theorem rejected_proposal_mass_le (i : I) {a b : ℝ}
    (live : ∀ i, state.live i → i ∈ items)
    (failed_trial : P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i) ≤ a)
    (joint_proposals : ∀ j ∈ liveIntersectionCompetitors state items i,
      P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
        state.Proposed (coordinates.input x).proposal j) ≤ b) :
    P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) ≤
      a + ((liveIntersectionCompetitors state items i).card : ℝ) * b := by
  let competitors := liveIntersectionCompetitors state items i
  let fails := fun x => state.Proposed (coordinates.input x).proposal i ∧
    ¬ state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i
  let clash := fun j x => state.Proposed (coordinates.input x).proposal i ∧
    state.Proposed (coordinates.input x).proposal j
  calc
    _ ≤ P.mass (fun x => fails x ∨ ∃ j ∈ competitors, clash j x) := by
      apply P.mass_mono_of_almostSure
      intro entry _ _ h
      by_cases outside : state.OutsideF (coordinates.input entry.1).proposal
          (coordinates.input entry.1).trial i
      · right
        have hclash : ∃ j, i ≠ j ∧ R.intersects i j ∧
            state.Proposed (coordinates.input entry.1).proposal j := by
          by_contra hnone
          exact h.2 ⟨h.1, outside, fun j ne overlap proposed => hnone ⟨j, ne, overlap, proposed⟩⟩
        obtain ⟨j, ne, overlap, proposed⟩ := hclash
        exact ⟨j, Finset.mem_filter.mpr ⟨live j proposed.1, proposed.1, ne, overlap⟩, h.1, proposed⟩
      · exact .inl ⟨h.1, outside⟩
    _ ≤ P.mass fails + P.mass (fun x => ∃ j ∈ competitors, clash j x) := P.mass_or_le _ _
    _ ≤ a + ∑ j ∈ competitors, P.mass (clash j) :=
      add_le_add failed_trial (mass_exists_finset_le P competitors clash)
    _ ≤ a + ∑ _j ∈ competitors, b := add_le_add_right (Finset.sum_le_sum joint_proposals) _
    _ = _ := by simp [competitors, nsmul_eq_mul]

/-- Apply the failed-F budget pεw and the pair budget p² to at most
2kh intersection competitors. -/
theorem rejected_proposal_manuscript_le (i : I) {h ε w : ℝ} {k : Nat}
    (hpos : 0 < h) (live : ∀ i, state.live i → i ∈ items)
    (cap : ((liveIntersectionCompetitors state items i).card : ℝ) ≤ 2*(k : ℝ)*h)
    (failed_trial : P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i) ≤ (ε/h)*(ε*w))
    (joint_proposals : ∀ j ∈ liveIntersectionCompetitors state items i,
      P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
        state.Proposed (coordinates.input x).proposal j) ≤ (ε/h)^2) :
    P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) ≤
      (ε/h) * (ε*(2*(k : ℝ)+w)) := by
  calc
    _ ≤ (ε/h)*(ε*w) + ((liveIntersectionCompetitors state items i).card : ℝ)*(ε/h)^2 :=
      rejected_proposal_mass_le coordinates state items P i live failed_trial joint_proposals
    _ ≤ (ε/h)*(ε*w) + (2*(k : ℝ)*h)*(ε/h)^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right cap (sq_nonneg _)) _
    _ = _ := by field_simp [ne_of_gt hpos]; ring

/-- A disturbed slot has at least one rejected proposal in its row. -/
theorem disturbed_mass_le_of_rejected (z : Slot) {q : ℝ}
    (live : ∀ i, state.live i → i ∈ items)
    (rejected : ∀ i ∈ liveThrough state items incident z,
      P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
        ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) ≤ q) :
    P.mass (fun x => state.Disturbed incident (coordinates.input x).proposal (coordinates.input x).trial z) ≤
      ((liveThrough state items incident z).card : ℝ)*q := by
  let row := liveThrough state items incident z
  let E := fun i x => state.Proposed (coordinates.input x).proposal i ∧
    ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i
  calc
    _ ≤ P.mass (fun x => ∃ i ∈ row, E i x) := by
      apply P.mass_mono_of_almostSure
      rintro entry _ _ ⟨i, hi, proposal, notAccepted⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨live i proposal.1, proposal.1, hi⟩, proposal, notAccepted⟩
    _ ≤ ∑ i ∈ row, P.mass (E i) := mass_exists_finset_le P row E
    _ ≤ ∑ _i ∈ row, q := Finset.sum_le_sum rejected
    _ = _ := by simp [row, nsmul_eq_mul]

/-- In a row of size at most 2h, the manuscript's per-item rejection
budget gives a disturbance probability of at most 2ε²(2k+w). -/
theorem disturbed_mass_le (z : Slot) {h ε w : ℝ} {k : Nat}
    (hpos : 0 < h) (ε0 : 0 ≤ ε) (w0 : 0 ≤ w)
    (live : ∀ i, state.live i → i ∈ items)
    (rowCap : ((liveThrough state items incident z).card : ℝ) ≤ 2*h)
    (rejected : ∀ i ∈ liveThrough state items incident z,
      P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
        ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) ≤
        (ε/h) * (ε*(2*(k : ℝ)+w))) :
    P.mass (fun x => state.Disturbed incident (coordinates.input x).proposal (coordinates.input x).trial z) ≤
      2 * ε^2 * (2*(k : ℝ)+w) := by
  calc
    _ ≤ ((liveThrough state items incident z).card : ℝ) * ((ε/h) * (ε*(2*(k : ℝ)+w))) :=
      disturbed_mass_le_of_rejected coordinates state incident items P z live rejected
    _ ≤ (2*h) * ((ε/h) * (ε*(2*(k : ℝ)+w))) := mul_le_mul_of_nonneg_right rowCap (by positivity)
    _ = _ := by field_simp [ne_of_gt hpos]

/-- The expected value of B_v from a per-slot disturbance cap. -/
theorem expectation_deferred_slot_le (slot : Slot)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) {m : Nat} {q : ℝ} (q0 : 0 ≤ q)
    (testedBound : ∀ i ∈ slotRow state incident items slot, ((slots i).filter (· ≠ slot)).card ≤ m)
    (disturbed : ∀ i ∈ slotRow state incident items slot, ∀ z ∈ (slots i).filter (· ≠ slot),
      P.mass (fun x => state.Disturbed incident (coordinates.input x).proposal
        (coordinates.input x).trial z) ≤ q) :
    P.expectation (deferredRowCount state incident items coordinates.input slot) ≤
      ((slotRow state incident items slot).card : ℝ) * m * q := by
  let row := slotRow state incident items slot
  have he : deferredRowCount state incident items coordinates.input slot =
      countingStatistic row (deferredFailure coordinates state incident (· ≠ slot)) := by
    apply countingStatistic_congr_on
    intro x i hi
    have atSlot := (Finset.mem_filter.mp hi).2
    have equiv := fixed_slot_deferred_iff coordinates state incident slot x i
    exact ⟨fun h => (equiv.mpr h).2, fun h => equiv.mp ⟨atSlot, h⟩⟩
  rw [he]
  have filters (i : I) : @Finset.filter _ (· ≠ slot) (fun z => Classical.propDecidable (z ≠ slot))
      (slots i) = ((slots i).filter (· ≠ slot)) := filter_eq_of_decidable _ _ _ _
  apply expectation_deferred_count_le coordinates state incident slots P row (· ≠ slot) slots_exact q0
  · intro i hi
    rw [filters]
    exact testedBound i hi
  · intro i hi z hz
    rw [filters] at hz
    exact disturbed i hi z hz

/-- The expected value of B_e from a per-slot disturbance cap. -/
theorem expectation_deferred_item_le (root : I)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) {m : Nat} {q : ℝ} (q0 : 0 ≤ q)
    (testedBound : ∀ i ∈ conflictRow state items root, ((slots i).filter (fun _ => True)).card ≤ m)
    (disturbed : ∀ i ∈ conflictRow state items root, ∀ z ∈ (slots i).filter (fun _ => True),
      P.mass (fun x => state.Disturbed incident (coordinates.input x).proposal
        (coordinates.input x).trial z) ≤ q) :
    P.expectation (deferredConflictCount state incident items coordinates.input root) ≤
      ((conflictRow state items root).card : ℝ) * m * q := by
  let row := conflictRow state items root
  have he : deferredConflictCount state incident items coordinates.input root =
      countingStatistic row (deferredFailure coordinates state incident (fun _ => True)) := by
    apply countingStatistic_congr_on
    intro x i _
    exact (fixed_item_deferred_iff coordinates state incident x i).symm
  rw [he]
  have filters (i : I) : @Finset.filter _ (fun _ => True) (fun _ => Classical.propDecidable True)
      (slots i) = ((slots i).filter (fun _ => True)) := filter_eq_of_decidable _ _ _ _
  apply expectation_deferred_count_le coordinates state incident slots P row (fun _ => True) slots_exact q0
  · intro i hi
    rw [filters]
    exact testedBound i hi
  · intro i hi z hz
    rw [filters] at hz
    exact disturbed i hi z hz

/-- With a k-uniform host the fixed-slot deferred mean has the
manuscript’s bound. -/
theorem expectation_deferred_slot_manuscript_le (slot : Slot) {k : Nat}
    {h ε w : ℝ} (w0 : 0 ≤ w)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (uniform : ∀ i, (slots i).card = k)
    (rowCap : ((slotRow state incident items slot).card : ℝ) ≤ 2*h)
    (disturbed : ∀ i ∈ slotRow state incident items slot, ∀ z ∈ (slots i).filter (· ≠ slot),
      P.mass (fun x => state.Disturbed incident (coordinates.input x).proposal
        (coordinates.input x).trial z) ≤ 2 * ε^2 * (2*(k : ℝ)+w)) :
    P.expectation (deferredRowCount state incident items coordinates.input slot) ≤
      4 * (k : ℝ) * (2*(k : ℝ)+w) * ε^2 * h := by
  let q : ℝ := 2 * ε^2 * (2*(k : ℝ)+w)
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have pointwise (i : I) : ((slots i).filter (· ≠ slot)).card ≤ k :=
    (Finset.card_filter_le _ _).trans (uniform i).le
  calc
    _ ≤ ((slotRow state incident items slot).card : ℝ) * k * q :=
      expectation_deferred_slot_le coordinates state incident slots items P slot
        slots_exact q0 (fun i _ => pointwise i) disturbed
    _ ≤ (2*h) * (k : ℝ) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rowCap (Nat.cast_nonneg _)) q0
    _ = _ := by unfold q; ring

/-- With a k-uniform host the fixed-item deferred mean has the
manuscript’s bound. -/
theorem expectation_deferred_item_manuscript_le (root : I) {k : Nat}
    {h ε w : ℝ} (w0 : 0 ≤ w)
    (slots_exact : ∀ i z, z ∈ slots i ↔ incident i z) (uniform : ∀ i, (slots i).card = k)
    (rowCap : ((conflictRow state items root).card : ℝ) ≤ w*h)
    (disturbed : ∀ i ∈ conflictRow state items root, ∀ z ∈ (slots i).filter (fun _ => True),
      P.mass (fun x => state.Disturbed incident (coordinates.input x).proposal
        (coordinates.input x).trial z) ≤ 2 * ε^2 * (2*(k : ℝ)+w)) :
    P.expectation (deferredConflictCount state incident items coordinates.input root) ≤
      2 * (k : ℝ) * (2*(k : ℝ)+w) * w * ε^2 * h := by
  let q : ℝ := 2 * ε^2 * (2*(k : ℝ)+w)
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have pointwise (i : I) : ((slots i).filter (fun _ => True)).card ≤ k :=
    (Finset.card_filter_le _ _).trans (uniform i).le
  calc
    _ ≤ ((conflictRow state items root).card : ℝ) * k * q :=
      expectation_deferred_item_le coordinates state incident slots items P root
        slots_exact q0 (fun i _ => pointwise i) disturbed
    _ ≤ (w*h) * (k : ℝ) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rowCap (Nat.cast_nonneg _)) q0
    _ = _ := by unfold q; ring

private theorem mass_split_on (A B : BitOutcome n → Prop) :
    P.mass (fun x => A x ∧ ¬ B x) + P.mass (fun x => A x ∧ B x) = P.mass A := by
  unfold RealFiniteProbability.mass
  rw [← P.expectation_add]
  apply P.expectation_congr_of_almostSure
  intro entry _ _
  by_cases ha : A entry.1 <;> by_cases hb : B entry.1 <;> simp [ha, hb]

/-- Acceptance probability is the proposal mass minus its rejected part. -/
theorem accepted_mass_eq (i : I) :
    P.mass (fun x => state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) =
      P.mass (fun x => state.Proposed (coordinates.input x).proposal i) -
        P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
          ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) := by
  let proposed := fun x => state.Proposed (coordinates.input x).proposal i
  let accepted := fun x => state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i
  have he : (fun x => proposed x ∧ accepted x) = accepted := by
    funext x
    apply propext
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have hs := mass_split_on P proposed accepted
  rw [he] at hs
  linarith

/-- The manuscript's per-item acceptance bound follows from the
complementary rejection mass and the proposal marginal. -/
theorem accepted_mass_manuscript_ge (i : I) {h ε w : ℝ} {k : Nat}
    (proposed : P.mass (fun x => state.Proposed (coordinates.input x).proposal i) = ε/h)
    (rejected : P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
        ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) ≤
      (ε/h)*(ε*(2*(k : ℝ)+w))) :
    (ε/h)*(1-ε*(2*(k : ℝ)+w)) ≤
      P.mass (fun x => state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i) := by
  rw [accepted_mass_eq coordinates state P i, proposed, mul_sub, mul_one]
  linarith

section BernoulliMass

variable (p : Fin n → ℝ) (p0 : ∀ c, 0 ≤ p c) (p1 : ∀ c, p c ≤ 1)

/-- A specified event on other coordinates factors independently
with a true proposal bit. -/
theorem bernoulli_mass_true_and_specified (extra : Fin n) (tests : Finset (Fin n))
    (value : Fin n → Bool) (disjoint : extra ∉ tests) :
    (bernoulliTrials p p0 p1).mass (fun x => x extra = true ∧ ∀ c ∈ tests, x c = value c) =
      p extra * (bernoulliTrials p p0 p1).mass (fun x => ∀ c ∈ tests, x c = value c) := by
  let extended c := if c = extra then true else value c
  have he : (fun x : BitOutcome n => x extra = true ∧ ∀ c ∈ tests, x c = value c) =
      (fun x => ∀ c ∈ insert extra tests, x c = extended c) := by
    funext x
    apply propext
    constructor
    · intro h c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simpa [extended] using h.1
      · have ne : c ≠ extra := fun e => disjoint (e ▸ hc)
        simpa [extended, ne] using h.2 c hc
    · intro h
      refine ⟨by simpa [extended] using h extra (Finset.mem_insert_self _ _), ?_⟩
      intro c hc
      have ne : c ≠ extra := fun e => disjoint (e ▸ hc)
      simpa [extended, ne] using h c (Finset.mem_insert_of_mem hc)
  rw [he, bernoulli_mass_specified, Finset.prod_insert disjoint, bernoulli_mass_specified]
  have tail : (∏ c ∈ tests, if extended c = true then p c else 1 - p c) =
      ∏ c ∈ tests, if value c = true then p c else 1-p c := by
    apply Finset.prod_congr rfl
    intro c hc
    have ne : c ≠ extra := fun e => disjoint (e ▸ hc)
    simp [extended, ne]
  rw [tail]
  simp [extended]

theorem bernoulli_mass_true (c : Fin n) :
    (bernoulliTrials p p0 p1).mass (fun x => x c = true) = p c := by
  have he : (fun x : BitOutcome n => x c = true) =
      (fun x => ∀ j ∈ ({c} : Finset (Fin n)), x j = true) := by
    funext x
    simp
  rw [he, bernoulli_mass_specified]
  simp

/-- Distinct items' proposed bits have the expected joint upper bound. -/
theorem bernoulli_joint_proposals_le (separated : coordinates.Separated) {i j : I} (ne : i ≠ j) :
    (bernoulliTrials p p0 p1).mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      state.Proposed (coordinates.input x).proposal j) ≤ p (coordinates.proposal i)*p (coordinates.proposal j) := by
  let extra := coordinates.proposal i
  let other := coordinates.proposal j
  have absent : extra ∉ ({other} : Finset (Fin n)) := fun h =>
    ne (separated.proposals (Finset.mem_singleton.mp h))
  calc
    _ ≤ (bernoulliTrials p p0 p1).mass (fun x => x extra = true ∧ x other = true) := by
      apply (bernoulliTrials p p0 p1).mass_mono_of_almostSure
      exact fun _ _ _ h => ⟨h.1.2, h.2.2⟩
    _ = _ := by
      have he : (fun x : BitOutcome n => x extra = true ∧ x other = true) =
          (fun x => x extra = true ∧ ∀ c ∈ ({other} : Finset (Fin n)), x c = true) := by
        funext x
        simp
      have hj : (fun x : BitOutcome n => ∀ c ∈ ({other} : Finset (Fin n)), x c = true) =
          (fun x => x other = true) := by funext x; simp
      rw [he, bernoulli_mass_true_and_specified p p0 p1 extra _ (fun _ => true) absent,
        hj, bernoulli_mass_true]

/-- The proposal bit of a live item is independent of its own F test
because that test reads the trial and the other conflict bits. -/
theorem bernoulli_proposed_outsideF_mass_eq (separated : coordinates.Separated)
    (allLive : ∀ j, state.live j → j ∈ items) (loopless : ∀ j, ¬ R.conflicts j j)
    (i : I) (live : state.live i) :
    let P := bernoulliTrials p p0 p1
    let F := fun x => state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i
    P.mass (fun x => state.Proposed (coordinates.input x).proposal i ∧ F x) =
      p (coordinates.proposal i) * P.mass F := by
  let trial := coordinates.trial i
  let extra := coordinates.proposal i
  let conflicts := conflictingProposals state items (fun _ => True) i
  let off := conflicts.image coordinates.proposal
  let tested := insert trial off
  let value := fun c => decide (c = trial)
  let F := fun x => state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i
  have trialOff : trial ∉ off := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact separated.disjoint j i hj
  have extraOff : extra ∉ tested := by
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · exact separated.disjoint i i he
    · obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp he
      have e : j = i := separated.proposals eq
      have conflict := ((mem_conflictingProposals state items (fun _ => True) i j).mp hj).2.2.1
      exact loopless i (e ▸ conflict)
  have specification : F = fun x => ∀ c ∈ tested, x c = value c := by
    funext x
    apply propext
    constructor
    · intro outside c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simpa [value] using (show x trial = true from outside.1)
      · have cNe : c ≠ trial := fun e => trialOff (e ▸ hc)
        have no : x c = false := by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨_, liveJ, conflict, _⟩ :=
            (mem_conflictingProposals state items (fun _ => True) i j).mp hj
          by_cases eq : x (coordinates.proposal j) = false
          · exact eq
          · have yes : x (coordinates.proposal j) = true := by
              cases val : x (coordinates.proposal j) <;> simp_all
            exact (outside.2 j conflict ⟨liveJ, yes⟩).elim
        simpa [value, cNe] using no
    · intro fixed
      refine ⟨?_, ?_⟩
      · change x trial = true
        simpa [value] using fixed trial (Finset.mem_insert_self _ _)
      · intro j conflict proposed
        have inConflicts := (mem_conflictingProposals state items (fun _ => True) i j).mpr
          ⟨allLive j proposed.1, proposed.1, conflict, trivial⟩
        have atOff : coordinates.proposal j ∈ off := Finset.mem_image.mpr ⟨j, inConflicts, rfl⟩
        have different : coordinates.proposal j ≠ trial := separated.disjoint j i
        have no : x (coordinates.proposal j) = false := by
          simpa [value, different] using fixed _ (Finset.mem_insert_of_mem atOff)
        exact Bool.false_ne_true (no.symm.trans proposed.2)
  have proposal : (fun x => state.Proposed (coordinates.input x).proposal i) =
      (fun x => x extra = true) := by
    funext x
    simp [Nibble.State.Proposed, RoundCoordinates.input, live, extra]
  change (bernoulliTrials p p0 p1).mass (fun x => state.Proposed (coordinates.input x).proposal i ∧ F x) =
    p extra * (bernoulliTrials p p0 p1).mass F
  rw [specification]
  simp_rw [congrFun proposal]
  exact bernoulli_mass_true_and_specified p p0 p1 extra tested value extraOff

/-- Taking the complement of the calibrated F test gives the exact
failed-F mass among live proposals. -/
theorem bernoulli_proposed_failsF_mass_eq (separated : coordinates.Separated)
    (allLive : ∀ j, state.live j → j ∈ items) (loopless : ∀ j, ¬ R.conflicts j j)
    (i : I) (live : state.live i) {keep : ℝ}
    (calibrated : (bernoulliTrials p p0 p1).mass (fun x =>
      state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i) = keep) :
    (bernoulliTrials p p0 p1).mass (fun x => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i) =
      p (coordinates.proposal i)*(1-keep) := by
  let law := bernoulliTrials p p0 p1
  let A := fun x => state.Proposed (coordinates.input x).proposal i
  let F := fun x => state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i
  have joint : law.mass (fun x => A x ∧ F x) = p (coordinates.proposal i)*law.mass F :=
    bernoulli_proposed_outsideF_mass_eq coordinates state items p p0 p1 separated allLive loopless i live
  have marginal : law.mass A = p (coordinates.proposal i) := by
    have he : A = fun x => x (coordinates.proposal i) = true := by
      funext x
      simp [A, Nibble.State.Proposed, RoundCoordinates.input, live]
    rw [he, bernoulli_mass_true]
  have split := mass_split_on law A F
  rw [joint, marginal, (show law.mass F = keep from calibrated)] at split
  change law.mass (fun x => A x ∧ ¬ F x) = _
  rw [mul_sub, mul_one]
  linarith

end BernoulliMass

end
end WeakTotalColoring.Talagrand.NibbleConcentration
