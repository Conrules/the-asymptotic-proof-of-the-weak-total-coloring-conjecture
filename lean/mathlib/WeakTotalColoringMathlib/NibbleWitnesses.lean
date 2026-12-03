import WeakTotalColoringMathlib.NibbleConcentration

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical

universe u v

variable {n : Nat} {I : Type u} {Slot : Type v} {R : Nibble.Relations I}

abbrev BitOutcome (n : Nat) := Fin n → Bool

/-- Index the Bernoulli proposal and trial coordinates of each item. -/
structure RoundCoordinates (I : Type u) (n : Nat) where
  proposal : I → Fin n
  trial : I → Fin n

def RoundCoordinates.input (coordinates : RoundCoordinates I n) (x : BitOutcome n) :
    Nibble.RoundInput I where
  proposal i := x (coordinates.proposal i) = true
  trial i := x (coordinates.trial i) = true

/-- Each counted item has a small set of persisting coordinates drawn
from the associated incidence predicate. -/
def SupportedWitness (counted : BitOutcome n → I → Prop)
    (support : BitOutcome n → I → Fin n → Prop) (r : Nat) : Prop :=
  ∀ x i, counted x i → ∃ s : Finset (Fin n), s.card ≤ r ∧
    (∀ j ∈ s, support x i j) ∧
    ∀ y, (∀ j ∈ s, y j = x j) → counted y i

theorem SupportedWitness.and {a b : BitOutcome n → I → Prop}
    {sa sb : BitOutcome n → I → Fin n → Prop} {r s : Nat}
    (ha : SupportedWitness a sa r) (hb : SupportedWitness b sb s) :
    SupportedWitness (fun x i => a x i ∧ b x i) (fun x i j => sa x i j ∨ sb x i j) (r+s) := by
  intro x i h
  obtain ⟨A, Asize, Asupport, Apersist⟩ := ha x i h.1
  obtain ⟨B, Bsize, Bsupport, Bpersist⟩ := hb x i h.2
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (Nat.add_le_add Asize Bsize), ?_, ?_⟩
  · intro j hj
    exact (Finset.mem_union.mp hj).imp (Asupport j) (Bsupport j)
  · intro y agree
    exact ⟨Apersist y (fun j hj => agree j (Finset.mem_union.mpr (.inl hj))),
      Bpersist y (fun j hj => agree j (Finset.mem_union.mpr (.inr hj)))⟩

theorem SupportedWitness.mono {counted : BitOutcome n → I → Prop}
    {support : BitOutcome n → I → Fin n → Prop} {r s : Nat}
    (h : SupportedWitness counted support r) (hrs : r ≤ s) :
    SupportedWitness counted support s := by
  intro x i hi
  obtain ⟨A, bound, hs, persist⟩ := h x i hi
  exact ⟨A, bound.trans hrs, hs, persist⟩

theorem SupportedWitness.congr {a b : BitOutcome n → I → Prop}
    {support : BitOutcome n → I → Fin n → Prop} {r : Nat}
    (h : SupportedWitness a support r) (equiv : ∀ x i, a x i ↔ b x i) :
    SupportedWitness b support r := by
  intro x i hi
  obtain ⟨s, size, hs, persists⟩ := h x i ((equiv x i).mpr hi)
  exact ⟨s, size, hs, fun y agree => (equiv y i).mp (persists y agree)⟩

theorem SupportedWitness.guard {counted : BitOutcome n → I → Prop}
    {support : BitOutcome n → I → Fin n → Prop} {r : Nat}
    (h : SupportedWitness counted support r) (guard : I → Prop) :
    SupportedWitness (fun x i => guard i ∧ counted x i) support r := by
  intro x i hi
  obtain ⟨s, size, hs, persists⟩ := h x i hi.2
  exact ⟨s, size, hs, fun y agree => ⟨hi.1, persists y agree⟩⟩

/-- An incidence cap for candidate witnesses gives a cap for the selected
certificates, irrespective of how witnesses are selected. -/
def SupportedWitness.localCertificates
    {counted : BitOutcome n → I → Prop} {support : BitOutcome n → I → Fin n → Prop} {r d : Nat}
    (h : SupportedWitness counted support r) (row : Finset I) (good : BitOutcome n → Prop)
    (degree : ∀ x, good x → ∀ j, (row.filter (fun i => support x i j)).card ≤ d) :
    LocalCertificates row counted good r d := by
  let choose (x : BitOutcome n) (i : I) : Finset (Fin n) :=
    if hi : counted x i then Classical.choose (h x i hi) else ∅
  have spec (x : BitOutcome n) (i : I) (hi : counted x i) :
      (choose x i).card ≤ r ∧ (∀ j ∈ choose x i, support x i j) ∧
        ∀ y, (∀ j ∈ choose x i, y j = x j) → counted y i := by
    simpa only [choose, dif_pos hi] using Classical.choose_spec (h x i hi)
  refine ⟨choose, fun x _ i _ hi => (spec x i hi).1, ?_, ?_⟩
  · intro x hx j
    apply le_trans (Finset.card_le_card ?_) (degree x hx j)
    intro i hi
    obtain ⟨inRow, hcounted, inChoice⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨inRow, (spec x i hcounted).2.1 j inChoice⟩
  · intro x y _ _ i _ hi agree
    exact (spec x i hi).2.2 y agree

section Tests

variable (coordinates : RoundCoordinates I n) (state : Nibble.State R)
variable (incident : I → Slot → Prop)

def touchThrough (allowed : Slot → Prop) (i j : I) : Prop :=
  ∃ z, allowed z ∧ incident i z ∧ incident j z

/-- A slot failure has a positive proposal witness at an eligible slot. -/
def slotFailure (allowed : Slot → Prop) (x : BitOutcome n) (i : I) : Prop :=
  ∃ j, touchThrough incident allowed i j ∧ state.Proposed (coordinates.input x).proposal j

def slotSupport (allowed : Slot → Prop) (x : BitOutcome n) (i : I) (c : Fin n) : Prop :=
  ∃ j, touchThrough incident allowed i j ∧ state.Proposed (coordinates.input x).proposal j ∧
    c = coordinates.proposal j

/-- One proposal bit certifies a slot failure. -/
theorem slotFailure_has_witness (allowed : Slot → Prop) :
    SupportedWitness (slotFailure coordinates state incident allowed)
      (slotSupport coordinates state incident allowed) 1 := by
  rintro x i ⟨j, touch, proposed⟩
  refine ⟨{coordinates.proposal j}, by simp, ?_, ?_⟩
  · intro c hc
    exact ⟨j, touch, proposed, Finset.mem_singleton.mp hc⟩
  · intro y agree
    have he := agree (coordinates.proposal j) (Finset.mem_singleton_self _)
    exact ⟨j, touch, proposed.1, he.trans proposed.2⟩

/-- The trial failure when only proposals in the permitted set are
checked against the item's conflicts. -/
def trialFailure (allowed : I → Prop) (x : BitOutcome n) (i : I) : Prop :=
  ¬ state.OutsideF (fun j => allowed j ∧ (coordinates.input x).proposal j)
    (coordinates.input x).trial i

def trialSupport (allowed : I → Prop) (x : BitOutcome n) (i : I) (c : Fin n) : Prop :=
  (c = coordinates.trial i ∧ ¬ (coordinates.input x).trial i) ∨
    ∃ j, R.conflicts i j ∧ allowed j ∧ state.Proposed (coordinates.input x).proposal j ∧
      c = coordinates.proposal j

/-- A bad trial or a permitted conflicting proposal alone certifies
failure of the F test. -/
theorem trialFailure_has_witness (allowed : I → Prop) :
    SupportedWitness (trialFailure coordinates state allowed) (trialSupport coordinates state allowed) 1 := by
  intro x i h
  by_cases trial : (coordinates.input x).trial i
  · have existsConflict : ∃ j, R.conflicts i j ∧ allowed j ∧
        state.Proposed (coordinates.input x).proposal j := by
      by_contra absent
      exact h ⟨trial, fun j conflict hprop =>
        absent ⟨j, conflict, hprop.2.1, hprop.1, hprop.2.2⟩⟩
    obtain ⟨j, conflict, permitted, proposed⟩ := existsConflict
    refine ⟨{coordinates.proposal j}, by simp, ?_, ?_⟩
    · intro c hc
      exact .inr ⟨j, conflict, permitted, proposed, Finset.mem_singleton.mp hc⟩
    · intro y agree outsideF
      have he := agree (coordinates.proposal j) (Finset.mem_singleton_self _)
      exact outsideF.2 j conflict ⟨proposed.1, permitted, he.trans proposed.2⟩
  · refine ⟨{coordinates.trial i}, by simp, ?_, ?_⟩
    · intro c hc
      exact .inl ⟨Finset.mem_singleton.mp hc, trial⟩
    · intro y agree outsideF
      have he := agree (coordinates.trial i) (Finset.mem_singleton_self _)
      exact trial (he.symm.trans outsideF.1)

def rejectionSupport (x : BitOutcome n) (i : I) (c : Fin n) : Prop :=
  trialSupport coordinates state (fun _ => True) x i c ∨
    ∃ j, i ≠ j ∧ R.intersects i j ∧ state.Proposed (coordinates.input x).proposal j ∧
      c = coordinates.proposal j

/-- Given a proposal, one additional bit certifies its rejection. -/
theorem rejected_proposal_has_witness :
    SupportedWitness (fun x i => state.Proposed (coordinates.input x).proposal i ∧
      ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial i)
      (fun x i c => c = coordinates.proposal i ∨ rejectionSupport coordinates state x i c) 2 := by
  have proposedWitness : SupportedWitness (fun x i => state.Proposed (coordinates.input x).proposal i)
      (fun _ i c => c = coordinates.proposal i) 1 := by
    intro x i prop
    refine ⟨{coordinates.proposal i}, by simp, fun _ hc => Finset.mem_singleton.mp hc, ?_⟩
    intro y agree
    exact ⟨prop.1, (agree _ (Finset.mem_singleton_self _)).trans prop.2⟩
  have rejectionWitness : SupportedWitness (fun x i =>
      ¬ state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i ∨
        ∃ j, i ≠ j ∧ R.intersects i j ∧ state.Proposed (coordinates.input x).proposal j)
      (rejectionSupport coordinates state) 1 := by
    intro x i h
    rcases h with blocked | ⟨j, different, overlap, proposed⟩
    · obtain ⟨s, s_size, s_support, s_persist⟩ :=
        trialFailure_has_witness coordinates state (fun _ => True) x i
          (by simpa only [trialFailure, true_and] using blocked)
      refine ⟨s, s_size, fun c hc => .inl (s_support c hc), ?_⟩
      intro y agree
      left
      simpa only [trialFailure, true_and] using s_persist y agree
    · refine ⟨{coordinates.proposal j}, by simp, ?_, ?_⟩
      · intro c hc
        exact .inr ⟨j, different, overlap, proposed, Finset.mem_singleton.mp hc⟩
      · intro y agree
        exact .inr ⟨j, different, overlap, proposed.1,
          (agree _ (Finset.mem_singleton_self _)).trans proposed.2⟩
  have combined := proposedWitness.and rejectionWitness
  intro x i h
  have rejected : ¬ state.OutsideF (coordinates.input x).proposal (coordinates.input x).trial i ∨
      ∃ j, i ≠ j ∧ R.intersects i j ∧ state.Proposed (coordinates.input x).proposal j := by
    by_contra absent
    push Not at absent
    exact h.2 ⟨h.1, absent.1, absent.2⟩
  obtain ⟨s, s_size, s_support, s_persist⟩ := combined x i ⟨h.1, rejected⟩
  refine ⟨s, s_size, s_support, ?_⟩
  intro y agree
  obtain ⟨proposed, blocked | ⟨j, different, overlap, other⟩⟩ := s_persist y agree
  · exact ⟨proposed, fun accepted => blocked accepted.2.1⟩
  · exact ⟨proposed, fun accepted => accepted.2.2 j different overlap other⟩

/-- The deferred test asks for a disturbed eligible slot. -/
def deferredFailure (allowed : Slot → Prop) (x : BitOutcome n) (i : I) : Prop :=
  ∃ j, touchThrough incident allowed i j ∧ state.Proposed (coordinates.input x).proposal j ∧
    ¬ state.Accepted (coordinates.input x).proposal (coordinates.input x).trial j

def affectedProposal (x : BitOutcome n) (c : Fin n) (j : I) : Prop :=
  state.Proposed (coordinates.input x).proposal j ∧
    (c = coordinates.proposal j ∨ rejectionSupport coordinates state x j c)

def deferredSupport (allowed : Slot → Prop) (x : BitOutcome n) (i : I) (c : Fin n) : Prop :=
  ∃ j, touchThrough incident allowed i j ∧ affectedProposal coordinates state x c j

/-- The pair consisting of a proposal and a rejection cause certifies a
disturbed slot. -/
theorem deferredFailure_has_witness (allowed : Slot → Prop) :
    SupportedWitness (deferredFailure coordinates state incident allowed)
      (deferredSupport coordinates state incident allowed) 2 := by
  rintro x i ⟨j, touch, proposed, rejected⟩
  obtain ⟨s, s_size, s_support, s_persist⟩ :=
    rejected_proposal_has_witness coordinates state x j ⟨proposed, rejected⟩
  exact ⟨s, s_size, fun c hc => ⟨j, touch, proposed, s_support c hc⟩,
    fun y agree => ⟨j, touch, s_persist y agree⟩⟩

theorem fixed_slot_test_iff (slot : Slot) (x : BitOutcome n) (i : I) :
    slotFailure coordinates state incident (· ≠ slot) x i ↔
      slotTestFails state incident coordinates.input slot x i := by
  constructor
  · rintro ⟨j, ⟨z, hz, hi, hj⟩, proposed⟩
    exact ⟨z, j, hz, hi, hj, proposed⟩
  · rintro ⟨z, j, hz, hi, hj, proposed⟩
    exact ⟨j, ⟨z, hz, hi, hj⟩, proposed⟩

theorem fixed_slot_test_has_witness (slot : Slot) :
    SupportedWitness (slotTestFails state incident coordinates.input slot)
      (slotSupport coordinates state incident (· ≠ slot)) 1 :=
  (slotFailure_has_witness coordinates state incident (· ≠ slot)).congr
    (fixed_slot_test_iff coordinates state incident slot)

theorem fixed_slot_trial_iff (x : BitOutcome n) (i : I) :
    trialFailure coordinates state (fun _ => True) x i ↔ trialTestFails state coordinates.input x i := by
  simp [trialFailure, trialTestFails]

theorem fixed_slot_trial_has_witness :
    SupportedWitness (trialTestFails state coordinates.input)
      (trialSupport coordinates state (fun _ => True)) 1 :=
  (trialFailure_has_witness coordinates state (fun _ => True)).congr
    (fixed_slot_trial_iff coordinates state)

theorem fixed_slot_deferred_iff (slot : Slot) (x : BitOutcome n) (i : I) :
    (state.live i ∧ incident i slot) ∧ deferredFailure coordinates state incident (· ≠ slot) x i ↔
      state.DeferredAt incident (coordinates.input x).proposal (coordinates.input x).trial slot i := by
  constructor
  · rintro ⟨⟨live, atSlot⟩, j, ⟨z, hz, hi, hj⟩, proposed, rejected⟩
    exact ⟨live, atSlot, z, hz, hi, j, hj, proposed, rejected⟩
  · rintro ⟨live, atSlot, z, hz, hi, j, hj, proposed, rejected⟩
    exact ⟨⟨live, atSlot⟩, j, ⟨z, hz, hi, hj⟩, proposed, rejected⟩

theorem fixed_slot_deferred_has_witness (slot : Slot) :
    SupportedWitness
      (fun x => state.DeferredAt incident (coordinates.input x).proposal (coordinates.input x).trial slot)
      (deferredSupport coordinates state incident (· ≠ slot)) 3 :=
  (((deferredFailure_has_witness coordinates state incident (· ≠ slot)).guard
    (fun i => state.live i ∧ incident i slot)).congr
      (fixed_slot_deferred_iff coordinates state incident slot)).mono (by decide)

theorem fixed_item_test_iff (x : BitOutcome n) (i : I) :
    slotFailure coordinates state incident (fun _ => True) x i ↔
      conflictSlotTestFails state incident coordinates.input x i := by
  constructor
  · rintro ⟨j, ⟨z, _, hi, hj⟩, proposed⟩
    exact ⟨z, j, hi, hj, proposed⟩
  · rintro ⟨z, j, hi, hj, proposed⟩
    exact ⟨j, ⟨z, trivial, hi, hj⟩, proposed⟩

theorem fixed_item_test_has_witness :
    SupportedWitness (conflictSlotTestFails state incident coordinates.input)
      (slotSupport coordinates state incident (fun _ => True)) 1 :=
  (slotFailure_has_witness coordinates state incident (fun _ => True)).congr
    (fixed_item_test_iff coordinates state incident)

theorem fixed_item_trial_has_witness (root : I) :
    SupportedWitness (conflictTrialTestFails state coordinates.input root)
      (trialSupport coordinates state (· ≠ root)) 1 :=
  trialFailure_has_witness coordinates state (· ≠ root)

theorem fixed_item_deferred_iff (x : BitOutcome n) (i : I) :
    deferredFailure coordinates state incident (fun _ => True) x i ↔
      conflictDeferred state incident coordinates.input x i := by
  constructor
  · rintro ⟨j, ⟨z, _, hi, hj⟩, proposed, rejected⟩
    exact ⟨z, hi, j, hj, proposed, rejected⟩
  · rintro ⟨z, hi, j, hj, proposed, rejected⟩
    exact ⟨j, ⟨z, trivial, hi, hj⟩, proposed, rejected⟩

theorem fixed_item_deferred_has_witness :
    SupportedWitness (conflictDeferred state incident coordinates.input)
      (deferredSupport coordinates state incident (fun _ => True)) 3 :=
  ((deferredFailure_has_witness coordinates state incident (fun _ => True)).congr
    (fixed_item_deferred_iff coordinates state incident)).mono (by decide)

end Tests

end
end WeakTotalColoring.Talagrand.NibbleConcentration
