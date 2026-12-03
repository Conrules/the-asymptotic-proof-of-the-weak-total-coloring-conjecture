import WeakTotalColoringMathlib.CandidateInput

namespace WeakTotalColoring

universe u v w z

noncomputable section
open scoped Classical BigOperators
open MainOperationExperiment

namespace MainOperationExperiment

variable {a n : ℕ} {Label : Type u}
variable (d : MainOperationExperiment n Label (Fin a → Bool))

theorem ambientIndex_injective (a n : ℕ) : Function.Injective (ambientIndex a n) := by
  intro i j h
  have hValue := congrArg (fun x : Fin (a + (n + n)) => x.val) h
  exact Fin.ext hValue

theorem proposalIndex_injective (a n : ℕ) : Function.Injective (proposalIndex a n) := by
  intro i j same
  have h := congrArg Fin.val same
  change a + i.val = a + j.val at h
  exact Fin.ext (by omega)

theorem acceptanceIndex_injective (a n : ℕ) : Function.Injective (acceptanceIndex a n) := by
  intro i j same
  have h := congrArg Fin.val same
  change a + (n + i.val) = a + (n + j.val) at h
  exact Fin.ext (by omega)

theorem proposal_ne_ambient (i : Fin n) (j : Fin a) : proposalIndex a n i ≠ ambientIndex a n j := by
  intro h
  have he := congrArg Fin.val h
  change a + i.val = j.val at he
  have hj := j.isLt
  omega

theorem acceptance_ne_ambient (i : Fin n) (j : Fin a) : acceptanceIndex a n i ≠ ambientIndex a n j := by
  intro h
  have he := congrArg Fin.val h
  change a + (n + i.val) = j.val at he
  have hj := j.isLt
  omega

theorem acceptance_ne_proposal (i j : Fin n) : acceptanceIndex a n i ≠ proposalIndex a n j := by
  intro h
  have he := congrArg Fin.val h
  change a + (n + i.val) = a + j.val at he
  have hj := j.isLt
  omega

theorem ambient_of_retainedReads (masks : Fin n → PermissionMask.Mask a) (i : Fin n) (j : Fin a)
    (h : ambientIndex a n j ∈ d.retainedReads masks i) : j ∈ PermissionMask.reads (masks i) := by
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
      exact ambientIndex_injective a n e ▸ hk
    · obtain ⟨k, _, e⟩ := Finset.mem_image.mp h
      exact (proposal_ne_ambient k j e).elim
  · exact (acceptance_ne_ambient i j (Finset.mem_singleton.mp h).symm).elim

theorem proposal_of_retainedReads (masks : Fin n → PermissionMask.Mask a) (i j : Fin n)
    (h : proposalIndex a n j ∈ d.retainedReads masks i) : i ∈ (d.competitors j).toFinset ∪ {j} := by
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨k, _, e⟩ := Finset.mem_image.mp h
      exact (proposal_ne_ambient j k e.symm).elim
    · obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
      have hj : j ∈ (d.competitors i).toFinset ∪ {i} := proposalIndex_injective a n e ▸ hk
      rcases Finset.mem_union.mp hj with hc | hs
      · obtain ⟨ne, label, hI, hJ⟩ := (d.mem_competitors i j).mp (List.mem_toFinset.mp hc)
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr ((d.mem_competitors j i).mpr ⟨ne.symm,label,hJ,hI⟩))
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Finset.mem_singleton.mp hs).symm)
  · exact (acceptance_ne_proposal i j (Finset.mem_singleton.mp h).symm).elim

theorem acceptance_of_retainedReads (masks : Fin n → PermissionMask.Mask a) (i j : Fin n)
    (h : acceptanceIndex a n j ∈ d.retainedReads masks i) : i = j := by
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨k, _, e⟩ := Finset.mem_image.mp h
      exact (acceptance_ne_ambient j k e.symm).elim
    · obtain ⟨k, _, e⟩ := Finset.mem_image.mp h
      exact (acceptance_ne_proposal j k e.symm).elim
  · exact (acceptanceIndex_injective a n (Finset.mem_singleton.mp h)).symm

end MainOperationExperiment

namespace CandidateHostData

variable {a n : ℕ} {Label : Type u} {d : MainOperationExperiment n Label (Fin a → Bool)}
    {S : Type v} {T : Type w} {O : Type z} (data : CandidateHostData d S T O)

def ambientMainItems (j : Fin a) : Finset (Fin n) :=
  Finset.univ.filter (fun i => j ∈ PermissionMask.reads (data.permission i))

def ambientReserveItems (j : Fin a) : Finset O :=
  data.reserves.filter (fun o => j ∈ PermissionMask.reads (data.legality o))

theorem readingItems_ambient_le (j : Fin a) :
    (data.tests.readingItems (ambientIndex a n j)).card ≤
      (data.ambientMainItems j).card + (data.ambientReserveItems j).card := by
  have hSubset : data.tests.readingItems (ambientIndex a n j) ⊆
      (data.ambientMainItems j).image Sum.inl ∪ (data.ambientReserveItems j).image Sum.inr := by
    intro i hi
    have h := Finset.mem_filter.mp hi
    cases i with
    | inl k =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        d.ambient_of_retainedReads data.permission k j h.2⟩, rfl⟩)
    | inr o =>
      have hMem : o ∈ data.reserves := by
        have hi' := h.1
        change Sum.inr o ∈ (Finset.univ : Finset (Fin n)).image Sum.inl ∪ data.reserves.image Sum.inr at hi'
        simpa [Finset.mem_union, Finset.mem_image] using hi'
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h.2
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨o, Finset.mem_filter.mpr ⟨hMem, ambientIndex_injective a n he ▸ hk⟩, rfl⟩)
  refine (Finset.card_le_card hSubset).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

theorem readingItems_proposal_le (j : Fin n) :
    (data.tests.readingItems (proposalIndex a n j)).card ≤ (d.competitors j).length + 1 := by
  have hSubset : data.tests.readingItems (proposalIndex a n j) ⊆
      ((d.competitors j).toFinset ∪ {j}).image (Sum.inl : Fin n → Fin n ⊕ O) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    cases i with
    | inl k => exact Finset.mem_image.mpr ⟨k, d.proposal_of_retainedReads data.permission k j h, rfl⟩
    | inr o =>
      obtain ⟨k, _, e⟩ := Finset.mem_image.mp h
      exact (proposal_ne_ambient j k e.symm).elim
  refine (Finset.card_le_card hSubset).trans (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_))
  rw [Finset.card_singleton]
  exact Nat.add_le_add_right (List.toFinset_card_le _) _

theorem readingItems_acceptance_le (j : Fin n) :
    (data.tests.readingItems (acceptanceIndex a n j)).card ≤ 1 := by
  have hSubset : data.tests.readingItems (acceptanceIndex a n j) ⊆ ({Sum.inl j} : Finset (Fin n ⊕ O)) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    cases i with
    | inl k =>
      exact Finset.mem_singleton.mpr (congrArg Sum.inl (d.acceptance_of_retainedReads data.permission k j h))
    | inr o =>
      obtain ⟨k, _, e⟩ := Finset.mem_image.mp h
      exact (acceptance_ne_ambient j k e.symm).elim
  simpa only [Finset.card_singleton] using Finset.card_le_card hSubset

theorem influences_le_column (r : S ⊕ T) (hr : r ∈ data.tests.rows) (j : Fin (a + (n + n))) :
    (data.tests.influences r j).card ≤ (data.tests.readingItems j).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨listed, read⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨data.tests.listed r hr listed, read⟩

theorem influences_ambient_slot_le (s : S) (j : Fin a) :
    (data.tests.influences (Sum.inl s) (ambientIndex a n j)).card ≤
      (((data.host.incident s).toFinset).filter (fun i => j ∈ PermissionMask.reads (data.permission i))).card := by
  have hSubset : data.tests.influences (Sum.inl s) (ambientIndex a n j) ⊆
      (((data.host.incident s).toFinset).filter (fun i => j ∈ PermissionMask.reads (data.permission i))).image
        (Sum.inl : Fin n → Fin n ⊕ O) := by
    intro i hi
    obtain ⟨hSlot, hAmbient⟩ := Finset.mem_filter.mp hi
    obtain ⟨op, hOp, rfl⟩ := Finset.mem_image.mp hSlot
    exact Finset.mem_image.mpr ⟨op, Finset.mem_filter.mpr
      ⟨hOp, d.ambient_of_retainedReads data.permission op j hAmbient⟩, rfl⟩
  exact (Finset.card_le_card hSubset).trans Finset.card_image_le

theorem influences_ambient_reserve_le (t : T) (j : Fin a) :
    (data.tests.influences (Sum.inr t) (ambientIndex a n j)).card ≤
      ((data.reserveRow t).filter (fun o => j ∈ PermissionMask.reads (data.legality o))).card := by
  have hSubset : data.tests.influences (Sum.inr t) (ambientIndex a n j) ⊆
      ((data.reserveRow t).filter (fun o => j ∈ PermissionMask.reads (data.legality o))).image
        (Sum.inr : O → Fin n ⊕ O) := by
    intro i hi
    obtain ⟨hSlot, hAmbient⟩ := Finset.mem_filter.mp hi
    obtain ⟨o, hO, rfl⟩ := Finset.mem_image.mp hSlot
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hAmbient
    exact Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨hO, ambientIndex_injective a n he ▸ hk⟩, rfl⟩
  exact (Finset.card_le_card hSubset).trans Finset.card_image_le

theorem rowsUsing_main_le (i : Fin n) :
    (data.tests.rowsUsing (Sum.inl i)).card ≤ (data.host.slots.filter (data.host.contains i)).length := by
  let slots := (data.host.slots.filter (data.host.contains i)).toFinset
  have hSubset : data.tests.rowsUsing (Sum.inl i) ⊆ slots.image (Sum.inl : S → S ⊕ T) := by
    intro r hr
    have hRead := (data.tests.mem_rowsUsing.mp hr).2
    cases r with
    | inl s =>
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hRead
      have e : j = i := Sum.inl.inj he
      subst j
      have hAt : data.host.contains i s = true := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      exact Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨data.host.mem_slots s, hAt⟩), rfl⟩
    | inr t =>
      obtain ⟨o, _, he⟩ := Finset.mem_image.mp hRead
      cases he
  exact (Finset.card_le_card hSubset).trans (Finset.card_image_le.trans (List.toFinset_card_le _))

theorem rowsUsing_reserve_le (o : O) : (data.tests.rowsUsing (Sum.inr o)).card ≤ 1 := by
  have hSubset : data.tests.rowsUsing (Sum.inr o) ⊆ ({Sum.inr (data.targetOf o)} : Finset (S ⊕ T)) := by
    intro r hr
    have hRead := (data.tests.mem_rowsUsing.mp hr).2
    cases r with
    | inl s =>
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hRead
      cases he
    | inr t =>
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hRead
      have e : p = o := Sum.inr.inj he
      subst p
      exact Finset.mem_singleton.mpr (congrArg Sum.inr (Finset.mem_filter.mp hp).2.symm)
  simpa only [Finset.card_singleton] using Finset.card_le_card hSubset

/-- Convert the geometric scope counts for ambient variables, proposal competitors,
and reserve options into the occurrence caps required by the candidate-input theorem. -/
def occurrenceCaps_of_geometric_counts
    (D C h beta : ℝ) (readCap k : ℕ) (hk : 1 ≤ k) (hUniform : data.host.IsUniform k)
    (hMainRead : ∀ i, PermissionMask.testsUsed (data.permission i) + (d.competitors i).length + 2 ≤ readCap)
    (hReserveRead : ∀ o ∈ data.reserves, PermissionMask.testsUsed (data.legality o) ≤ readCap)
    (hSlotRow : ∀ s ∈ data.testedSlots, (data.host.degree s : ℝ) * (readCap : ℝ) ≤ C * D)
    (hReserveRow : ∀ t ∈ data.reserveTargets, ((data.reserveRow t).card : ℝ) * (readCap : ℝ) ≤ C * D)
    (hAmbientColumn : ∀ j, (((data.ambientMainItems j).card : ℝ) + ((data.ambientReserveItems j).card : ℝ)) *
      (k : ℝ) ≤ C * D)
    (hProposalColumn : ∀ j, (((d.competitors j).length : ℝ) + 1) * (k : ℝ) ≤ C * D)
    (hAcceptanceColumn : (k : ℝ) ≤ C * D)
    (hAmbientSlot : ∀ s ∈ data.testedSlots, ∀ j ∉ data.slotParameters s,
      ((((data.host.incident s).toFinset).filter (fun i => j ∈ PermissionMask.reads (data.permission i))).card : ℝ) ≤
        beta * D)
    (hAmbientReserve : ∀ t ∈ data.reserveTargets, ∀ j,
      (((data.reserveRow t).filter (fun o => j ∈ PermissionMask.reads (data.legality o))).card : ℝ) ≤ beta * D)
    (hProposalPair : ∀ j, ((d.competitors j).length : ℝ) + 1 ≤ beta * D)
    (hAcceptancePair : 1 ≤ beta * D)
    (hParameterMultiplicity : ∀ j,
      ((data.tests.rows.filter (fun r => j ∈ data.tests.parameters r)).card : ℝ) ≤ h) :
    CandidateOccurrenceCaps data.tests D C h beta := by
  have hSlot (s : S) (hs : Sum.inl s ∈ data.tests.rows) : s ∈ data.testedSlots := by
    change Sum.inl s ∈ data.testedSlots.image Sum.inl ∪ data.reserveTargets.image Sum.inr at hs
    simpa [Finset.mem_union, Finset.mem_image] using hs
  have hTarget (t : T) (ht : Sum.inr t ∈ data.tests.rows) : t ∈ data.reserveTargets := by
    change Sum.inr t ∈ data.testedSlots.image Sum.inl ∪ data.reserveTargets.image Sum.inr at ht
    simpa [Finset.mem_union, Finset.mem_image] using ht
  refine ⟨readCap, k, ?_, ?_, ?_, ?_, ?_, hParameterMultiplicity⟩
  · intro i hi
    cases i with
    | inl i => exact (d.retainedReads_card_le data.permission i).trans (hMainRead i)
    | inr o =>
      change Sum.inr o ∈ (Finset.univ : Finset (Fin n)).image Sum.inl ∪ data.reserves.image Sum.inr at hi
      have h := hReserveRead o (by simpa [Finset.mem_union, Finset.mem_image] using hi)
      change ((PermissionMask.reads (data.legality o)).image (ambientIndex a n)).card ≤ _
      exact Finset.card_image_le.trans ((PermissionMask.reads_card_eq_testsUsed _).le.trans h)
  · intro i _
    cases i with
    | inl i => exact (data.rowsUsing_main_le i).trans (hUniform i).le
    | inr o => exact (data.rowsUsing_reserve_le o).trans hk
  · intro r hr
    cases r with
    | inl s =>
      have hc : (data.tests.rowItems (Sum.inl s)).card ≤ data.host.degree s := by
        change ((data.host.incident s).toFinset.image (Sum.inl : Fin n → Fin n ⊕ O)).card ≤ _
        exact Finset.card_image_le.trans (List.toFinset_card_le _)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)).trans (hSlotRow s (hSlot s hr))
    | inr t =>
      have hc : (data.tests.rowItems (Sum.inr t)).card ≤ (data.reserveRow t).card := Finset.card_image_le
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)).trans (hReserveRow t (hTarget t hr))
  · intro j
    refine Fin.addCases (fun r => ?_) (fun add => Fin.addCases (fun i => ?_) (fun i => ?_) add) j
    · have hc : ((data.tests.readingItems (ambientIndex a n r)).card : ℝ) ≤
          ((data.ambientMainItems r).card : ℝ) + ((data.ambientReserveItems r).card : ℝ) := by
        exact_mod_cast data.readingItems_ambient_le r
      exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (hAmbientColumn r)
    · have hc : ((data.tests.readingItems (proposalIndex a n i)).card : ℝ) ≤ ((d.competitors i).length : ℝ) + 1 := by
        exact_mod_cast data.readingItems_proposal_le i
      exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (hProposalColumn i)
    · have hc : ((data.tests.readingItems (acceptanceIndex a n i)).card : ℝ) ≤ 1 := by
        exact_mod_cast data.readingItems_acceptance_le i
      exact ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (one_mul _)).trans hAcceptanceColumn
  · intro r hr j
    refine Fin.addCases (fun c => ?_) (fun add => Fin.addCases (fun i => ?_) (fun i => ?_) add) j
    · intro away
      cases r with
      | inl s =>
        have hAway : c ∉ data.slotParameters s := fun h => away (Finset.mem_image.mpr ⟨c, h, rfl⟩)
        exact (show ((data.tests.influences (Sum.inl s) (ambientIndex a n c)).card : ℝ) ≤ _ by
          exact_mod_cast data.influences_ambient_slot_le s c).trans (hAmbientSlot s (hSlot s hr) c hAway)
      | inr t =>
        exact (show ((data.tests.influences (Sum.inr t) (ambientIndex a n c)).card : ℝ) ≤ _ by
          exact_mod_cast data.influences_ambient_reserve_le t c).trans (hAmbientReserve t (hTarget t hr) c)
    · intro _
      exact (show ((data.tests.influences r (proposalIndex a n i)).card : ℝ) ≤ ((d.competitors i).length : ℝ) + 1 by
        exact_mod_cast (data.influences_le_column r hr _).trans (data.readingItems_proposal_le i)).trans (hProposalPair i)
    · intro _
      exact (show ((data.tests.influences r (acceptanceIndex a n i)).card : ℝ) ≤ 1 by
        exact_mod_cast (data.influences_le_column r hr _).trans (data.readingItems_acceptance_le i)).trans hAcceptancePair

end CandidateHostData

end
end WeakTotalColoring
