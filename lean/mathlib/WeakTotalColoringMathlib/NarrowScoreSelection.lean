import WeakTotalColoringMathlib.NarrowPairBudget
import WeakTotalColoringMathlib.FiniteScoreIntervals

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices SlotReplacement

universe u v w t
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

def scoreBucket (coefficient : L.SlotCell → ℕ) (j : ℕ) : Finset L.SlotCell :=
  (L.eligibleChoices old early).filter (fun e => 2^j ≤ coefficient e ∧ coefficient e < 2^(j+1))

theorem atomParameter_eq_atomWeight (cap : L.Capacity old early) {cells : Finset L.SlotCell}
    (injective : (cells : Set L.SlotCell).InjOn Sigma.fst) :
    (L.replacementLaw old early cap).atomParameter (L.atomScope cells) =
      AtomicWitnessBudget.atomWeight (L.slotCellWeight old early cap) cells := by
  unfold Law.atomParameter atomScope AtomicWitnessBudget.atomRead AtomicWitnessBudget.atomWeight
  rw [Finset.prod_image injective]
  apply Finset.prod_congr rfl
  intro e _
  change 2/(cap.minimum e.1.1:ℚ) = 2*(1/(cap.minimum e.1.1:ℚ))
  ring

def chosenCells (choice : L.Assignment) : Finset L.SlotCell :=
  Finset.univ.image (fun j : L.Slot => ⟨j,choice j⟩)

omit [Fintype V] [Fintype C] in
theorem mem_chosenCells (choice : L.Assignment) (e : L.SlotCell) :
    e ∈ L.chosenCells choice ↔ choice e.1 = e.2 := by
  obtain ⟨j,c⟩ := e
  constructor
  · intro listed
    obtain ⟨k,_,equal⟩ := Finset.mem_image.mp listed
    have h : k = j := congrArg Sigma.fst equal
    subst k
    exact eq_of_heq (Sigma.mk.inj_iff.mp equal).2
  · intro h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [h]⟩

omit [Fintype V] [Fintype C] in
theorem sum_chosenCells (choice : L.Assignment) (coefficient : L.SlotCell → ℕ) :
    (∑ e ∈ L.chosenCells choice, coefficient e) = ∑ j : L.Slot, coefficient ⟨j,choice j⟩ := by
  unfold chosenCells
  rw [Finset.sum_image (fun _ _ _ _ equal => congrArg Sigma.fst equal)]

/-- Control all narrow score tests at once, using one conditional local
lemma for color conflicts and the score-interval witnesses. -/
theorem exists_result_with_score_caps (cap : L.Capacity old early)
    (early_outside : ∀ x, early.Domain x → ∀ b, x ∉ L.block b)
    {I : Type t} (tests : Finset I) (coefficient : I → L.SlotCell → ℕ)
    (bands : I → Finset ℕ) (count : I → ℕ → ℕ)
    (positive : ∀ i ∈ tests, ∀ d ∈ bands i, 0 < count i d)
    (cover : ∀ i ∈ tests, ∀ e ∈ L.eligibleChoices old early, 0 < coefficient i e → (coefficient i e).log2 ∈ bands i)
    (budget : ∀ j,
      (∑ p ∈ (L.crossPairs old early).filter (fun p => j ∈ L.atomScope (L.pairCells p)),
        (L.replacementLaw old early cap).atomParameter (L.atomScope (L.pairCells p))) +
      (∑ i ∈ tests, ∑ d ∈ bands i,
        ∑ s ∈ (AtomicWitnessBudget.bucketAtoms Sigma.fst (L.scoreBucket old early (coefficient i) d) (count i d)).filter
          (fun s => j ∈ L.atomScope s), AtomicWitnessBudget.atomWeight (L.slotCellWeight old early cap) s) ≤ 1/4) :
    ∃ result : L.Result old early, ∀ i ∈ tests,
      (∑ j : L.Slot, coefficient i ⟨j,result.choice j⟩) ≤ ∑ d ∈ bands i, (count i d-1)*(2^(d+1)-1) := by
  let testBands := tests.sigma bands
  let atoms (i : Σ _ : I, ℕ) := AtomicWitnessBudget.bucketAtoms Sigma.fst
    (L.scoreBucket old early (coefficient i.1) i.2) (count i.1 i.2)
  let aux := testBands.sigma atoms
  let witness (p : Σ _ : (Σ _ : I, ℕ), Finset L.SlotCell) := p.2
  have auxInj (p : Σ _ : (Σ _ : I, ℕ), Finset L.SlotCell) (hp : p ∈ aux) :
      (witness p : Set L.SlotCell).InjOn Sigma.fst :=
    (AtomicWitnessBudget.mem_bucketAtoms _ _ _ _ |>.mp (Finset.mem_sigma.mp hp).2).2.2
  have auxNonempty (p : Σ _ : (Σ _ : I, ℕ), Finset L.SlotCell) (hp : p ∈ aux) : (witness p).Nonempty := by
    obtain ⟨hBand,hAtoms⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hTest,hBand⟩ := Finset.mem_sigma.mp hBand
    have hCard := ((AtomicWitnessBudget.mem_bucketAtoms _ _ _ _).mp hAtoms).2.1
    exact Finset.card_pos.mp (hCard ▸ positive p.1.1 hTest p.1.2 hBand)
  have hBudget (j : L.Slot) :
      (∑ p ∈ (L.crossPairs old early).filter (fun p => j ∈ L.atomScope (L.pairCells p)),
        (L.replacementLaw old early cap).atomParameter (L.atomScope (L.pairCells p))) +
      (∑ i ∈ aux.filter (fun i => j ∈ L.atomScope (witness i)),
        (L.replacementLaw old early cap).atomParameter (L.atomScope (witness i))) ≤ 1/4 := by
    have hSum :
        (∑ i ∈ aux.filter (fun i => j ∈ L.atomScope (witness i)),
          (L.replacementLaw old early cap).atomParameter (L.atomScope (witness i))) =
          ∑ i ∈ testBands, ∑ s ∈ (atoms i).filter (fun s => j ∈ L.atomScope s),
            AtomicWitnessBudget.atomWeight (L.slotCellWeight old early cap) s := by
      have eq : aux.filter (fun i => j ∈ L.atomScope (witness i)) =
          testBands.sigma (fun i => (atoms i).filter (fun s => j ∈ L.atomScope s)) := by
        ext p
        simp [aux,witness,and_assoc]
      rw [eq, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro s hs
      exact L.atomParameter_eq_atomWeight old early cap
        (auxInj ⟨i,s⟩ (Finset.mem_sigma.mpr ⟨hi,(Finset.mem_filter.mp hs).1⟩))
    rw [hSum, Finset.sum_sigma]
    exact budget j
  obtain ⟨result,avoids⟩ := L.exists_result_with_atoms old early cap early_outside aux witness auxNonempty auxInj hBudget
  refine ⟨result,?_⟩
  intro i hi
  rw [← L.sum_chosenCells]
  apply sum_scores_le_interval_caps (L.chosenCells result.choice) (coefficient i) (bands i)
    (L.scoreBucket old early (coefficient i)) (count i) (fun d => 2^(d+1)-1)
  · intro e he positive
    have chosen := (L.mem_chosenCells result.choice e).mp he
    have listed : e ∈ L.eligibleChoices old early := (L.mem_eligibleChoices old early e).mpr
      (chosen ▸ result.eligible e.1)
    have small : 2^(coefficient i e).log2 ≤ coefficient i e := Nat.log2_self_le (Nat.ne_of_gt positive)
    have large : coefficient i e < 2^((coefficient i e).log2+1) := Nat.lt_log2_self
    exact ⟨(coefficient i e).log2,cover i hi e listed positive,Finset.mem_filter.mpr ⟨listed,small,large⟩,by omega⟩
  · intro d hd
    by_contra! tooMany
    obtain ⟨s,hSub,hCard⟩ := Finset.exists_subset_card_eq tooMany
    have hAtom : s ∈ atoms ⟨i,d⟩ := by
      apply (AtomicWitnessBudget.mem_bucketAtoms _ _ _ _).mpr
      refine ⟨fun e he => (Finset.mem_filter.mp (hSub he)).2,hCard,?_⟩
      intro e he f hf equal
      have he' := (L.mem_chosenCells result.choice e).mp (Finset.mem_filter.mp (hSub he)).1
      have hf' := (L.mem_chosenCells result.choice f).mp (Finset.mem_filter.mp (hSub hf)).1
      exact Sigma.ext equal (heq_of_eq (he'.symm.trans (equal.symm ▸ hf')))
    have hAux : (⟨⟨i,d⟩,s⟩ : Σ _ : (Σ _ : I, ℕ), Finset L.SlotCell) ∈ aux :=
      Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨hi,hd⟩,hAtom⟩
    exact avoids ⟨⟨i,d⟩,s⟩ hAux (fun e he =>
      (L.mem_chosenCells result.choice e).mp (Finset.mem_filter.mp (hSub he)).1)

end
end WeakTotalColoring.NarrowCells.Layout
