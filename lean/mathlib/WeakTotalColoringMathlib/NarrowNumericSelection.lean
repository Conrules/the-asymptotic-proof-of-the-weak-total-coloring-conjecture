import WeakTotalColoringMathlib.NarrowScoreSelection
import WeakTotalColoringMathlib.AtomicWitnessEntropy

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices SlotReplacement AtomicWitnessBudget

universe u v w t
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

def bucketReads (bucket : Finset L.SlotCell) (j : L.Slot) : Prop :=
  ∃ e ∈ bucket, e.1 = j

def bucketCharge (cap : L.Capacity old early) (bucket : Finset L.SlotCell)
    (count : ℕ) (j : L.Slot) : ℚ :=
  ∑ s ∈ (bucketAtoms Sigma.fst bucket count).filter (fun s => j ∈ L.atomScope s),
    atomWeight (L.slotCellWeight old early cap) s

omit [Fintype B] [Fintype V] [Fintype C] in
theorem bucketCharge_zero_of_not_reads (cap : L.Capacity old early) (bucket : Finset L.SlotCell)
    (count : ℕ) (j : L.Slot) (absent : ¬ L.bucketReads bucket j) :
    L.bucketCharge old early cap bucket count j = 0 := by
  have empty : (bucketAtoms Sigma.fst bucket count).filter (fun s => j ∈ L.atomScope s) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨sub,touches⟩ := Finset.mem_filter.mp hs
    obtain ⟨e,he,hj⟩ := Finset.mem_image.mp touches
    exact absent ⟨e,((mem_bucketAtoms _ _ _ _).mp sub).1 he,hj⟩
  unfold bucketCharge
  rw [empty,Finset.sum_empty]

omit [Fintype V] [Fintype C] in
private theorem bucket_slot_weight_le_four (cap : L.Capacity old early) (bucket : Finset L.SlotCell)
    (sub : bucket ⊆ L.eligibleChoices old early)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b) (j : L.Slot) :
    (∑ e ∈ bucket.filter (fun e => e.1 = j), 2 * L.slotCellWeight old early cap e) ≤ 4 := by
  let atSlot := bucket.filter (fun e => e.1 = j)
  have cardinal : atSlot.card ≤ (L.eligible old early j.1).card := by
    apply Finset.card_le_card_of_injOn Sigma.snd
    · intro p hp
      obtain ⟨listed,eq⟩ := Finset.mem_filter.mp hp
      have good := (L.mem_eligibleChoices old early p).mp (sub listed)
      rw [show p.1.1 = j.1 from congrArg Sigma.fst eq] at good
      exact good
    · intro p hp q hq eq
      exact Sigma.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) (heq_of_eq eq)
  have hCard : (atSlot.card:ℚ) ≤ 2*(cap.minimum j.1:ℚ) := by
    exact_mod_cast cardinal.trans (half j.1 (Nat.zero_lt_of_lt j.2.isLt))
  have hPos : (0:ℚ) < cap.minimum j.1 := by exact_mod_cast cap.positive j.1 (Nat.zero_lt_of_lt j.2.isLt)
  calc
    _ = ∑ _ ∈ atSlot, 2*(1/(cap.minimum j.1:ℚ)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hEq : e.1.1 = j.1 := congrArg Sigma.fst (Finset.mem_filter.mp he).2
      simp only [slotCellWeight,hEq]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have nonneg : 0 ≤ (2:ℚ)*(1/(cap.minimum j.1:ℚ)) :=
        mul_nonneg (by norm_num) (one_div_nonneg.mpr hPos.le)
      refine (mul_le_mul_of_nonneg_right hCard nonneg).trans_eq ?_
      calc
        _ = 4 * ((cap.minimum j.1:ℚ)/(cap.minimum j.1:ℚ)) := by ring
        _ = 4 := by rw [div_self hPos.ne',mul_one]

omit [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
private theorem bucketMass_pos_of_nonempty (cap : L.Capacity old early) (bucket : Finset L.SlotCell)
    (nonempty : bucket.Nonempty) : 0 < bucketMass (L.slotCellWeight old early cap) bucket := by
  obtain ⟨e,he⟩ := nonempty
  have hFloor : (0:ℚ) < cap.minimum e.1.1 := by exact_mod_cast cap.positive e.1.1 (Nat.zero_lt_of_lt e.1.2.isLt)
  apply (one_div_pos.mpr hFloor).trans_le
  exact Finset.single_le_sum (fun e _ => L.slotCellWeight_nonneg old early cap e) he

omit [Fintype V] [Fintype C] in
theorem bucketCharge_le_half_power (cap : L.Capacity old early) (bucket : Finset L.SlotCell)
    (sub : bucket ⊆ L.eligibleChoices old early)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b)
    (count baseSize : ℕ) (basePositive : 0 < baseSize) (large : baseSize+1 ≤ count)
    (small : (2 * Real.exp 1 * (bucketMass (L.slotCellWeight old early cap) bucket : ℝ))/(count-1:ℕ) ≤ 1/2)
    (j : L.Slot) :
    (L.bucketCharge old early cap bucket count j : ℝ) ≤ 4*(1/2:ℝ)^baseSize := by
  by_cases nonempty : bucket.Nonempty
  · let k := count-1
    have kPos : 0 < k := by omega
    have countEq : count = k+1 := by omega
    have massPos := L.bucketMass_pos_of_nonempty old early cap bucket nonempty
    have hBudget := bucket_atom_budget_le_small_ratio Sigma.fst (L.slotCellWeight old early cap)
      (L.slotCellWeight_nonneg old early cap) bucket k kPos massPos j
    have hSmall : (2 * Real.exp 1 * (bucketMass (L.slotCellWeight old early cap) bucket : ℝ))/(k:ℝ) ≤ 1/2 := small
    have hP : 0 ≤ (2 * Real.exp 1 * (bucketMass (L.slotCellWeight old early cap) bucket : ℝ))/(k:ℝ) := by
      have hC : 0 ≤ (bucketMass (L.slotCellWeight old early cap) bucket : ℝ) := by exact_mod_cast massPos.le
      positivity
    have hPow := (pow_le_pow_left₀ hP hSmall k).trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show baseSize ≤ k by omega))
    have hCoeff : ((∑ e ∈ bucket.filter (fun e => e.1 = j), 2 * L.slotCellWeight old early cap e : ℚ) : ℝ) ≤ 4 :=
      by exact_mod_cast L.bucket_slot_weight_le_four old early cap bucket sub half j
    rw [countEq]
    refine hBudget.trans (mul_le_mul hCoeff hPow (pow_nonneg hP _) (by norm_num))
  · rw [L.bucketCharge_zero_of_not_reads old early cap bucket count j
      (fun ⟨e,he,_⟩ => nonempty ⟨e,he⟩),Rat.cast_zero]
    positivity

def relevantScoreBands {I : Type t} (tests : Finset I) (bands : I → Finset ℕ)
    (coefficient : I → L.SlotCell → ℕ) (j : L.Slot) : Finset (Σ _ : I, ℕ) :=
  (tests.sigma bands).filter
    (fun p => L.bucketReads (L.scoreBucket old early (coefficient p.1) p.2) j)

/-- Quantitative narrow selection from the actual exterior-degree cap,
score-bin masses, and number of score bins incident with a slot. -/
theorem exists_result_with_numeric_scores (cap : L.Capacity old early)
    (early_outside : ∀ x, early.Domain x → ∀ b, x ∉ L.block b)
    (K : ℕ) (R : ℚ) (nonneg : 0 ≤ R)
    (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b)
    (exterior : ∀ b x, x ∈ L.goodRows b → (L.exteriorNeighbors (G := G) b x).card ≤ K)
    {I : Type t} (tests : Finset I) (coefficient : I → L.SlotCell → ℕ) (bands : I → Finset ℕ)
    (count : I → ℕ → ℕ) (baseSize M : ℕ) (positive : 0 < baseSize)
    (large : ∀ i ∈ tests, ∀ d ∈ bands i, baseSize+1 ≤ count i d)
    (cover : ∀ i ∈ tests, ∀ e ∈ L.eligibleChoices old early, 0 < coefficient i e → (coefficient i e).log2 ∈ bands i)
    (small : ∀ i ∈ tests, ∀ d ∈ bands i,
      (2 * Real.exp 1 * (bucketMass (L.slotCellWeight old early cap)
        (L.scoreBucket old early (coefficient i) d) : ℝ))/(count i d-1:ℕ) ≤ 1/2)
    (incidence : ∀ j, (L.relevantScoreBands old early tests bands coefficient j).card ≤ M)
    (numeric : 16*(K:ℝ)*(R:ℝ) + (M:ℝ)*(4*(1/2:ℝ)^baseSize) ≤ 1/4) :
    ∃ result : L.Result old early, ∀ i ∈ tests,
      (∑ j : L.Slot, coefficient i ⟨j,result.choice j⟩) ≤ ∑ d ∈ bands i, (count i d-1)*(2^(d+1)-1) := by
  apply L.exists_result_with_score_caps old early cap early_outside tests coefficient bands count
    (fun i hi d hd => by have := large i hi d hd; omega) cover
  intro j
  let scoreBudget (p : Σ _ : I, ℕ) :=
    L.bucketCharge old early cap (L.scoreBucket old early (coefficient p.1) p.2) (count p.1 p.2) j
  let relevant := L.relevantScoreBands old early tests bands coefficient j
  have hSum :
      (∑ i ∈ tests, ∑ d ∈ bands i, L.bucketCharge old early cap (L.scoreBucket old early (coefficient i) d)
        (count i d) j) = ∑ p ∈ relevant, scoreBudget p := by
    calc
      _ = ∑ p ∈ tests.sigma bands, scoreBudget p := (Finset.sum_sigma tests bands scoreBudget).symm
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hn
        apply L.bucketCharge_zero_of_not_reads old early
        intro h
        exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
  have hScores : ((∑ p ∈ relevant, scoreBudget p : ℚ) : ℝ) ≤ (M:ℝ)*(4*(1/2:ℝ)^baseSize) := by
    rw [Rat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ relevant, (4*(1/2:ℝ)^baseSize) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hi,hd⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1
        exact L.bucketCharge_le_half_power old early cap _ (Finset.filter_subset _ _) half _ baseSize positive
          (large p.1 hi p.2 hd) (small p.1 hi p.2 hd) j
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast incidence j) (by positivity)
  have hPairs := L.crossPairs_budget_le old early cap K R nonneg ratio half exterior j
  change _ + (∑ i ∈ tests, ∑ d ∈ bands i, L.bucketCharge old early cap (L.scoreBucket old early (coefficient i) d)
        (count i d) j) ≤ _
  rw [hSum]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add]
  calc
    _ ≤ 16*(K:ℝ)*(R:ℝ) + (M:ℝ)*(4*(1/2:ℝ)^baseSize) := by
      apply add_le_add _ hScores
      simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hPairs
    _ ≤ (1/4:ℝ) := numeric
    _ = ((1/4:ℚ):ℝ) := by norm_num

end
end WeakTotalColoring.NarrowCells.Layout
