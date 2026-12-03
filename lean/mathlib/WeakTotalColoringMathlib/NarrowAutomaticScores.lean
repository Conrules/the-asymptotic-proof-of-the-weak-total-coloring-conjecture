import WeakTotalColoringMathlib.NarrowScoreIncidence
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices AtomicWitnessBudget

universe u v w t
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

def topScore (coefficient : L.SlotCell → ℕ) : ℕ :=
  (L.eligibleChoices old early).sup coefficient

def scoreMeanBound (cap : L.Capacity old early) (coefficient : L.SlotCell → ℕ) : ℚ :=
  ∑ e ∈ L.eligibleChoices old early, L.slotCellWeight old early cap e * (coefficient e : ℚ)

def testingBands (coefficient : L.SlotCell → ℕ) : Finset ℕ :=
  let top := L.topScore old early coefficient
  Finset.range (if top = 0 then 0 else top.log2+1)

def scoreWitnessSize (M : ℕ) : ℕ := (32*(M+1)).log2+1

theorem scoreWitnessSize_pos (M : ℕ) : 0 < scoreWitnessSize M := Nat.zero_lt_succ _

theorem scoreWitnessSize_good (M : ℕ) :
    (M:ℝ)*(4*(1/2:ℝ)^scoreWitnessSize M) ≤ 1/8 := by
  have hl : 32*M ≤ 2^scoreWitnessSize M := by
    exact (show 32*M ≤ 32*(M+1) by omega).trans (Nat.le_of_lt Nat.lt_log2_self)
  have h2 : (32:ℝ)*M ≤ (2:ℝ)^scoreWitnessSize M := by exact_mod_cast hl
  have hPow : 0 < (2:ℝ)^scoreWitnessSize M := by positivity
  rw [div_pow,one_pow]
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc]
  apply (div_le_iff₀ hPow).mpr
  linarith only [h2]

def autoAtomCount (cap : L.Capacity old early) (baseSize : ℕ) (coefficient : L.SlotCell → ℕ) (d : ℕ) : ℕ :=
  baseSize + ⌈4 * Real.exp 1 * (bucketMass (L.slotCellWeight old early cap)
    (L.scoreBucket old early coefficient d) : ℝ)⌉₊ + 1

omit [DecidableEq B] [Fintype V] [Fintype C] in
private theorem autoAtomCount_mass_ratio (cap : L.Capacity old early) (baseSize : ℕ) (positive : 0 < baseSize)
    (coefficient : L.SlotCell → ℕ) (d : ℕ) :
    (2 * Real.exp 1 * (bucketMass (L.slotCellWeight old early cap)
      (L.scoreBucket old early coefficient d) : ℝ))/(L.autoAtomCount old early cap baseSize coefficient d-1:ℕ) ≤ 1/2 := by
  let bucket := L.scoreBucket old early coefficient d
  let mass : ℝ := bucketMass (L.slotCellWeight old early cap) bucket
  let lower := 4*Real.exp 1*mass
  have hEq : L.autoAtomCount old early cap baseSize coefficient d - 1 = baseSize + ⌈lower⌉₊ := by
    simp [autoAtomCount,lower,mass,bucket]
  rw [hEq]
  have hPos : (0:ℝ) < (baseSize + ⌈lower⌉₊ : ℕ) := by exact_mod_cast (show 0 < baseSize+⌈lower⌉₊ by omega)
  have hCap := (Nat.le_ceil lower).trans (show (⌈lower⌉₊:ℝ) ≤ ((baseSize+⌈lower⌉₊ : ℕ):ℝ) by
    exact_mod_cast Nat.le_add_left _ _)
  apply (div_le_iff₀ hPos).mpr
  change 2 * Real.exp 1 * mass ≤ _
  change 4 * Real.exp 1 * mass ≤ _ at hCap
  linarith only [hCap]

omit [DecidableEq B] [Fintype V] [Fintype C] in
private theorem weighted_bucket_factor_le (cap : L.Capacity old early)
    (coefficient : L.SlotCell → ℕ) (d : ℕ) :
    (2:ℝ)^d * (bucketMass (L.slotCellWeight old early cap)
      (L.scoreBucket old early coefficient d) : ℝ) ≤
      ∑ e ∈ L.scoreBucket old early coefficient d,
        (L.slotCellWeight old early cap e:ℝ)*(coefficient e:ℝ) := by
  unfold bucketMass
  rw [Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have hValue : (2:ℝ)^d ≤ coefficient e := by exact_mod_cast (Finset.mem_filter.mp he).2.1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hValue
    (by exact_mod_cast L.slotCellWeight_nonneg old early cap e)

omit [Fintype V] [Fintype C] in
private theorem sum_weighted_buckets_le (cap : L.Capacity old early)
    (coefficient : L.SlotCell → ℕ) (bands : Finset ℕ) :
    (∑ d ∈ bands, ∑ e ∈ L.scoreBucket old early coefficient d,
      (L.slotCellWeight old early cap e:ℝ)*(coefficient e:ℝ)) ≤ (L.scoreMeanBound old early cap coefficient : ℝ) := by
  have disjoint : (bands : Set ℕ).PairwiseDisjoint (L.scoreBucket old early coefficient) := by
    intro a _ b _ different
    apply Finset.disjoint_left.mpr
    intro e ha hb
    exact different ((L.score_positive_and_log2_eq_of_mem_bucket old early coefficient a ha).2.trans
      (L.score_positive_and_log2_eq_of_mem_bucket old early coefficient b hb).2.symm)
  have hSubset : bands.biUnion (L.scoreBucket old early coefficient) ⊆ L.eligibleChoices old early := by
    intro e he
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hd).1
  rw [← Finset.sum_biUnion disjoint,scoreMeanBound,Rat.cast_sum]
  simp only [Rat.cast_mul,Rat.cast_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun e _ _ =>
    mul_nonneg (by exact_mod_cast L.slotCellWeight_nonneg old early cap e) (Nat.cast_nonneg _))

private theorem sum_shifted_pow_two (m : ℕ) :
    (∑ d ∈ Finset.range m, (2:ℝ)^(d+1)) = 2*((2:ℝ)^m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

omit [DecidableEq C] [DecidableEq B] [Fintype V] [Fintype C] in
private theorem testingBands_pow_le (coefficient : L.SlotCell → ℕ) :
    (∑ d ∈ L.testingBands old early coefficient, (2:ℝ)^(d+1)) ≤ 4*(L.topScore old early coefficient:ℝ) := by
  let top := L.topScore old early coefficient
  by_cases empty : top = 0
  · simp [testingBands,top,empty]
  · change (∑ d ∈ Finset.range (if top = 0 then 0 else top.log2+1), (2:ℝ)^(d+1)) ≤ 4*(top:ℝ)
    rw [if_neg empty,sum_shifted_pow_two,pow_succ]
    have lower : (2:ℝ)^top.log2 ≤ top := by exact_mod_cast (Nat.log2_self_le empty)
    linarith only [lower]

omit [Fintype V] [Fintype C] in
/-- The selected-score cost of the automatic band limits is linear in
the total weighted coefficient mass and in the largest coefficient. -/
theorem autoLimits_le (cap : L.Capacity old early) (baseSize : ℕ) (coefficient : L.SlotCell → ℕ) :
    ((∑ d ∈ L.testingBands old early coefficient,
        (L.autoAtomCount old early cap baseSize coefficient d-1)*(2^(d+1)-1) : ℕ) : ℝ) ≤
      8*Real.exp 1*(L.scoreMeanBound old early cap coefficient:ℝ) +
        4*((baseSize:ℝ)+1)*(L.topScore old early coefficient:ℝ) := by
  let bands := L.testingBands old early coefficient
  let W (d : ℕ) := ∑ e ∈ L.scoreBucket old early coefficient d,
    (L.slotCellWeight old early cap e:ℝ)*(coefficient e:ℝ)
  push_cast
  calc
    _ ≤ ∑ d ∈ bands, (8*Real.exp 1*W d + ((baseSize:ℝ)+1)*(2:ℝ)^(d+1)) := by
      apply Finset.sum_le_sum
      intro d _
      let c := L.autoAtomCount old early cap baseSize coefficient d
      let mass : ℝ := bucketMass (L.slotCellWeight old early cap) (L.scoreBucket old early coefficient d)
      have mass0 : 0 ≤ mass := by
        have hQ : (0:ℚ) ≤ bucketMass (L.slotCellWeight old early cap)
            (L.scoreBucket old early coefficient d) :=
          Finset.sum_nonneg (fun e _ => L.slotCellWeight_nonneg old early cap e)
        dsimp only [mass]
        exact_mod_cast hQ
      have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ 4*Real.exp 1*mass by positivity)).le
      have hK : ((c-1:ℕ):ℝ) ≤ 4*Real.exp 1*mass + (baseSize:ℝ)+1 := by
        rw [show c-1 = baseSize+⌈4*Real.exp 1*mass⌉₊ by simp [c,mass,autoAtomCount]]
        push_cast
        linarith only [hCeil]
      have hPow : (((2:ℕ)^(d+1)-1:ℕ):ℝ) ≤ (2:ℝ)^(d+1) := by
        exact_mod_cast (Nat.sub_le ((2:ℕ)^(d+1)) 1)
      have hBound := mul_le_mul hK hPow (Nat.cast_nonneg _) (by positivity)
      have hMean : 8*Real.exp 1*((2:ℝ)^d*mass) ≤ 8*Real.exp 1*W d :=
        mul_le_mul_of_nonneg_left (L.weighted_bucket_factor_le old early cap coefficient d)
          (show 0 ≤ 8*Real.exp 1 by positivity)
      change ((c-1:ℕ):ℝ)*(((2:ℕ)^(d+1)-1:ℕ):ℝ) ≤ _
      rw [pow_succ (2:ℝ) d] at hBound ⊢
      nlinarith only [hBound,hMean]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have w := mul_le_mul_of_nonneg_left (L.sum_weighted_buckets_le old early cap coefficient bands)
        (show 0 ≤ 8*Real.exp 1 by positivity)
      have h := mul_le_mul_of_nonneg_left (L.testingBands_pow_le old early coefficient)
        (show 0 ≤ (baseSize:ℝ)+1 by positivity)
      nlinarith only [w,h]

/-- Set all score thresholds from the actual weighted coefficients and
the number of tests at a slot. The resulting loss and footprint bounds
apply simultaneously with cross-block properness. -/
theorem exists_result_with_mean_bounds (cap : L.Capacity old early)
    (early_outside : ∀ x, early.Domain x → ∀ b, x ∉ L.block b)
    (K : ℕ) (R : ℚ) (nonneg : 0 ≤ R)
    (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b)
    (exterior : ∀ b x, x ∈ L.goodRows b → (L.exteriorNeighbors (G := G) b x).card ≤ K)
    (pair_cap : 16*(K:ℝ)*(R:ℝ) ≤ 1/8)
    {I : Type t} (tests : Finset I) (coefficient : I → L.SlotCell → ℕ) (M : ℕ)
    (incidence : ∀ j, (L.relevantScoreBands old early tests
      (fun i => L.testingBands old early (coefficient i)) coefficient j).card ≤ M) :
    ∃ result : L.Result old early, ∀ i ∈ tests,
      ((∑ j : L.Slot, coefficient i ⟨j,result.choice j⟩ : ℕ) : ℝ) ≤
        8*Real.exp 1*(L.scoreMeanBound old early cap (coefficient i):ℝ) +
          4*((scoreWitnessSize M : ℝ)+1)*(L.topScore old early (coefficient i):ℝ) := by
  let baseSize := scoreWitnessSize M
  let bands (i : I) := L.testingBands old early (coefficient i)
  let count (i : I) := L.autoAtomCount old early cap baseSize (coefficient i)
  have hCover (i : I) (_ : i ∈ tests) (e : L.SlotCell) (listed : e ∈ L.eligibleChoices old early)
      (positive : 0 < coefficient i e) : (coefficient i e).log2 ∈ bands i := by
    let top := L.topScore old early (coefficient i)
    have upper : coefficient i e ≤ top := Finset.le_sup listed
    have nZero : top ≠ 0 := Nat.ne_of_gt (positive.trans_le upper)
    have h := (Nat.le_log2 nZero).mpr ((Nat.log2_self_le (Nat.ne_of_gt positive)).trans upper)
    change (coefficient i e).log2 ∈ Finset.range (if top=0 then 0 else top.log2+1)
    rw [if_neg nZero]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have numeric : 16*(K:ℝ)*(R:ℝ) + (M:ℝ)*(4*(1/2:ℝ)^baseSize) ≤ 1/4 := by
    linarith only [pair_cap,scoreWitnessSize_good M]
  obtain ⟨result,bound⟩ := L.exists_result_with_numeric_scores old early cap early_outside K R nonneg
    ratio half exterior tests coefficient bands count baseSize M (scoreWitnessSize_pos M)
    (fun _ _ _ _ => by unfold count autoAtomCount; omega) hCover
    (fun i _ d _ => L.autoAtomCount_mass_ratio old early cap baseSize (scoreWitnessSize_pos M) (coefficient i) d)
    incidence numeric
  refine ⟨result,fun i hi => ?_⟩
  have original := (L.autoLimits_le old early cap baseSize (coefficient i))
  have casted :
      ((∑ j : L.Slot, coefficient i ⟨j,result.choice j⟩ : ℕ) : ℝ) ≤
        ((∑ d ∈ bands i, (count i d-1)*(2^(d+1)-1) : ℕ) : ℝ) := by
    exact_mod_cast bound i hi
  exact casted.trans original

end
end WeakTotalColoring.NarrowCells.Layout
