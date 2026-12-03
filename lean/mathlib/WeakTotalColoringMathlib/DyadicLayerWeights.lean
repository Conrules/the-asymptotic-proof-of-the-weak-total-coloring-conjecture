import WeakTotalColoringMathlib.DyadicLayerBounds
import WeakTotalColoringMathlib.WeightedLocalAvoidance

namespace WeakTotalColoring
namespace DyadicLayers

universe v

noncomputable section
open scoped Classical BigOperators

private theorem exp_four_ge : (16 : ℝ) ≤ Real.exp 4 := by
  have hOne : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc
    (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hOne _

private theorem dyadic_weight_geometric (k N : ℕ) (S B beta : ℝ)
    (hk : 1 ≤ k) (hS : 0 ≤ S) (hB : 4 ≤ B) (hBeta : dyadic (k + 1) < beta)
    (hNormalize : 16 * S ≤ Real.exp ((k : ℝ) * (B - 4))) :
    S * (∑ j ∈ Finset.range N, (2 * Real.exp (-B)) ^ (k + j)) < beta ^ 2 / 4 := by
  let q := 2 * Real.exp (-B)
  let base := 2 * Real.exp (-(4 : ℝ))
  have hQ : 0 ≤ q := by dsimp only [q]; positivity
  have hBase : 0 ≤ base := by dsimp only [base]; positivity
  have hBaseUpper : base ≤ 1 / 8 := by
    dsimp only [base]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [exp_four_ge]
  have hQUpper : q ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hB)) (show (0 : ℝ) ≤ 2 by norm_num)
    change q ≤ base at h
    linarith only [h, hBaseUpper]
  have hGeometric : (∑ j ∈ Finset.range N, q ^ (k + j)) ≤ 2 * q ^ k := by
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    have h := (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) =>
      (pow_le_pow_left₀ hQ hQUpper j : q ^ j ≤ dyadic j))).trans
      (show (∑ j ∈ Finset.range N, dyadic j) ≤ 2 by simpa [dyadic] using sum_dyadic_le 0 N)
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hQ k)
    linarith only [h']
  have hSplit : q = base * Real.exp (-(B - 4)) := by
    dsimp only [q, base]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hNormalization : S / Real.exp ((k : ℝ) * (B - 4)) ≤ 1 / 16 := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hNormalize]
  have hStart : S * q ^ k ≤ base ^ k / 16 := by
    rw [hSplit, mul_pow, ← Real.exp_nat_mul, show (k : ℝ) * -(B - 4) = -((k : ℝ) * (B - 4)) by ring,
      Real.exp_neg]
    calc
      _ = base ^ k * (S / Real.exp ((k : ℝ) * (B - 4))) := by rw [div_eq_mul_inv]; ring
      _ ≤ base ^ k * (1 / 16) := mul_le_mul_of_nonneg_left hNormalization (pow_nonneg hBase k)
      _ = _ := by ring
  have hDyadic : dyadic k ≤ 1 / 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [show j.succ = j + 1 from rfl, dyadic_succ]
    have h : dyadic j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hBaseSq : base ^ k ≤ 2 * (dyadic (k + 1)) ^ 2 := by
    calc
      _ ≤ (1 / 8 : ℝ) ^ k := pow_le_pow_left₀ hBase hBaseUpper _
      _ = dyadic k * (dyadic k) ^ 2 := by
        rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 by norm_num,
          mul_pow]
        simp only [dyadic, ← pow_mul, Nat.mul_comm 2 k]
      _ ≤ (1 / 2 : ℝ) * (dyadic k) ^ 2 := mul_le_mul_of_nonneg_right hDyadic (sq_nonneg _)
      _ = _ := by rw [dyadic_succ]; ring
  have hBetaSq : (dyadic (k + 1)) ^ 2 < beta ^ 2 :=
    pow_lt_pow_left₀ hBeta (dyadic_pos _).le (by decide)
  have hBound := mul_le_mul_of_nonneg_left hGeometric hS
  change S * (∑ j ∈ Finset.range N, q ^ (k + j)) < _
  linarith only [hBound, hStart, hBaseSq, hBetaSq]

/-- The strict per-coordinate layer weight budget. The rate parameter is certified
by exponential normalization, which holds for the logarithmic value in Lemma 3.8. -/
theorem sum_layer_weights_lt {I : Type v} (events : Finset I) (level : I → ℕ)
    (weight : I → ℝ) (k N : ℕ) (S B beta : ℝ)
    (hk : 1 ≤ k) (hS : 0 ≤ S) (hB : 4 ≤ B) (hBeta : dyadic (k + 1) < beta)
    (hNormalize : 16 * S ≤ Real.exp ((k : ℝ) * (B - 4)))
    (hLevels : ∀ i ∈ events, k ≤ level i ∧ level i < k + N)
    (hWeight : ∀ i ∈ events, weight i ≤ Real.exp (-(B * (level i : ℝ))))
    (hCount : ∀ j ∈ Finset.range N,
      ((events.filter (fun i => level i = k + j)).card : ℝ) ≤ S * (2 : ℝ) ^ (k + j)) :
    (∑ i ∈ events, weight i) < beta ^ 2 / 4 := by
  have hGroup : (∑ i ∈ events, weight i) =
      ∑ j ∈ Finset.range N, ∑ i ∈ events.filter (fun i => level i = k + j), weight i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨lo, top⟩ := hLevels i hi
    let t := level i - k
    have hMem : t ∈ Finset.range N := Finset.mem_range.mpr (by dsimp only [t]; omega)
    have hEq (j : ℕ) : (level i = k + j) ↔ j = t := by dsimp only [t]; omega
    simp [hEq, hMem]
  have hPart (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ i ∈ events.filter (fun i => level i = k + j), weight i) ≤
        S * (2 * Real.exp (-B)) ^ (k + j) := by
    let group := events.filter (fun i => level i = k + j)
    let ε := Real.exp (-(B * ((k + j : ℕ) : ℝ)))
    calc
      _ ≤ ∑ _ ∈ group, ε := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨listed, lev⟩ := Finset.mem_filter.mp hi
        simpa only [lev, ε] using hWeight i listed
      _ = (group.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S * (2 : ℝ) ^ (k + j)) * ε := mul_le_mul_of_nonneg_right (hCount j hj) (Real.exp_pos _).le
      _ = _ := by
        dsimp only [ε]
        rw [show -(B * ((k + j : ℕ) : ℝ)) = ((k + j : ℕ) : ℝ) * -B by ring, Real.exp_nat_mul, mul_pow]
        ring
  rw [hGroup]
  have hBefore := Finset.sum_le_sum hPart
  rw [← Finset.mul_sum] at hBefore
  exact hBefore.trans_lt (dyadic_weight_geometric k N S B beta hk hS hB hBeta hNormalize)

end
end DyadicLayers
end WeakTotalColoring
