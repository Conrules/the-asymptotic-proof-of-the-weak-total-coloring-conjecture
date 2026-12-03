import WeakTotalColoringMathlib.UnconditionedDyadic

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped BigOperators
open DyadicLayers

theorem splitThreshold_le (m : ℕ) (s : ℝ) (lower : (2 : ℝ) ^ m ≤ s) (upper : s < (2 : ℝ) ^ (m+1))
    (large : 400 ≤ s) :
    unconditionedThreshold 10000 (100 / s) ≤ 1000000 * ((m : ℝ) + 1) * Real.sqrt (((2 : ℝ) ^ m)⁻¹) := by
  let beta := (100 : ℝ) / s
  let k := bandIndex beta
  let invSize := ((2 : ℝ) ^ m)⁻¹
  let H := (200 : ℝ) * ((k : ℝ) + 1) + 1 + 5 * 10000 * beta
  have hS : 0 < s := by linarith only [large]
  have hBeta : 0 < beta := by dsimp [beta]; positivity
  have hBetaSmall : beta ≤ 1 / 4 := (div_le_iff₀ hS).mpr (by linarith only [large])
  have hK : k ≤ m := by
    have h₁ := bandIndex_upper hBeta (hBetaSmall.trans (by norm_num))
    have h₂ : (100 : ℝ) / s ≤ 1 / (2 : ℝ) ^ k := by
      simpa only [one_div, dyadic_eq_inv_pow] using h₁
    have hProd := (div_le_div_iff₀ hS (pow_pos (show 0 < (2 : ℝ) by norm_num) k)).mp h₂
    have hPow : (2 : ℝ) ^ k ≤ s := by
      have hPos : 0 ≤ (2 : ℝ) ^ k := by positivity
      rw [one_mul] at hProd
      exact (le_mul_of_one_le_left hPos (by norm_num)).trans hProd
    by_contra h
    have hToo := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (by omega : m + 1 ≤ k)
    exact (not_lt_of_ge (hToo.trans hPow)) upper
  have hInv : 0 ≤ invSize := by dsimp [invSize]; positivity
  have hBetaLe : beta ≤ 100 * invSize := by
    change (100 : ℝ) / s ≤ 100 * ((2 : ℝ) ^ m)⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) lower
  have hKR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hK
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hHUpper : H ≤ 100000 * ((m : ℝ) + 1) ^ 2 := by
    dsimp only [H]
    nlinarith only [hBetaSmall,hKR,hm,sq_nonneg (m : ℝ)]
  have hH : 0 ≤ H := by unfold H; positivity
  let root := 500000 * ((m : ℝ) + 1) * Real.sqrt invSize
  have hRoot : 0 ≤ root := by unfold root; positivity
  have hRadicand : 10000 * beta * H ≤ root ^ 2 := by
    calc
      _ ≤ (10000 * (100 * invSize)) * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBetaLe (by norm_num)) hH
      _ ≤ (10000 * (100 * invSize)) * (100000 * ((m : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hHUpper (by positivity)
      _ ≤ (500000 * ((m : ℝ) + 1)) ^ 2 * invSize := by
        have hNonneg := mul_nonneg (sq_nonneg ((m : ℝ)+1)) hInv
        linarith only [hNonneg]
      _ = _ := by
        have h := mul_pow (500000 * ((m : ℝ) + 1)) (Real.sqrt invSize) 2
        rw [Real.sq_sqrt hInv] at h
        exact h.symm
  change 2 * Real.sqrt (10000 * beta * H) ≤ _
  calc
    _ ≤ 2 * Real.sqrt (root ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRadicand) (by norm_num)
    _ = _ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hRoot]; unfold root; ring

def decay (j : ℕ) : ℝ := ((2 : ℝ) ^ 80)⁻¹ * ((3 : ℝ) / 4) ^ j

theorem decay_nonneg (j : ℕ) : 0 ≤ decay j := by unfold decay; positivity

theorem sqrt_inverse_dyadic_le (j : ℕ) : Real.sqrt (((2 : ℝ) ^ (160+j))⁻¹) ≤ decay j := by
  have hPow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    (show (2 : ℝ)⁻¹ ≤ ((3 : ℝ) / 4) ^ 2 by norm_num) j
  have hs : ((2 : ℝ) ^ (160+j))⁻¹ ≤ decay j ^ 2 := by
    calc
      _ = (((2 : ℝ) ^ 80)⁻¹) ^ 2 * ((2 : ℝ)⁻¹) ^ j := by
        have hx : (2 : ℝ) ^ (160+j) = ((2 : ℝ) ^ 80) ^ 2 * (2 : ℝ) ^ j := by
          rw [← pow_mul, ← pow_add]
        rw [hx]
        field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
        rw [← mul_pow]
        norm_num
      _ ≤ (((2 : ℝ) ^ 80)⁻¹) ^ 2 * (((3 : ℝ) / 4) ^ 2) ^ j :=
        mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
      _ = _ := by
        unfold decay
        rw [mul_pow, ← pow_mul, Nat.mul_comm 2 j, pow_mul]
  exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (decay_nonneg j)])

def splitDepthBudget (j : ℕ) : ℝ := 100000000 * ((j : ℝ) + 166) ^ 2 * decay j

theorem splitDepthBudget_nonneg (j : ℕ) : 0 ≤ splitDepthBudget j := by
  unfold splitDepthBudget
  exact mul_nonneg (by positivity) (decay_nonneg j)

/-- The error budget for a whole depth, allowing the covariance drift in
each round and the small deterministic inflation at the start. -/
theorem splitDepth_error_le (j : ℕ) (s : ℝ) (lower : (2 : ℝ) ^ (160+j) ≤ s)
    (upper : s < (2 : ℝ) ^ (161+j)) :
    ((j : ℝ) + 164) * (unconditionedThreshold 10000 (100/s) + 8/s) +
      40 / Real.sqrt s ≤ splitDepthBudget j := by
  have large : (400 : ℝ) ≤ s := (show (400 : ℝ) ≤ (2 : ℝ) ^ (160+j) by
    exact (by norm_num : (400 : ℝ) ≤ (2 : ℝ) ^ 160).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))).trans lower
  have sPos : 0 < s := by linarith only [large]
  have hRoot := sqrt_inverse_dyadic_le j
  have hE := splitThreshold_le (160+j) s lower
    (by simpa only [show 160+j+1 = 161+j by omega] using upper) large
  have hE' : unconditionedThreshold 10000 (100/s) ≤ 1000000 * ((j : ℝ) + 161) * decay j := by
    refine hE.trans ?_
    push_cast
    rw [show (160 : ℝ) + (j : ℝ) + 1 = (j : ℝ) + 161 by ring]
    exact mul_le_mul_of_nonneg_left hRoot (by positivity)
  have hSqrt : 1 / Real.sqrt s ≤ decay j := by
    have hInv : s⁻¹ ≤ ((2 : ℝ) ^ (160+j))⁻¹ := inv_le_inv₀ sPos (by positivity) |>.mpr lower
    rw [one_div, ← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt hInv).trans hRoot
  have hInv : 1 / s ≤ decay j := by
    have hOne : 1 ≤ Real.sqrt s := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ s by linarith only [large])
    have hBound : Real.sqrt s ≤ s := by
      have hu := mul_le_mul_of_nonneg_right hOne (Real.sqrt_nonneg s)
      rw [one_mul, ← pow_two, Real.sq_sqrt sPos.le] at hu
      exact hu
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 sPos) hBound).trans hSqrt
  have h8 : 8 / s ≤ 8 * decay j := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hInv (show 0 ≤ (8 : ℝ) by norm_num)
  have h40 : 40 / Real.sqrt s ≤ 40 * decay j := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ (40 : ℝ) by norm_num)
  have hu := mul_le_mul_of_nonneg_left (add_le_add hE' h8) (show 0 ≤ (j : ℝ)+164 by positivity)
  have hd := decay_nonneg j
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  unfold splitDepthBudget
  nlinarith only [hu,h40,hd,mul_nonneg hd hj,mul_nonneg hd (sq_nonneg (j : ℝ))]

private def depthTail (j : ℕ) : ℝ := 32 * ((j : ℝ) + 166) ^ 2 * decay j

private theorem budget_telescopes (j : ℕ) : splitDepthBudget j ≤ 100000000 * (depthTail j - depthTail (j+1)) := by
  unfold splitDepthBudget depthTail
  have hDecay : decay (j+1) = (3/4 : ℝ) * decay j := by
    unfold decay
    rw [pow_succ]
    ring
  rw [hDecay]
  push_cast
  have hD := decay_nonneg j
  have hJ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  nlinarith only [hD, mul_nonneg hD hJ, mul_nonneg hD (sq_nonneg (j : ℝ))]

theorem sum_splitDepthBudget_le (n : ℕ) :
    (∑ j ∈ Finset.range n, splitDepthBudget j) ≤ (1 : ℝ) / 1000000000 := by
  have h : (∑ j ∈ Finset.range n, splitDepthBudget j) ≤
      100000000 * (depthTail 0 - depthTail n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,budget_telescopes n]
  have hTail : 0 ≤ depthTail n := by unfold depthTail; exact mul_nonneg (by positivity) (decay_nonneg n)
  calc
    _ ≤ 100000000 * depthTail 0 := by linarith only [h,hTail]
    _ ≤ _ := by norm_num [depthTail,decay]

end
end WeakTotalColoring.PaletteAveraging
