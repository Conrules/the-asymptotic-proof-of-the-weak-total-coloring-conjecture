import Mathlib.Analysis.Complex.Exponential

namespace WeakTotalColoring

/-- An explicit inverse-power bound from one nonnegative term of the exponential series. -/
theorem two_exp_neg_le_inverse_power {rate D : ℝ} (hRate : 0 < rate) (hD : 0 < D) (k r : ℕ)
    (hGrowth : 2 * (r.factorial : ℝ) * D ^ k ≤ rate ^ r) :
    2 * Real.exp (-rate) ≤ 1 / D ^ k := by
  have hApprox := Real.pow_div_factorial_le_exp rate hRate.le r
  have hPos : 0 < rate ^ r / (r.factorial : ℝ) :=
    div_pos (pow_pos hRate _) (by exact_mod_cast Nat.factorial_pos r)
  have hInverse := (inv_le_inv₀ (Real.exp_pos rate) hPos).mpr hApprox
  rw [← Real.exp_neg, inv_div] at hInverse
  have hTail : 2 * Real.exp (-rate) ≤ 2 * (r.factorial : ℝ) / rate ^ r := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hInverse (by norm_num : (0 : ℝ) ≤ 2)
  refine hTail.trans ((div_le_div_iff₀ (pow_pos hRate _) (pow_pos hD _)).mpr ?_)
  simpa only [one_mul] using hGrowth

/-- If `D ≤ u^ell` and the exponential rate grows at least linearly with the scale `u`, then an
explicit threshold on `u` gives the inverse `k`-th power of `D`. -/
theorem two_exp_neg_le_inverse_power_of_scale {rate D u alpha : ℝ}
    (hD : 0 < D) (hu : 0 < u) (hAlpha : 0 < alpha) (ell k : ℕ)
    (hSize : D ≤ u ^ ell) (hRate : alpha * u ≤ rate)
    (hThreshold : 2 * (((ell * k + 1).factorial : ℕ) : ℝ) / alpha ^ (ell * k + 1) ≤ u) :
    2 * Real.exp (-rate) ≤ 1 / D ^ k := by
  let r := ell * k + 1
  have hr : 0 < rate := (mul_pos hAlpha hu).trans_le hRate
  apply two_exp_neg_le_inverse_power hr hD k r
  have hscale : 2 * (r.factorial : ℝ) ≤ alpha ^ r * u := by
    have h := (div_le_iff₀ (pow_pos hAlpha r)).mp hThreshold
    simpa only [mul_comm] using h
  have hNatPower : D ^ k ≤ (u ^ ell) ^ k := pow_le_pow_left₀ hD.le hSize k
  calc
    2 * (r.factorial : ℝ) * D ^ k ≤ 2 * (r.factorial : ℝ) * (u ^ ell) ^ k :=
      mul_le_mul_of_nonneg_left hNatPower (by positivity)
    _ ≤ (alpha ^ r * u) * (u ^ ell) ^ k := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = (alpha * u) ^ r := by
      rw [mul_pow, ← pow_mul]
      change (alpha ^ r * u) * u ^ (ell * k) = alpha ^ r * u ^ (ell * k + 1)
      rw [pow_succ u (ell * k)]
      ring
    _ ≤ rate ^ r := pow_le_pow_left₀ (by positivity) hRate r

end WeakTotalColoring
