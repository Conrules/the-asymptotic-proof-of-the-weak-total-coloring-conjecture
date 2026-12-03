import WeakTotalColoringMathlib.CleanupRuleTails
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.CleanupSampling

noncomputable section

/-- For a fixed row, a logarithmic cutoff absorbs any prescribed power
of the degree in the local exceptional probability. -/
theorem markingExceptionBound_le_inverse_power {D count cap hostCap : Nat}
    (Dpos : 0 < D) {F C U p : ℝ} (C0 : 0 ≤ C) (p0 : 0 ≤ p)
    (rows : (count : ℝ) ≤ F * (D : ℝ) ^ 2)
    (degree : (hostCap : ℝ) ≤ C * (D : ℝ)) (sample : p ≤ U / (D : ℝ))
    (k : Nat) (large : C * U * (Real.exp 1 - 1) +
      ((k + 5 : Nat) : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ (cap : ℝ)) :
    markingExceptionBound count cap hostCap p 1 ≤ F * C ^ 3 / (D : ℝ) ^ k := by
  have dPos : 0 < (D : ℝ) := by exact_mod_cast Dpos
  have prefactor : ((count * hostCap ^ 3 : Nat) : ℝ) ≤ (F * C ^ 3) * (D : ℝ) ^ 5 := by
    push_cast
    calc
      _ ≤ (F * (D : ℝ) ^ 2) * (C * (D : ℝ)) ^ 3 :=
        mul_le_mul rows (pow_le_pow_left₀ (Nat.cast_nonneg _) degree _) (by positivity)
          ((Nat.cast_nonneg count).trans rows)
      _ = _ := by rw [mul_pow]; ring
  have productive : (hostCap : ℝ) * p ≤ C * U := by
    have h := (mul_le_mul_of_nonneg_right degree p0).trans
      (mul_le_mul_of_nonneg_left sample (mul_nonneg C0 dPos.le))
    have eq : (C * (D : ℝ)) * (U / (D : ℝ)) = C * U := by field_simp
    rwa [eq] at h
  have e0 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have scale : ((k + 5 : Nat) : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤
      (cap : ℝ) - (hostCap : ℝ) * p * (Real.exp 1 - 1) := by
    linarith [mul_le_mul_of_nonneg_right productive e0]
  have small := exp_neg_le_inverse_power_of_degree Dpos (k + 5) scale
  have exponent : (hostCap : ℝ) * p * (Real.exp 1 - 1) - 1 * (cap : ℝ) =
      -((cap : ℝ) - (hostCap : ℝ) * p * (Real.exp 1 - 1)) := by ring
  unfold markingExceptionBound
  rw [exponent]
  calc
    _ ≤ ((F * C ^ 3) * (D : ℝ) ^ 5) * (1 / (D : ℝ) ^ (k + 5)) :=
      mul_le_mul prefactor small (Real.exp_pos _).le ((Nat.cast_nonneg _).trans prefactor)
    _ = _ := by rw [pow_add]; field_simp

/-- Explicit sufficient margins for the finite linear Talagrand cutoff. -/
theorem linear_talagrand_cutoff_of_scales {b M θ U t : ℝ} (tpos : 0 < t)
    (variance : (384 : ℝ) ^ 2 * (b * M) ≤ t ^ 2)
    (certificate : 512 * b ≤ t) (exception : 32 * θ * U ≤ t) :
    96 * Real.sqrt (b * M) + 128 * b + 8 * θ * U < t := by
  have sqrtBound : 384 * Real.sqrt (b * M) ≤ t := by
    by_cases sign : 0 ≤ b * M
    · have hs := Real.sq_sqrt sign
      have nn := Real.sqrt_nonneg (b * M)
      nlinarith [sq_nonneg (384 * Real.sqrt (b * M) - t)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge sign), mul_zero]
      exact tpos.le
  linarith

/-- A rate comparison at upper threshold 2δD when the mean is at most δD. -/
theorem marked_rate_ge_log2 {D : Nat} (Dpos : 0 < D) {b δ : ℝ}
    (bpos : 0 < b) (δpos : 0 < δ) (k : Nat)
    (rate : 40 * b * (k : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ δ * (D : ℝ)) :
    (k : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤
      (δ * (D : ℝ)) ^ 2 / (8 * b * (4 * (δ * (D : ℝ)) + δ * (D : ℝ))) := by
  have DposR : 0 < (D : ℝ) := by exact_mod_cast Dpos
  have h : 0 < δ * (D : ℝ) := mul_pos δpos DposR
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (40 * b * (k : ℝ) * ((Nat.log2 D : ℝ) + 1)) * (δ * (D : ℝ)) := by ring
    _ ≤ (δ * (D : ℝ)) * (δ * (D : ℝ)) := mul_le_mul_of_nonneg_right rate h.le
    _ = _ := by ring

end
end WeakTotalColoring.CleanupSampling
