import Mathlib.Analysis.Complex.Exponential

namespace WeakTotalColoring

noncomputable section

/-- Bounds on the exponential of the integer binary logarithm. -/
theorem degree_le_exp_log2_succ {D : Nat} (positive : 0 < D) :
    (D : ℝ) ≤ Real.exp ((Nat.log2 D : ℝ) + 1) := by
  have upper : D < 2 ^ (Nat.log2 D + 1) :=
    (Nat.log2_lt (Nat.ne_of_gt positive)).mp (Nat.lt_succ_self _)
  have exp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have asPower : (Real.exp 1) ^ (Nat.log2 D + 1) = Real.exp ((Nat.log2 D : ℝ) + 1) := by
    rw [← Real.exp_nat_mul]
    simp
  calc
    (D : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 D + 1) := by exact_mod_cast upper.le
    _ ≤ (Real.exp 1) ^ (Nat.log2 D + 1) := pow_le_pow_left₀ (by norm_num) exp_ge_two _
    _ = _ := asPower

theorem exp_neg_le_inverse_power_of_degree {D : Nat} (positive : 0 < D)
    (exponent : Nat) {rate : ℝ} (large : (exponent : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ rate) :
    Real.exp (-rate) ≤ 1 / (D : ℝ) ^ exponent := by
  have nonneg : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ Real.exp (-((exponent : ℝ) * ((Nat.log2 D : ℝ) + 1))) :=
      Real.exp_le_exp.mpr (neg_le_neg large)
    _ = 1 / Real.exp ((Nat.log2 D : ℝ) + 1) ^ exponent := by
      rw [Real.exp_neg, Real.exp_nat_mul, one_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact pow_le_pow_left₀ nonneg (degree_le_exp_log2_succ positive) _

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h
  have scaled := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 2 : ℝ)).le
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at scaled
  linarith

private theorem multiple_pow_le_two_pow (C : ℝ) (r x : Nat)
    (large : (2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) * C ≤ (x : ℝ)) :
    C * (x : ℝ) ^ r ≤ (2 : ℝ) ^ x := by
  have denPos : 0 < (2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) := by positivity
  have bound : C * (x : ℝ) ^ r ≤ (x : ℝ) ^ (r + 1) /
      ((2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ)) := by
    apply (le_div_iff₀ denPos).mpr
    rw [pow_succ (x : ℝ) r]
    calc
      _ = ((2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) * C) * (x : ℝ) ^ r := by ring
      _ ≤ (x : ℝ) * (x : ℝ) ^ r := mul_le_mul_of_nonneg_right large (by positivity)
      _ = _ := mul_comm _ _
  have series := Real.pow_div_factorial_le_exp ((x : ℝ) / 2) (by positivity) (r + 1)
  rw [div_pow, div_div] at series
  calc
    _ ≤ _ := bound
    _ ≤ Real.exp ((x : ℝ) / 2) := series
    _ = Real.exp (1 / 2 : ℝ) ^ x := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

/-- Any fixed multiple of a power of the binary logarithm is eventually
bounded by the degree. The proof uses one term of the exponential series. -/
theorem eventually_log2_succ_pow_le_degree (C : ℝ) (nonneg : 0 ≤ C) (r : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, C * ((Nat.log2 D : ℝ) + 1) ^ r ≤ (D : ℝ) := by
  let K := C * (2 : ℝ) ^ r
  obtain ⟨N, Nbig⟩ := exists_nat_gt ((2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) * K)
  refine ⟨2 ^ (N + 1), by positivity, ?_⟩
  intro D Dlarge
  have pos : 0 < D := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) Dlarge
  have logLower : N + 1 ≤ Nat.log2 D := Nat.le_of_not_gt
    (fun h => Nat.not_lt_of_ge Dlarge ((Nat.log2_lt (Nat.ne_of_gt pos)).mp h))
  have twoLower : 2 ^ Nat.log2 D ≤ D := Nat.le_of_not_gt
    (fun h => Nat.lt_irrefl _ ((Nat.log2_lt (Nat.ne_of_gt pos)).mpr h))
  have ellOne : (1 : ℝ) ≤ (Nat.log2 D : ℝ) := by exact_mod_cast (show 1 ≤ Nat.log2 D by omega)
  have threshold : (2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) * K ≤ (Nat.log2 D : ℝ) := by
    exact Nbig.le.trans (by exact_mod_cast (show N ≤ Nat.log2 D by omega))
  calc
    _ ≤ C * (2 * (Nat.log2 D : ℝ)) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) nonneg
    _ = K * (Nat.log2 D : ℝ) ^ r := by rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ Nat.log2 D := multiple_pow_le_two_pow K r (Nat.log2 D) threshold
    _ ≤ _ := by exact_mod_cast twoLower

end
end WeakTotalColoring
