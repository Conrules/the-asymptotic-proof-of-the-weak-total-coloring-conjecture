import WeakTotalColoring.WithinGroupKernel
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace WeakTotalColoring.WithinGroupKernel

open BinaryCoordinateMixing
open scoped Classical

noncomputable section

private abbrev scale (n : Nat) : ℝ := ((2 ^ n : Nat) : ℝ)

theorem remainingWeight_real_eq (n : Nat) : (remainingWeight n : ℝ) = 1 / scale n := by
  have h := congrArg (fun q : Rat => (q : ℝ)) (remainingWeight_mul_pow_two n)
  push_cast at h ⊢
  exact (eq_div_iff (by positivity)).mpr h

/-- Upper half of the initial mixing estimate for a group with an extra color. -/
theorem twoPass_probability_le {n : Nat} (large : 100000 ≤ 2 ^ n) (d : Word n) (a c : Label n) :
    (massAt (twoPass d a) c : ℝ) ≤ (1 + 1 / 100000) / (scale n + 1) := by
  have hS : 100000 ≤ scale n := by exact_mod_cast large
  have hPos : 0 < scale n := by positivity
  have upper : 1 / scale n ≤ (1 + 1 / 100000 : ℝ) / (scale n + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < scale n + 1)).mpr
    have prod : (1 / scale n) * scale n = 1 := one_div_mul_cancel hPos.ne'
    have small : (1 : ℝ) / scale n ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) hS
    rw [mul_add, prod, mul_one]
    linarith
  have h0 : 0 ≤ (1 : ℝ) / scale n := by positivity
  have h1 : (1 : ℝ) / scale n ≤ 1 := by
    apply (div_le_iff₀ hPos).mpr
    linarith
  have reduced : (1 - 1 / scale n) * (1 / scale n) ≤ 1 / scale n := by
    apply mul_le_of_le_one_left h0
    linarith
  cases c with
  | none =>
    rw [twoPass_extra]
    by_cases h : a = none
    · simp only [h, if_true, Rat.cast_zero]
      exact h0.trans upper
    · simp only [h, if_false, remainingWeight_real_eq]
      exact upper
  | some c =>
    rw [twoPass_ordinary]
    by_cases h : a = none
    · simp only [h, if_true, remainingWeight_real_eq]
      exact upper
    · simp only [h, if_false, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, remainingWeight_real_eq]
      exact reduced.trans upper

/-- Lower half of the initial mixing estimate for an ordinary color. -/
theorem twoPass_ordinary_probability_ge {n : Nat} (large : 100000 ≤ 2 ^ n)
    (d : Word n) (a : Label n) (c : Word n) :
    (1 - 1 / 100000 : ℝ) / (scale n + 1) ≤ (massAt (twoPass d a) (some c) : ℝ) := by
  have hS : 100000 ≤ scale n := by exact_mod_cast large
  have hPos : 0 < scale n := by positivity
  have hPos' : 0 < scale n + 1 := by positivity
  have hSq : 100000 ≤ (scale n) ^ 2 := by
    have h := mul_le_mul hS (show 1 ≤ scale n by linarith) (by norm_num : (0 : ℝ) ≤ 1) hPos.le
    nlinarith only [h]
  have lower : (1 - 1 / 100000 : ℝ) / (scale n + 1) ≤
      (1 - 1 / scale n) * (1 / scale n) := by
    apply (div_le_iff₀ hPos').mpr
    field_simp [hPos.ne']
    nlinarith only [hSq]
  rw [twoPass_ordinary]
  by_cases h : a = none
  · simp only [h, if_true, remainingWeight_real_eq]
    exact lower.trans (mul_le_of_le_one_left (by positivity) (sub_le_self 1 (by positivity)))
  · simpa only [h, if_false, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, remainingWeight_real_eq] using lower

end

end WeakTotalColoring.WithinGroupKernel
