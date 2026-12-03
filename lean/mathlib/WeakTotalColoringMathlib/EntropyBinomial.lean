import WeakTotalColoringMathlib.EntropyRecordShapes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.EntropyReplay

open scoped Classical BigOperators
noncomputable section

/-- A binomial bound in a form that can be used with integer bucket caps. -/
theorem choose_le_of_ratio (N k B : Nat) (capacity : 3*N ≤ B*k) :
    N.choose k ≤ B^k := by
  have leading : (N : ℝ) ≤ ((B : ℝ)/3)*(k : ℝ) := by
    have cast : (3 : ℝ)*(N : ℝ) ≤ (B : ℝ)*(k : ℝ) := by exact_mod_cast capacity
    linarith only [cast]
  have factorialPositive : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have taylor := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have eThree : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x := 1) (n := 4) (by norm_num) (by norm_num) (by decide)
    exact h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have expBound : Real.exp (k : ℝ) ≤ (3 : ℝ)^k := by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le eThree _
  have result : (N.choose k : ℝ) ≤ (B : ℝ)^k := by
    calc
      _ ≤ (N : ℝ)^k/(k.factorial : ℝ) := Nat.choose_le_pow_div k N
      _ ≤ (((B : ℝ)/3)*(k : ℝ))^k/(k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) leading _) factorialPositive.le
      _ = ((B : ℝ)/3)^k*((k : ℝ)^k/(k.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
      _ ≤ ((B : ℝ)/3)^k*(3:ℝ)^k := mul_le_mul_of_nonneg_left (taylor.trans expBound) (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  exact_mod_cast result

universe u w x y
variable {Variable : Type u} {Mark : Type w} {Test : Type x} {Bin : Type y}
variable [DecidableEq Variable] [DecidableEq Mark] [Fintype Test] [Fintype Bin]

omit [DecidableEq Mark] in
/-- Separate catalogue growth due to the fresh mark from the binomial
growth of the other erased marks. -/
theorem markRecord_card_le (owner : Mark → Variable) (possible : Test → Bin → Finset Mark)
    (caps : Test → Bin → Nat) (B : Nat) (base : 1 ≤ B)
    (ratios : ∀ t b, 3*(possible t b).card ≤ B*caps t b)
    (localGrowth : ∀ v j, (∑ key ∈ localBins owner possible caps v j,
      (freshMarks owner possible v key).card) ≤ 2^j) (v : Variable) (j : Nat) :
    Fintype.card (MarkRecord owner possible caps v j) ≤ (2*B)^j := by
  rw [markRecord_card]
  calc
    _ ≤ ∑ key ∈ localBins owner possible caps v j,
        (freshMarks owner possible v key).card * B^(j-1) := by
      apply Finset.sum_le_sum
      intro key included
      have size := (Finset.mem_filter.mp included).2.1
      have k : j-1 = caps key.1 key.2 := by omega
      rw [k]
      exact Nat.mul_le_mul_left _
        (choose_le_of_ratio _ _ _ (ratios _ _))
    _ = (∑ key ∈ localBins owner possible caps v j, (freshMarks owner possible v key).card) * B^(j-1) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 2^j*B^j := Nat.mul_le_mul (localGrowth v j)
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one base) (Nat.sub_le _ _))
    _ = _ := by rw [mul_pow]

end
end WeakTotalColoring.EntropyReplay
