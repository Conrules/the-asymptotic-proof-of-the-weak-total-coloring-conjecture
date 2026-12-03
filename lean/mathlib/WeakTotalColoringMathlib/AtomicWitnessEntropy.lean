import WeakTotalColoringMathlib.AtomicWitnessBudget
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators

namespace WeakTotalColoring.AtomicWitnessBudget

noncomputable section
open scoped Classical BigOperators

universe u v
variable {X : Type u} {S : Type v} [DecidableEq X] [DecidableEq S]

def bucketMass (weight : X → ℚ) (bucket : Finset X) : ℚ := ∑ e ∈ bucket, weight e

variable (slot : X → S) (weight : X → ℚ) (nonnegative : ∀ e, 0 ≤ weight e)

include nonnegative in
/-- Bound the per-source atomic budget with a real exponential. The
source's own weight is kept explicit, so a bin which reads no option at
that source contributes zero. -/
theorem bucket_atom_budget_le_exp (bucket : Finset X) (k : ℕ) (x : S) (t : ℚ) (positive : 0 < t) :
    ((∑ s ∈ (bucketAtoms slot bucket (k+1)).filter (fun s => x ∈ atomRead slot s), atomWeight weight s : ℚ) : ℝ) ≤
      ((∑ e ∈ bucket.filter (fun e => slot e = x), 2*weight e : ℚ) : ℝ) *
      (Real.exp ((t:ℝ) * (2 * (bucketMass weight bucket : ℝ))) / (t:ℝ)^k) := by
  have hReal : 0 < (t : ℝ) := by exact_mod_cast positive
  have hRaw := Rat.cast_le (K := ℝ).mpr (bucket_atom_budget_le slot weight nonnegative bucket k x t positive)
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_prod,Rat.cast_pow] at hRaw
  apply hRaw.trans
  apply mul_le_mul_of_nonneg_left
  · apply div_le_div_of_nonneg_right _ (pow_nonneg hReal.le k)
    have hExpo :
        (t:ℝ) * (2 * (bucketMass weight bucket : ℝ)) = ∑ e ∈ bucket, (t:ℝ)*(2*(weight e : ℝ)) := by
      rw [bucketMass,Rat.cast_sum,Finset.mul_sum,Finset.mul_sum]
    rw [hExpo,Real.exp_sum]
    apply Finset.prod_le_prod
    · intro e _
      push_cast
      have h : (0 : ℝ) ≤ weight e := by exact_mod_cast (nonnegative e)
      positivity
    · intro e _
      push_cast
      linarith only [Real.add_one_le_exp ((t:ℝ)*(2*(weight e:ℝ)))]
  · exact_mod_cast Finset.sum_nonneg (fun e _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (nonnegative e))

include nonnegative in
/-- Conditioned on a specified source being read, the exponential
budget for k further choices is governed by bucket mass divided by k. -/
theorem bucket_atom_budget_le_small_ratio (bucket : Finset X) (k : ℕ) (kPos : 0 < k)
    (mass_pos : 0 < bucketMass weight bucket) (x : S) :
    ((∑ s ∈ (bucketAtoms slot bucket (k+1)).filter (fun s => x ∈ atomRead slot s), atomWeight weight s : ℚ) : ℝ) ≤
      ((∑ e ∈ bucket.filter (fun e => slot e = x), 2*weight e : ℚ) : ℝ) *
      (2 * Real.exp 1 * (bucketMass weight bucket : ℝ) / (k:ℝ))^k := by
  let m := bucketMass weight bucket
  let t := (k:ℚ)/(2*m)
  have hM : 0 < m := mass_pos
  have hK : (0:ℚ) < k := by exact_mod_cast kPos
  have tPos : 0 < t := div_pos hK (mul_pos (by norm_num) hM)
  have hMR : 0 < (m:ℝ) := by exact_mod_cast hM
  have hKR : (0:ℝ) < k := by exact_mod_cast kPos
  have hEq : (t:ℝ) * (2 * (m:ℝ)) = (k:ℝ) := by
    dsimp only [t]
    push_cast
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hMR.ne')
  have hRatio : Real.exp 1 / (t:ℝ) = 2 * Real.exp 1 * (m:ℝ) / (k:ℝ) := by
    dsimp only [t]
    push_cast
    rw [div_div_eq_mul_div]
    congr 1
    ring
  have hBudget := bucket_atom_budget_le_exp slot weight nonnegative bucket k x t tPos
  change _ ≤ _ * (Real.exp ((t:ℝ) * (2 * (m : ℝ))) / (t:ℝ)^k) at hBudget
  rw [hEq, ← mul_one (k : ℝ), Real.exp_nat_mul, ← div_pow, hRatio] at hBudget
  exact hBudget

end
end WeakTotalColoring.AtomicWitnessBudget
