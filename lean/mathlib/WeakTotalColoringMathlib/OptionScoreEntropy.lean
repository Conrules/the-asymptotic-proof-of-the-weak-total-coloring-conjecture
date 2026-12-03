import WeakTotalColoringMathlib.OptionScoreBudget
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def bucketMass (bucket : Finset A.Id) : ℚ := ∑ e ∈ bucket, A.weight e

theorem bucketMass_pos (bucket : Finset A.Id) (nonempty : bucket.Nonempty) :
    0 < A.bucketMass bucket := by
  obtain ⟨e,he⟩ := nonempty
  exact (A.terminal_weight_pos e).trans_le
    (Finset.single_le_sum (fun f _ => (A.terminal_weight_pos f).le) he)

/-- Bound the per-source atomic budget with a real exponential. The
source's own weight is kept explicit, so a bin which reads no option at
that source contributes zero. -/
theorem bucket_atom_budget_le_exp (bucket : Finset A.Id) (k : ℕ) (x : Fin n) (t : ℚ) (positive : 0 < t) :
    ((∑ s ∈ (A.bucketAtoms bucket (k+1)).filter (fun s => x ∈ A.atomRead s), A.atomWeight s : ℚ) : ℝ) ≤
      ((∑ e ∈ bucket.filter (fun e => A.source e = x), 2*A.weight e : ℚ) : ℝ) *
      (Real.exp ((t:ℝ) * (2 * (A.bucketMass bucket : ℝ))) / (t:ℝ)^k) := by
  have hReal : 0 < (t : ℝ) := by exact_mod_cast positive
  have hRaw := Rat.cast_le (K := ℝ).mpr (A.bucket_atom_budget_le bucket k x t positive)
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_prod,Rat.cast_pow] at hRaw
  apply hRaw.trans
  apply mul_le_mul_of_nonneg_left
  · apply div_le_div_of_nonneg_right _ (pow_nonneg hReal.le k)
    have hExpo :
        (t:ℝ) * (2 * (A.bucketMass bucket : ℝ)) = ∑ e ∈ bucket, (t:ℝ)*(2*(A.weight e : ℝ)) := by
      rw [bucketMass,Rat.cast_sum,Finset.mul_sum,Finset.mul_sum]
    rw [hExpo,Real.exp_sum]
    apply Finset.prod_le_prod
    · intro e _
      push_cast
      have h : (0 : ℝ) ≤ A.weight e := by exact_mod_cast (A.terminal_weight_pos e).le
      positivity
    · intro e _
      push_cast
      linarith only [Real.add_one_le_exp ((t:ℝ)*(2*(A.weight e:ℝ)))]
  · exact_mod_cast Finset.sum_nonneg (fun e _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (A.terminal_weight_pos e).le)

private theorem rooted_weight_le_two (bucket : Finset A.Id) (x : Fin n) :
    (∑ e ∈ bucket.filter (fun e => A.source e = x), 2*A.weight e) ≤ 2 := by
  have hSubset : bucket.filter (fun e => A.source e = x) ⊆ A.sourceOptions x := by
    intro e he
    exact A.mem_sourceOptions.mpr (Finset.mem_filter.mp he).2
  rw [← Finset.mul_sum]
  have mass : (∑ e ∈ bucket.filter (fun e => A.source e = x), A.weight e) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun e _ _ =>
      (A.terminal_weight_pos e).le)).trans (A.sourceOptions_weight_le_one x)
  exact (mul_le_mul_of_nonneg_left mass (by norm_num)).trans_eq (mul_one _)

/-- Conditioned on a specified source being read, the exponential
budget for k further choices is governed by bucket mass divided by k. -/
theorem bucket_atom_budget_le_small_ratio (bucket : Finset A.Id) (k : ℕ) (kPos : 0 < k)
    (nonempty : bucket.Nonempty) (x : Fin n) :
    ((∑ s ∈ (A.bucketAtoms bucket (k+1)).filter (fun s => x ∈ A.atomRead s), A.atomWeight s : ℚ) : ℝ) ≤
      2 * (2 * Real.exp 1 * (A.bucketMass bucket : ℝ) / (k:ℝ))^k := by
  let m := A.bucketMass bucket
  let t := (k:ℚ)/(2*m)
  have hM : 0 < m := A.bucketMass_pos bucket nonempty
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
  have hFactor : ((∑ e ∈ bucket.filter (fun e => A.source e = x), 2*A.weight e : ℚ) : ℝ) ≤ 2 := by
    exact_mod_cast A.rooted_weight_le_two bucket x
  have hBudget := A.bucket_atom_budget_le_exp bucket k x t tPos
  change _ ≤ _ * (Real.exp ((t:ℝ) * (2 * (m : ℝ))) / (t:ℝ)^k) at hBudget
  rw [hEq, ← mul_one (k : ℝ), Real.exp_nat_mul, ← div_pow, hRatio] at hBudget
  exact hBudget.trans (mul_le_mul_of_nonneg_right hFactor (pow_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hMR.le) hKR.le) k))

end
end WeakTotalColoring.OptionTable
