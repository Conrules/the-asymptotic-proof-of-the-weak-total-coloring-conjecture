import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.ExponentialFreedman
import WeakTotalColoringMathlib.RealWeightedSums

namespace WeakTotalColoring.RealFiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u v

/-- Move a finite sum of terms outside the expectation. -/
theorem expectation_finset_sum {Ω : Type u} {I : Type v} (P : RealFiniteProbability Ω)
    (terms : Finset I) (value : I → Ω → ℝ) :
    P.expectation (fun ω => ∑ j ∈ terms, value j ω) = ∑ j ∈ terms, P.expectation (value j) := by
  induction terms using Finset.induction_on with
  | empty => simp
  | @insert j terms fresh ih => simp only [Finset.sum_insert fresh,expectation_add,ih]

/-- One-sided weighted Chernoff bound on a product with heterogeneous
coordinate types. The denominator uses an upper bound on the total
mean; terms with zero mean are permitted. -/
theorem bounded_independent_sum_upper_tail {n : ℕ} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i)) (value : (i : Fin n) → domain i → ℝ)
    {B mean z : ℝ} (Bpos : 0 < B) (meanPos : 0 < mean) (zPos : 0 < z)
    (bounded : ∀ i, (trials i).AlmostSure (fun x => 0 ≤ value i x ∧ value i x ≤ B))
    (meanCap : (∑ i, (trials i).expectation (value i)) ≤ mean) :
    (independentTrials trials).mass (fun a => mean+z ≤ ∑ i, value i (a i)) ≤
      Real.exp (-(z^2)/(2*(B*mean+B*z))) := by
  let P := independentTrials trials
  let row (i : Fin n) : BoundedTrial (domain i) B := ⟨trials i,value i,bounded i⟩
  let centered (a : (i : Fin n) → domain i) := ∑ i, (row i).centered (a i)
  have hMono : P.mass (fun a => mean+z ≤ ∑ i, value i (a i)) ≤ P.mass (fun a => z ≤ centered a) := by
    apply P.mass_mono_of_event_imp
    intro a ha
    change z ≤ ∑ i, ((row i).value (a i) - (row i).mean)
    rw [Finset.sum_sub_distrib]
    change z ≤ (∑ i, value i (a i)) - (∑ i, (trials i).expectation (value i))
    linarith only [ha,meanCap]
  obtain ⟨lam,lNonneg,lSmall,hExp⟩ := exists_freedman_parameter Bpos (mul_pos Bpos meanPos) zPos
  let coeff := lam^2/(2*(1-lam*B))
  have coeff0 : 0 ≤ coeff := by
    dsimp only [coeff]
    have : 0 < 1-lam*B := sub_pos.mpr lSmall
    positivity
  have hMoment : P.expectation (fun a => Real.exp (lam*centered a)) ≤ Real.exp (coeff*(B*mean)) := by
    have hProd : (fun a => Real.exp (lam*centered a)) =
        fun a => ∏ i, Real.exp (lam*(row i).centered (a i)) := by
      funext a
      change Real.exp (lam * ∑ i, (row i).centered (a i)) = _
      rw [Finset.mul_sum,Real.exp_sum]
    rw [hProd]
    change (independentTrials trials).expectation _ ≤ _
    rw [expectation_product_independentTrials trials (fun i x => Real.exp (lam*(row i).centered x))]
    calc
      _ ≤ ∏ i, Real.exp (coeff * (B * (row i).mean)) := by
        apply Finset.prod_le_prod
        · intro i _
          exact (trials i).expectation_nonneg _ (fun _ _ _ => (Real.exp_pos _).le)
        · intro i _
          have h := (trials i).expectation_exp_le_of_centered (row i).centered B lam lNonneg lSmall
            (row i).centered_bounded (row i).expectation_centered
          exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (row i).variance_le coeff0))
      _ ≤ _ := by
        rw [← Real.exp_sum,← Finset.mul_sum,← Finset.mul_sum]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left meanCap Bpos.le) coeff0
  have hMarkov := P.mass_le_expectation_div (fun a => z ≤ centered a) (fun a => Real.exp (lam*centered a))
    (Real.exp (lam*z)) (Real.exp_pos _) (fun _ _ _ => (Real.exp_pos _).le)
    (fun a _ _ reached => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left reached lNonneg))
  apply hMono.trans (hMarkov.trans _)
  calc
    _ ≤ Real.exp (coeff*(B*mean)) / Real.exp (lam*z) :=
      div_le_div_of_nonneg_right hMoment (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_sub]; exact congrArg Real.exp hExp

end
end WeakTotalColoring.RealFiniteProbability
