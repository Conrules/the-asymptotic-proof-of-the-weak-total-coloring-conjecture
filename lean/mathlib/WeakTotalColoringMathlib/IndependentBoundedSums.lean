import WeakTotalColoringMathlib.WeightedChernoff
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.RealFiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u
variable {n : Nat} {domain : Fin n → Type u}

/-- The one-sided finite weighted Chernoff bound for an independent
product with a potentially different value type at each source. -/
theorem independent_bounded_sum_upper_tail
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (score : (i : Fin n) → domain i → ℝ) {B μ z : ℝ} (B0 : 0 < B) (μ0 : 0 < μ) (z0 : 0 < z)
    (bounded : ∀ i, (trials i).AlmostSure (fun v => 0 ≤ score i v ∧ score i v ≤ B))
    (meanBound : (∑ i : Fin n, (trials i).expectation (score i)) ≤ μ) :
    (independentTrials trials).mass (fun ω => μ+z ≤ ∑ i : Fin n, score i (ω i)) ≤
      Real.exp (-(z^2)/(2*(B*μ+B*z))) := by
  let P := independentTrials trials
  let item := fun i => (⟨trials i, score i, bounded i⟩ : BoundedTrial (domain i) B)
  let centered := fun ω : (i : Fin n) → domain i => ∑ i : Fin n, (item i).centered (ω i)
  change (∑ i : Fin n, (item i).mean) ≤ μ at meanBound
  obtain ⟨rate, rate0, rateSmall, exactRate⟩ := exists_freedman_parameter B0 (mul_pos B0 μ0) z0
  let factor := rate^2/(2*(1-rate*B))
  have factor0 : 0 ≤ factor := div_nonneg (sq_nonneg _) (by linarith only [rateSmall])
  have each (i : Fin n) :
      (trials i).expectation (fun x => Real.exp (rate*(item i).centered x)) ≤
        Real.exp (factor*B*(item i).mean) := by
    have e := (trials i).expectation_exp_le_of_centered (item i).centered B rate rate0 rateSmall
      (item i).centered_bounded (item i).expectation_centered
    refine e.trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ factor*(B*(item i).mean) := mul_le_mul_of_nonneg_left (item i).variance_le factor0
      _ = _ := by ring
  have error : P.expectation (fun ω => Real.exp (rate*centered ω)) ≤ Real.exp (factor*(B*μ)) := by
    have eq : (fun ω => Real.exp (rate*centered ω)) =
        fun ω => ∏ i : Fin n, Real.exp (rate*(item i).centered (ω i)) := by
      funext ω
      unfold centered
      rw [Finset.mul_sum, Real.exp_sum]
    rw [eq]
    change (independentTrials trials).expectation
      (fun ω => ∏ i, Real.exp (rate * (item i).centered (ω i))) ≤ _
    rw [expectation_product_independentTrials trials (fun i x => Real.exp (rate*(item i).centered x))]
    calc
      _ ≤ ∏ i : Fin n, Real.exp (factor*B*(item i).mean) := Finset.prod_le_prod
        (fun i _ => (trials i).expectation_nonneg _ (fun _ _ _ => Real.exp_nonneg _)) (fun i _ => each i)
      _ = Real.exp (factor*B*(∑ i : Fin n, (item i).mean)) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left meanBound B0.le) factor0)
  have domination (ω : (i : Fin n) → domain i)
      (large : μ+z ≤ ∑ i : Fin n, score i (ω i)) : z ≤ centered ω := by
    have layout : centered ω = (∑ i : Fin n, score i (ω i)) - (∑ i : Fin n, (item i).mean) := by
      unfold centered
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [layout]
    linarith only [large, meanBound]
  have bound := P.mass_le_expectation_div (fun ω => μ+z ≤ ∑ i : Fin n, score i (ω i))
    (fun ω => Real.exp (rate*centered ω)) (Real.exp (rate*z)) (Real.exp_pos _)
    (fun _ _ _ => Real.exp_nonneg _) (fun row _ _ h => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (domination row.1 h) rate0))
  refine bound.trans ?_
  calc
    _ ≤ Real.exp (factor*(B*μ)) / Real.exp (rate*z) :=
      div_le_div_of_nonneg_right error (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_sub, exactRate]

end

end WeakTotalColoring.RealFiniteProbability

