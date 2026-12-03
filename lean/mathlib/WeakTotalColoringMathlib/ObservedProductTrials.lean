import WeakTotalColoringMathlib.FiniteProductComparison
import WeakTotalColoringMathlib.FiniteResamplingReal

namespace WeakTotalColoring.FiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u v

theorem expectation_toReal_condition_rectangle {n : ℕ} {A : Fin n → Type u} [∀ w, Fintype (A w)]
    (P : (w : Fin n) → FiniteProbability (A w)) (test : (w : Fin n) → A w → Bool)
    (positive : ∀ w, 0 < (P w).mass (test w)) (pRect : 0 < (independentTrials P).mass (rectangle test))
    (f : ((w : Fin n) → A w) → ℝ) :
    ((independentTrials P).condition (rectangle test) pRect).toReal.expectation f =
      (independentTrials (fun w => (P w).condition (test w) (positive w))).toReal.expectation f := by
  rw [RealFiniteProbability.expectation_eq_sum_points,RealFiniteProbability.expectation_eq_sum_points]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  rw [real_mass_as_rat,real_mass_as_rat]
  exact congrArg (fun q : Rat => (q : ℝ)) (expectation_condition_rectangle P test pRect
    (fun y => if @decide (y = z) (Classical.propDecidable _) then 1 else 0))

/-- A finite product conditioned on a full vector of row observations
recombines to its original law when averaged over the observation. -/
theorem expectation_toReal_observed_trials {n : ℕ} {A : Fin n → Type u} {B : Fin n → Type v} [∀ w, Fintype (A w)]
    (P : (w : Fin n) → FiniteProbability (A w)) (observe : (w : Fin n) → A w → B w)
    (positive : ∀ w z, 0 < (P w).mass (observationFiber (observe w) (observe w z)))
    (value : ((w : Fin n) → B w) → ((w : Fin n) → A w) → ℝ) :
    (independentTrials P).toReal.expectation (fun outer =>
      (independentTrials (fun w => (P w).condition (observationFiber (observe w) (observe w (outer w)))
        (positive w (outer w)))).toReal.expectation (value (fun w => observe w (outer w)))) =
      (independentTrials P).toReal.expectation (fun raw => value (fun w => observe w (raw w)) raw) := by
  let obs (ω : (w : Fin n) → A w) := fun w => observe w (ω w)
  have h := expectation_toReal_observation_fibers (independentTrials P) obs value
  refine Eq.trans ?_ h
  apply congrArg (independentTrials P).toReal.expectation
  funext outer
  let test (w : Fin n) := observationFiber (observe w) (observe w (outer w))
  have layout : rectangle test = observationFiber obs (obs outer) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    rw [rectangle_eq_true]
    simp only [observationFiber,decide_eq_true_eq,test,obs]
    exact ⟨fun h => funext h,fun h w => congrFun h w⟩
  have rectPositive : 0 < (independentTrials P).mass (rectangle test) :=
    mass_rectangle_pos P test (fun w => positive w (outer w))
  have hp : 0 < (independentTrials P).mass (observationFiber obs (obs outer)) := by
    rw [← layout]
    exact rectPositive
  rw [dif_pos hp]
  have sameLaw (b : ((w : Fin n) → A w) → Bool) (e : b = rectangle test)
      (hb : 0 < (independentTrials P).mass b) :
      (independentTrials P).condition b hb = (independentTrials P).condition (rectangle test) rectPositive := by
    subst b
    rfl
  rw [sameLaw _ layout.symm hp]
  exact (expectation_toReal_condition_rectangle P test (fun w => positive w (outer w)) rectPositive _).symm

end
end WeakTotalColoring.FiniteProbability
