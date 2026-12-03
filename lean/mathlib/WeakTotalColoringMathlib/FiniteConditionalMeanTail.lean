import WeakTotalColoringMathlib.FiniteResampling

namespace WeakTotalColoring.FiniteProbability

open scoped Classical
noncomputable section

universe u
variable {Ω : Type u}

/-- A bounded statistic's unconditional mean is at most its conditional
mean plus the usual deviation allowance and the conditional tail error. -/
theorem expectation_le_condition_expectation_add_tail
    (P : FiniteProbability Ω) (condition : Ω → Bool) (positive : 0 < P.mass condition)
    (f : Ω → ℚ) {B radius tail : ℚ} (range : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B)
    (radius0 : 0 ≤ radius)
    (estimate : P.mass (fun ω => decide (radius < |f ω - P.expectation f|)) ≤ tail) :
    P.expectation f ≤ (P.condition condition positive).expectation f +
      radius + B*tail/P.mass condition := by
  let R := P.condition condition positive
  let μ := P.expectation f
  let event := fun ω => decide (radius < |f ω - μ|)
  have upper : μ ≤ B := by rw [← P.expectation_const B]; exact P.expectation_mono fun ω => (range ω).2
  have B0 : 0 ≤ B := by
    obtain ⟨ω⟩ := P.nonempty
    exact (range ω).1.trans (range ω).2
  have point (ω : Ω) : μ ≤ f ω + radius + B * (if event ω then 1 else 0) := by
    by_cases h : radius < |f ω - μ|
    · have eq : event ω = true := decide_eq_true h
      simp only [eq, if_true, mul_one]
      linarith only [upper, radius0, (range ω).1]
    · have eq : event ω = false := decide_eq_false h
      have near := (abs_le.mp (le_of_not_gt h)).1
      simp only [eq, Bool.false_eq_true, if_false, mul_zero, add_zero]
      linarith only [near]
  have means := R.expectation_mono point
  rw [expectation_const, expectation_add, expectation_add, expectation_const, expectation_mul_left,
    expectation_indicator] at means
  have prob : R.mass event ≤ tail / P.mass condition := by
    unfold R
    rw [mass_condition]
    apply div_le_div_of_nonneg_right _ positive.le
    exact (P.mass_mono (b := event) (fun _ h => (Bool.and_eq_true_iff.mp h).2)).trans estimate
  calc
    μ ≤ R.expectation f + radius + B * R.mass event := means
    _ ≤ R.expectation f + radius + B * (tail/P.mass condition) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left prob B0)
    _ = _ := by ring

end

end WeakTotalColoring.FiniteProbability

