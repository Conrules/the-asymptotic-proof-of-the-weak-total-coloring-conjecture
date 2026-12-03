import WeakTotalColoringMathlib.DyadicLayerConcentration

namespace WeakTotalColoring
namespace DyadicLayers

universe u

noncomputable section
open scoped Classical
open FiniteProbability

variable {A : Type u} {n : ℕ}

def agreesOn (revealed : Finset (Fin n)) (fixed outcome : Fin n → A) : Bool :=
  decide (∀ i ∈ revealed, outcome i = fixed i)

/-- On each observed parameter vector of positive probability, resampling the unobserved
coordinates computes the actual conditional expectation. -/
theorem revealedMean_eq_condition (draws : Fin n → FiniteProbability A)
    (revealed : Finset (Fin n)) (fixed : Fin n → A) (f : (Fin n → A) → ℝ)
    (positive : 0 < (independentTrials draws).mass (agreesOn revealed fixed)) :
    ((independentTrials draws).condition (agreesOn revealed fixed) positive).toReal.expectation f =
      revealedMean draws revealed f fixed := by
  let P := independentTrials draws
  let event := agreesOn revealed fixed
  let μ := revealedMean draws revealed f fixed
  let masked (x : Fin n → A) := if event x then f x else 0
  have hTest (x y : Fin n → A) : event (splice revealed x y) = event x := by
    apply decide_eq_decide.mpr
    constructor <;> intro h i hi <;> simpa [splice, hi] using h i hi
  have hInner (x : Fin n → A) :
      P.toReal.expectation (fun y => masked (splice revealed x y)) = if event x then μ else 0 := by
    rcases Bool.eq_false_or_eq_true (event x) with h | h
    · have hPoint (y : Fin n → A) : masked (splice revealed x y) = f (splice revealed x y) := by
        simp only [masked, hTest, h, ↓reduceIte]
      simp only [hPoint, h, ↓reduceIte]
      change revealedMean draws revealed f x = revealedMean draws revealed f fixed
      apply revealedMean_depends draws revealed f
      exact of_decide_eq_true h
    · have hPoint (y : Fin n → A) : masked (splice revealed x y) = 0 := by
        simp only [masked, hTest, h, Bool.false_eq_true, ↓reduceIte]
      simp only [hPoint, h, Bool.false_eq_true, ↓reduceIte, RealFiniteProbability.expectation_const]
  have hOuter :
      P.toReal.expectation (fun x => if event x then μ else 0) = μ * (P.mass event : ℝ) := by
    have hFn : (fun x => if event x then μ else 0) = fun x => μ * (if event x then 1 else 0) := by
      funext x
      rcases Bool.eq_false_or_eq_true (event x) with h | h <;> simp [h]
    rw [hFn, RealFiniteProbability.expectation_mul, expectation_toReal_indicator]
  have hAll : P.toReal.expectation masked = μ * (P.mass event : ℝ) := by
    calc
      _ = P.toReal.expectation (fun x => P.toReal.expectation (fun y => masked (splice revealed x y))) :=
        (expectation_splice draws revealed masked).symm
      _ = P.toReal.expectation (fun x => if event x then μ else 0) :=
        congrArg P.toReal.expectation (funext hInner)
      _ = _ := hOuter
  have hPos : (0 : ℝ) < (P.mass event : ℝ) := by exact_mod_cast positive
  change (P.condition event positive).toReal.expectation f = μ
  rw [expectation_toReal_condition]
  change P.toReal.expectation masked / (P.mass event : ℝ) = μ
  rw [hAll]
  exact mul_div_cancel_right₀ μ hPos.ne'

end
end DyadicLayers
end WeakTotalColoring
