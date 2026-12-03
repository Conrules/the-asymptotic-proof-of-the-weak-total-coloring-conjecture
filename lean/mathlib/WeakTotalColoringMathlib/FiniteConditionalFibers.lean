import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical

variable {Ω : Type u} {A : Type v}

namespace RealFiniteProbability

private theorem weightedSum_expectation_comm (Q : RealFiniteProbability A)
    (f : Ω → A → ℝ) (rows : List (Ω × ℝ)) :
    weightedSum (fun x => Q.expectation (f x)) rows =
      Q.expectation (fun y => weightedSum (fun x => f x y) rows) := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨x, r⟩
    simp only [weightedSum, expectation_add, expectation_mul, ih]

theorem expectation_comm (P : RealFiniteProbability Ω) (Q : RealFiniteProbability A)
    (f : Ω → A → ℝ) :
    P.expectation (fun x => Q.expectation (f x)) =
      Q.expectation (fun y => P.expectation (fun x => f x y)) :=
  weightedSum_expectation_comm Q f P.support

end RealFiniteProbability

namespace FiniteProbability

/-- A supporting outcome of positive weight gives positive mass to every event containing it. -/
theorem mass_pos_of_positive_row (P : FiniteProbability Ω) (event : Ω → Bool)
    {row : Ω × Rat} (hrow : row ∈ P.support) (hp : 0 < row.2) (he : event row.1 = true) :
    0 < P.mass event := by
  by_contra! hn
  have hz : P.mass event = 0 := le_antisymm hn (P.mass_nonneg event)
  let I : Ω → Rat := fun x => if event x then 1 else 0
  have hI : P.AlmostSure (fun x => 0 ≤ I x) := by
    intro r _ _
    dsimp only [I]
    split <;> norm_num
  have hzero := P.almostSure_zero_of_nonnegative_expectation_zero I hI hz
  have hw := hzero row hrow hp
  simp [I, he] at hw

/-- The fiber of a finite-law observation through a specified value. -/
def observationFiber (obs : Ω → A) (a : A) : Ω → Bool := fun x => decide (obs x = a)

theorem observation_fiber_pos (P : FiniteProbability Ω) (obs : Ω → A) :
    P.AlmostSure (fun x => 0 < P.mass (observationFiber obs (obs x))) := by
  intro row hrow hp
  exact P.mass_pos_of_positive_row _ hrow hp (by simp [observationFiber])

/-- Conditional real expectation recombined over all observation fibers.
The law of the observation is finite because the original probability law has finite support. -/
theorem expectation_toReal_observation_fibers (P : FiniteProbability Ω)
    (obs : Ω → A) (f : A → Ω → ℝ) :
    P.toReal.expectation (fun x =>
      if h : 0 < P.mass (observationFiber obs (obs x)) then
        (P.condition (observationFiber obs (obs x)) h).toReal.expectation (f (obs x))
      else 0) = P.toReal.expectation (fun x => f (obs x) x) := by
  let weight (a : A) := (P.mass (observationFiber obs a) : ℝ)
  let kernel (x y : Ω) := if obs y = obs x then (weight (obs y))⁻¹ * f (obs y) y else 0
  have hpos : P.toReal.AlmostSure (fun x => 0 < P.mass (observationFiber obs (obs x))) :=
    (almostSure_toReal P _).mpr (P.observation_fiber_pos obs)
  calc
    _ = P.toReal.expectation (fun x => P.toReal.expectation (kernel x)) := by
      apply P.toReal.expectation_congr_of_almostSure
      refine hpos.mono fun x hx => ?_
      rw [dif_pos hx, expectation_toReal_condition, div_eq_inv_mul, ← RealFiniteProbability.expectation_mul]
      apply congrArg P.toReal.expectation
      funext y
      by_cases h : obs y = obs x <;> simp [kernel, observationFiber, weight, h]
    _ = P.toReal.expectation (fun y => P.toReal.expectation (fun x => kernel x y)) :=
      RealFiniteProbability.expectation_comm _ _ kernel
    _ = _ := by
      apply P.toReal.expectation_congr_of_almostSure
      refine hpos.mono fun y hy => ?_
      have hKernel : (fun x => kernel x y) =
          fun x => ((weight (obs y))⁻¹ * f (obs y) y) *
            (if observationFiber obs (obs y) x then 1 else 0) := by
        funext x
        by_cases h : obs y = obs x
        · simp only [kernel, observationFiber, if_pos h, decide_eq_true h.symm, ↓reduceIte, mul_one]
        · simp only [kernel, observationFiber, if_neg h, decide_eq_false (Ne.symm h),
            Bool.false_eq_true, ↓reduceIte, mul_zero]
      have hIndicator : P.toReal.expectation (fun x => if observationFiber obs (obs y) x then 1 else 0) =
          weight (obs y) := expectation_toReal_indicator P (observationFiber obs (obs y))
      rw [hKernel, RealFiniteProbability.expectation_mul, hIndicator]
      have hWeight : 0 < weight (obs y) := by dsimp only [weight]; exact_mod_cast hy
      change ((weight (obs y))⁻¹ * f (obs y) y) * weight (obs y) = f (obs y) y
      field_simp [hWeight.ne']

/-- A fiber's positive probability under a posterior is equivalent to positive probability
of the corresponding longer transcript in the original law. -/
theorem condition_mass_pos_iff (P : FiniteProbability Ω) (prior q : Ω → Bool) (h : 0 < P.mass prior) :
    0 < (P.condition prior h).mass q ↔ 0 < P.mass (fun x => q x && prior x) := by
  have he : (fun x => prior x && q x) = (fun x => q x && prior x) := funext (fun _ => Bool.and_comm _ _)
  rw [mass_condition, he, lt_div_iff₀ h, zero_mul]

/-- Conditioning on two consecutive positive-mass events yields the intersection posterior. -/
theorem expectation_toReal_condition_condition (P : FiniteProbability Ω) (prior q : Ω → Bool)
    (h : 0 < P.mass prior) (hq : 0 < P.mass (fun x => q x && prior x)) (f : Ω → ℝ) :
    ((P.condition prior h).condition q ((P.condition_mass_pos_iff prior q h).mpr hq)).toReal.expectation f =
      (P.condition (fun x => q x && prior x) hq).toReal.expectation f := by
  have he : (fun x => prior x && q x) = (fun x => q x && prior x) := funext (fun _ => Bool.and_comm _ _)
  have hMask : (fun x => if prior x then (if q x then f x else 0) else 0) =
      fun x => if q x && prior x then f x else 0 := by
    funext x
    rcases Bool.eq_false_or_eq_true (prior x) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q x) with hq | hq <;> simp [hp, hq]
  rw [expectation_toReal_condition, expectation_toReal_condition, expectation_toReal_condition,
    mass_condition, Rat.cast_div, he, hMask]
  have hA : (0 : ℝ) < (P.mass prior : ℝ) := by exact_mod_cast h
  have hB : (0 : ℝ) < (P.mass (fun x => q x && prior x) : ℝ) := by exact_mod_cast hq
  field_simp [hA.ne', hB.ne']

end FiniteProbability

end
end WeakTotalColoring
