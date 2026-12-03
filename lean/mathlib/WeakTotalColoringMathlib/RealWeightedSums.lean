import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WeakTotalColoringMathlib.RealFiniteProbability

namespace WeakTotalColoring
namespace RealFiniteProbability

universe u

noncomputable section

variable {Ω : Type u} {B : ℝ}

/-- A finite real random variable taking values in `[0, B]` almost surely. -/
structure BoundedTrial (Ω : Type u) (B : ℝ) where
  law : RealFiniteProbability Ω
  value : Ω → ℝ
  bounded : law.AlmostSure (fun x => 0 ≤ value x ∧ value x ≤ B)

namespace BoundedTrial

def mean (X : BoundedTrial Ω B) : ℝ := X.law.expectation X.value

def centered (X : BoundedTrial Ω B) (x : Ω) : ℝ := X.value x - X.mean

def variance (X : BoundedTrial Ω B) : ℝ := X.law.expectation (fun x => X.centered x ^ 2)

theorem mean_nonneg (X : BoundedTrial Ω B) : 0 ≤ X.mean :=
  X.law.expectation_nonneg X.value (X.bounded.mono fun _ h => h.1)

theorem mean_le (X : BoundedTrial Ω B) : X.mean ≤ B := by
  simpa [mean] using X.law.expectation_mono_of_almostSure (f := X.value) (g := fun _ => B)
    (X.bounded.mono fun _ h => h.2)

theorem centered_bounded (X : BoundedTrial Ω B) : X.law.AlmostSure (fun x => |X.centered x| ≤ B) := by
  refine X.bounded.mono ?_
  intro x h
  apply abs_le.mpr
  dsimp [centered]
  constructor <;> linarith [X.mean_nonneg, X.mean_le]

theorem expectation_centered (X : BoundedTrial Ω B) : X.law.expectation X.centered = 0 := by
  change X.law.expectation (fun x => X.value x - X.mean) = 0
  simp only [sub_eq_add_neg, expectation_add, expectation_const]
  exact add_neg_cancel X.mean

theorem variance_le (X : BoundedTrial Ω B) : X.variance ≤ B * X.mean := by
  have hsq := X.law.expectation_mono_of_almostSure (f := fun x => X.value x ^ 2)
    (g := fun x => B * X.value x) (X.bounded.mono fun x h => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right h.2 h.1)
  rw [expectation_mul] at hsq
  change X.law.expectation (fun x => X.value x ^ 2) ≤ B * X.mean at hsq
  have expand : (fun x => X.centered x ^ 2) =
      fun x => X.value x ^ 2 + (-(2 * X.mean)) * X.value x + X.mean ^ 2 := by
    funext x
    dsimp only [centered]
    ring
  unfold variance
  rw [expand, expectation_add, expectation_add, expectation_mul, expectation_const]
  change X.law.expectation (fun x => X.value x ^ 2) + -(2 * X.mean) * X.mean + X.mean ^ 2 ≤ B * X.mean
  nlinarith only [hsq, sq_nonneg X.mean]

end BoundedTrial

/-- Sum of the means of the first `t` independent draws. -/
def totalMean (trials : ℕ → BoundedTrial Ω B) : ℕ → ℝ
  | 0 => 0
  | t + 1 => totalMean trials t + (trials t).mean

/-- Sum of the variances of the first `t` independent draws. -/
def totalVariance (trials : ℕ → BoundedTrial Ω B) : ℕ → ℝ
  | 0 => 0
  | t + 1 => totalVariance trials t + (trials t).variance

theorem totalMean_nonneg (trials : ℕ → BoundedTrial Ω B) (t : ℕ) : 0 ≤ totalMean trials t := by
  induction t with
  | zero => rfl
  | succ t ih => exact add_nonneg ih (trials t).mean_nonneg

theorem totalVariance_le (trials : ℕ → BoundedTrial Ω B) (t : ℕ) :
    totalVariance trials t ≤ B * totalMean trials t := by
  induction t with
  | zero => simp [totalVariance, totalMean]
  | succ t ih =>
    simp only [totalVariance, totalMean, mul_add]
    exact add_le_add ih (trials t).variance_le

/-- Draw the next independent term and add its centered value to the current sum. -/
def centeredSumStep (trials : ℕ → BoundedTrial Ω B) (n : ℕ) (current : ℝ) : RealFiniteProbability ℝ :=
  (trials n).law.map fun x => current + (trials n).centered x

/-- Law of the sum of independent draws after subtracting their total mean. -/
def centeredSumLaw (trials : ℕ → BoundedTrial Ω B) (t : ℕ) : RealFiniteProbability ℝ :=
  (point 0).evolve (centeredSumStep trials) t

theorem centeredSumStep_mean (trials : ℕ → BoundedTrial Ω B) (n : ℕ) (current sign : ℝ) :
    (centeredSumStep trials n current).expectation (fun next => sign * (next - current)) = 0 := by
  rw [centeredSumStep, expectation_map]
  have heq : (fun x => sign * (current + (trials n).centered x - current)) =
      fun x => sign * (trials n).centered x := by
    funext x
    ring
  rw [heq, expectation_mul, (trials n).expectation_centered, mul_zero]

theorem centeredSumStep_secondMoment (trials : ℕ → BoundedTrial Ω B) (n : ℕ) (current sign : ℝ) :
    (centeredSumStep trials n current).expectation (fun next => (sign * (next - current)) ^ 2) =
      sign ^ 2 * (trials n).variance := by
  rw [centeredSumStep, expectation_map]
  have heq : (fun x => (sign * (current + (trials n).centered x - current)) ^ 2) =
      fun x => sign ^ 2 * (trials n).centered x ^ 2 := by
    funext x
    ring
  rw [heq, expectation_mul, BoundedTrial.variance]

theorem centeredSumStep_bounded (trials : ℕ → BoundedTrial Ω B) (n : ℕ) (current sign : ℝ)
    (hsign : |sign| = 1) : (centeredSumStep trials n current).AlmostSure
      (fun next => |sign * (next - current)| ≤ B) := by
  unfold centeredSumStep
  apply almostSure_map
  refine (trials n).centered_bounded.mono ?_
  intro x h
  have heq : current + (trials n).centered x - current = (trials n).centered x := by ring
  simpa only [heq, abs_mul, hsign, one_mul] using h

/-- Zero total mean forces every draw, and hence their sum, to vanish almost surely. -/
theorem centeredSumLaw_zero_of_totalMean_zero (trials : ℕ → BoundedTrial Ω B) (t : ℕ)
    (hzero : totalMean trials t = 0) : (centeredSumLaw trials t).AlmostSure (fun s => s = 0) := by
  induction t with
  | zero => exact almostSure_point rfl
  | succ t ih =>
    have ht := totalMean_nonneg trials t
    have hn := (trials t).mean_nonneg
    have hnzero : (trials t).mean = 0 := by simp only [totalMean] at hzero; linarith
    have hprev : totalMean trials t = 0 := by simp only [totalMean] at hzero; linarith
    change ((centeredSumLaw trials t).bind (centeredSumStep trials t)).AlmostSure (fun s => s = 0)
    apply almostSure_bind
    intro row hrow hw
    have hcurrent := ih hprev row hrow hw
    unfold centeredSumStep
    apply almostSure_map
    have hdraw := (trials t).law.almostSure_zero_of_nonnegative_expectation_zero (trials t).value
      ((trials t).bounded.mono fun _ h => h.1) hnzero
    exact hdraw.mono fun x hx => by simp [BoundedTrial.centered, hx, hnzero, hcurrent]

end
end RealFiniteProbability
end WeakTotalColoring
