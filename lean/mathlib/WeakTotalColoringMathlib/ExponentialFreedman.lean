import Mathlib.Analysis.Complex.Exponential
import WeakTotalColoringMathlib.RealFiniteProbability

namespace WeakTotalColoring
namespace RealFiniteProbability

universe u

noncomputable section
open scoped BigOperators

variable {Ω : Type u}

/-- A second-order exponential bound, uniform on `|x| ≤ a < 1`. -/
theorem exp_le_quadratic_of_abs_le {x a : ℝ} (hx : |x| ≤ a) (ha : a < 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - a)) := by
  have hTaylor := Real.exp_bound (x := x) (n := 3) (hx.trans ha.le) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hTaylor
  have hrem := (abs_le.mp hTaylor).2
  have hc : ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ 1 / 2 := by norm_num
  have hhalf := mul_le_mul_of_nonneg_left hc (pow_nonneg (abs_nonneg x) 3)
  have hcube : |x| ^ 3 ≤ a * x ^ 2 := by
    rw [pow_succ, sq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (sq_nonneg x)
  have hden : 0 < (2 : ℝ) * (1 - a) := mul_pos (by norm_num) (sub_pos.mpr ha)
  have hcoef : (1 + a) / 2 ≤ 1 / (2 * (1 - a)) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [sq_nonneg a]
  calc
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 / 2 := by linarith only [hrem, hhalf]
    _ ≤ 1 + x + (1 + a) / 2 * x ^ 2 := by nlinarith only [hcube]
    _ ≤ 1 + x + x ^ 2 / (2 * (1 - a)) := by
      have hh := mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)
      exact add_le_add (le_refl _) (by simpa only [one_div, inv_mul_eq_div] using hh)

/-- The one-step conditional exponential moment bound used in Freedman's inequality. -/
theorem expectation_exp_le_of_centered (P : RealFiniteProbability Ω) (X : Ω → ℝ) (K lam : ℝ)
    (hLam : 0 ≤ lam) (hLamK : lam * K < 1) (hBound : P.AlmostSure (fun ω => |X ω| ≤ K))
    (hCenter : P.expectation X = 0) :
    P.expectation (fun ω => Real.exp (lam * X ω)) ≤
      Real.exp (lam ^ 2 / (2 * (1 - lam * K)) * P.expectation (fun ω => X ω ^ 2)) := by
  let c := lam ^ 2 / (2 * (1 - lam * K))
  have hpoint : P.AlmostSure (fun ω => Real.exp (lam * X ω) ≤ 1 + lam * X ω + c * X ω ^ 2) := by
    refine hBound.mono ?_
    intro ω hω
    have hx : |lam * X ω| ≤ lam * K := by
      rw [abs_mul, abs_of_nonneg hLam]
      exact mul_le_mul_of_nonneg_left hω hLam
    convert exp_le_quadratic_of_abs_le hx hLamK using 1
    dsimp [c]
    ring
  have h := P.expectation_mono_of_almostSure hpoint
  rw [expectation_add, expectation_add, expectation_const, expectation_mul, expectation_mul,
    hCenter, mul_zero, add_zero] at h
  exact h.trans (by simpa only [add_comm] using Real.add_one_le_exp (c * P.expectation (fun ω => X ω ^ 2)))

def increment (score : ℕ → Ω → ℝ) (n : ℕ) (current next : Ω) : ℝ :=
  score (n + 1) next - score n current

def conditionalSecondMoment (step : ℕ → Ω → RealFiniteProbability Ω) (score : ℕ → Ω → ℝ)
    (n : ℕ) (current : Ω) : ℝ :=
  (step n current).expectation fun next => increment score n current next ^ 2

/-- Conditional centering, almost sure increment bound, and predictable variance bookkeeping. -/
structure CenteredVarianceStep (step : ℕ → Ω → RealFiniteProbability Ω)
    (score usedVariance : ℕ → Ω → ℝ) (K : ℝ) (n : ℕ) (current : Ω) : Prop where
  centered : (step n current).expectation (increment score n current) = 0
  bounded : (step n current).AlmostSure (fun next => |increment score n current next| ≤ K)
  update : (step n current).AlmostSure (fun next =>
    usedVariance (n + 1) next = usedVariance n current + conditionalSecondMoment step score n current)

/-- The exponential-supermartingale estimate with an arbitrary admissible parameter `lam`. -/
theorem finite_freedman_with_parameter (initial : RealFiniteProbability Ω)
    (step : ℕ → Ω → RealFiniteProbability Ω) (score usedVariance : ℕ → Ω → ℝ)
    (t : ℕ) (K V z lam : ℝ) (hLam : 0 ≤ lam) (hLamK : lam * K < 1)
    (hinit : initial.AlmostSure (fun ω => score 0 ω = 0 ∧ usedVariance 0 ω = 0))
    (hstep : ∀ n < t, (initial.evolve step n).AlmostSure (CenteredVarianceStep step score usedVariance K n)) :
    (initial.evolve step t).mass (fun ω => z ≤ score t ω ∧ usedVariance t ω ≤ V) ≤
      Real.exp (lam ^ 2 / (2 * (1 - lam * K)) * V - lam * z) := by
  let c := lam ^ 2 / (2 * (1 - lam * K))
  have hc : 0 ≤ c := div_nonneg (sq_nonneg lam) (by linarith)
  let potential := fun n ω => Real.exp (lam * score n ω - c * usedVariance n ω)
  have hsuper : ∀ n < t, (initial.evolve step n).AlmostSure
      (fun ω => (step n ω).expectation (potential (n + 1)) ≤ potential n ω) := by
    intro n hn row hrow hw
    let current := row.1
    let law := step n current
    let X := increment score n current
    let variance := conditionalSecondMoment step score n current
    have hlocal := hstep n hn row hrow hw
    have hfactor : law.AlmostSure (fun next => potential (n + 1) next =
        (potential n current * Real.exp (-(c * variance))) * Real.exp (lam * X next)) := by
      refine hlocal.update.mono ?_
      intro next hnext
      change Real.exp (lam * score (n + 1) next - c * usedVariance (n + 1) next) =
        (Real.exp (lam * score n current - c * usedVariance n current) * Real.exp (-(c * variance))) *
          Real.exp (lam * X next)
      rw [hnext, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [X, increment, variance, current]
      ring
    change law.expectation (potential (n + 1)) ≤ potential n current
    rw [law.expectation_congr_of_almostSure hfactor, expectation_mul]
    have hmoment : law.expectation (fun next => Real.exp (lam * X next)) ≤ Real.exp (c * variance) :=
      law.expectation_exp_le_of_centered X K lam hLam hLamK hlocal.bounded hlocal.centered
    calc
      _ ≤ (potential n current * Real.exp (-(c * variance))) * Real.exp (c * variance) :=
        mul_le_mul_of_nonneg_left hmoment (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = potential n current := by rw [mul_assoc, ← Real.exp_add]; simp
  have hzero : initial.expectation (potential 0) = 1 := by
    rw [initial.expectation_congr_of_almostSure (g := fun _ => 1) (hinit.mono fun ω h => by simp [potential, h.1, h.2]),
      expectation_const]
  have hmean := initial.expectation_final_le_initial step potential t hsuper
  rw [hzero] at hmean
  let cutoff := Real.exp (lam * z - c * V)
  have hcutoff : 0 < cutoff := Real.exp_pos _
  have hmass := (initial.evolve step t).mass_le_expectation_div
    (fun ω => z ≤ score t ω ∧ usedVariance t ω ≤ V) (potential t) cutoff hcutoff
    (fun _ _ _ => Real.exp_nonneg _) (fun row _ _ he => by
      apply Real.exp_le_exp.mpr
      have hz := mul_le_mul_of_nonneg_left he.1 hLam
      have hV := mul_le_mul_of_nonneg_left he.2 hc
      linarith)
  calc
    _ ≤ (initial.evolve step t).expectation (potential t) / cutoff := hmass
    _ ≤ 1 / cutoff := div_le_div_of_nonneg_right hmean hcutoff.le
    _ = Real.exp (c * V - lam * z) := by
      dsimp only [cutoff]
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring

/-- The exponential parameter giving the standard Freedman exponent. -/
theorem exists_freedman_parameter {K V z : ℝ} (hK : 0 < K) (hV : 0 < V) (hz : 0 < z) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * K < 1 ∧
      lam ^ 2 / (2 * (1 - lam * K)) * V - lam * z = -(z ^ 2) / (2 * (V + K * z)) := by
  have hden : 0 < V + K * z := add_pos hV (mul_pos hK hz)
  let lam := z / (V + K * z)
  have hLam : 0 ≤ lam := div_nonneg hz.le hden.le
  have hLammul : lam * K = z * K / (V + K * z) := by dsimp only [lam]; ring
  have hLamK : lam * K < 1 := by
    rw [hLammul]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hparameter : 1 - lam * K = V / (V + K * z) := by
    rw [hLammul]
    field_simp [ne_of_gt hden]; ring
  have hscalar : lam ^ 2 / (2 * (1 - lam * K)) * V - lam * z = -(z ^ 2) / (2 * (V + K * z)) := by
    rw [hparameter]
    dsimp only [lam]
    field_simp [ne_of_gt hden, ne_of_gt hV]; ring
  exact ⟨lam, hLam, hLamK, hscalar⟩

/-- The numerical bound in Lemma 3.4 for finite real probability laws and transition processes. -/
theorem finite_freedman (initial : RealFiniteProbability Ω)
    (step : ℕ → Ω → RealFiniteProbability Ω) (score usedVariance : ℕ → Ω → ℝ)
    (t : ℕ) {K V z : ℝ} (hK : 0 < K) (hV : 0 < V) (hz : 0 < z)
    (hinit : initial.AlmostSure (fun ω => score 0 ω = 0 ∧ usedVariance 0 ω = 0))
    (hstep : ∀ n < t, (initial.evolve step n).AlmostSure (CenteredVarianceStep step score usedVariance K n)) :
    (initial.evolve step t).mass (fun ω => z ≤ score t ω ∧ usedVariance t ω ≤ V) ≤
      Real.exp (-(z ^ 2) / (2 * (V + K * z))) := by
  obtain ⟨lam, hLam, hLamK, hscalar⟩ := exists_freedman_parameter hK hV hz
  simpa only [hscalar] using initial.finite_freedman_with_parameter step score usedVariance t K V z lam
    hLam hLamK hinit hstep

/-- Lemma 3.4's terminal-event form, under an almost sure variance bound on the finite process. -/
theorem finite_freedman_of_variance_bound (initial : RealFiniteProbability Ω)
    (step : ℕ → Ω → RealFiniteProbability Ω) (score usedVariance : ℕ → Ω → ℝ)
    (t : ℕ) {K V z : ℝ} (hK : 0 < K) (hV : 0 < V) (hz : 0 < z)
    (hinit : initial.AlmostSure (fun ω => score 0 ω = 0 ∧ usedVariance 0 ω = 0))
    (hstep : ∀ n < t, (initial.evolve step n).AlmostSure (CenteredVarianceStep step score usedVariance K n))
    (hvariance : (initial.evolve step t).AlmostSure (fun ω => usedVariance t ω ≤ V)) :
    (initial.evolve step t).mass (fun ω => z ≤ score t ω) ≤ Real.exp (-(z ^ 2) / (2 * (V + K * z))) := by
  have hevent : (initial.evolve step t).mass (fun ω => z ≤ score t ω) =
      (initial.evolve step t).mass (fun ω => z ≤ score t ω ∧ usedVariance t ω ≤ V) := by
    unfold mass
    apply (initial.evolve step t).expectation_congr_of_almostSure
    exact hvariance.mono (fun ω h => by simp [h])
  rw [hevent]
  exact initial.finite_freedman step score usedVariance t hK hV hz hinit hstep

end
end RealFiniteProbability
end WeakTotalColoring
