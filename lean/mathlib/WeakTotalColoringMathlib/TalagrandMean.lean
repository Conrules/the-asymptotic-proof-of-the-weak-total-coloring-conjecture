import Mathlib.Analysis.Real.Sqrt
import WeakTotalColoringMathlib.FiniteMedian
import WeakTotalColoringMathlib.TalagrandMeanDeviation
import WeakTotalColoringMathlib.TalagrandMedian

namespace WeakTotalColoring.Talagrand

noncomputable section
open scoped Classical
open RealFiniteProbability

universe u

/-- Finite independent trials realize the certificate separation estimate. -/
theorem hasTailSeparation_independentTrials {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (X : Outcome domain → ℝ) (good : Outcome domain → Prop) {r d : ℝ}
    (observable : ObservableOn X good r d) (rpos : 0 < r) (dpos : 0 < d) :
    HasTailSeparation (independentTrials trials) X good (r * d) := by
  refine hasTailSeparation_of_certificate_moments _ X good observable rpos dpos ?_
  intro s t _ _ hmass
  obtain ⟨near, support, moment⟩ := exists_low_cost_kernel trials
    (fun y => good y ∧ X y ≤ s - t) hmass
  exact ⟨near, support, (le_div_iff₀' hmass).mp moment⟩

private theorem mass_mono_event {Ω : Type u} (P : RealFiniteProbability Ω)
    {A B : Ω → Prop} (imp : ∀ x, A x → B x) : P.mass A ≤ P.mass B := by
  unfold RealFiniteProbability.mass
  apply P.expectation_mono_of_almostSure
  intro row _ _
  by_cases h : A row.1
  · simp [h, imp row.1 h]
  · by_cases hb : B row.1 <;> simp [h, hb]

/-- The median tail gives the same concentration around the mean once the
absolute deviation around the median has been averaged. -/
theorem mean_tail_of_median_bound {Ω : Type u} (P : RealFiniteProbability Ω)
    (X : Ω → ℝ) (good : Ω → Prop) {b m θ B t : ℝ}
    (bpos : 0 < b) (nonneg : ∀ x, 0 ≤ X x) (mNonneg : 0 ≤ m)
    (upper : ∀ x, X x ≤ B) (median : IsMedian P X m)
    (exception : P.mass (fun x => ¬ good x) ≤ θ)
    (separation : HasTailSeparation P X good b)
    (average : P.expectation (fun x => |X x - m|) ≤
      5 * (8 * b + Real.sqrt (8 * b * m)) + 3 * θ * B)
    (large : 96 * Real.sqrt (b * P.expectation X) + 128 * b + 8 * θ * B < t) :
    P.mass (fun x => t < |X x - P.expectation X|) ≤
      4 * Real.exp (-(t ^ 2 / (8 * b * (4 * P.expectation X + t)))) + 4 * θ := by
  let E := P.expectation X
  have E0 : 0 ≤ E := P.expectation_nonneg X (fun row _ _ => nonneg row.1)
  have mBound : m ≤ 2 * E := median_le_twice_expectation P X m median nonneg mNonneg
  have B0 : 0 ≤ B := by
    obtain ⟨row, _, _⟩ := exists_finite_median P X
    exact (nonneg row.1).trans (upper row.1)
  have θ0 : 0 ≤ θ := (P.mass_nonneg _).trans exception
  have sBound : Real.sqrt (8 * b * m) ≤ 4 * Real.sqrt (b * E) := by
    have h1 := Real.sq_sqrt (show 0 ≤ 8 * b * m by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ b * E by positivity)
    have h3 := mul_le_mul_of_nonneg_left mBound (show 0 ≤ 8 * b by positivity)
    have hr := Real.sqrt_nonneg (8 * b * m)
    have hs := Real.sqrt_nonneg (b * E)
    nlinarith [sq_nonneg (Real.sqrt (8 * b * m) - 4 * Real.sqrt (b * E))]
  have gap : |E - m| ≤ t / 2 := by
    have bound := (mean_median_gap_le_abs_mean P X m).trans average
    change |E - m| ≤ _ at bound
    change 96 * Real.sqrt (b * E) + 128 * b + 8 * θ * B < t at large
    linarith [Real.sqrt_nonneg (b * E), mul_nonneg θ0 B0]
  have tpos : 0 < t := by
    change 96 * Real.sqrt (b * E) + 128 * b + 8 * θ * B < t at large
    linarith [Real.sqrt_nonneg (b * E), mul_nonneg θ0 B0]
  have events : P.mass (fun x => t < |X x - E|) ≤ P.mass (fun x => t / 2 < |X x - m|) := by
    apply mass_mono_event
    intro x hx
    have triangle := abs_sub_le (X x) m E
    rw [abs_sub_comm m E] at triangle
    linarith
  have tHalf : 0 < t / 2 := by linarith
  have medianTail := median_tail_of_separation P X good bpos (fun row _ _ => nonneg row.1)
    mNonneg tHalf exception median.below median.above separation
  have exponent : t ^ 2 / (8 * b * (4 * E + t)) ≤ (t / 2) ^ 2 / (4 * b * (m + t / 2)) := by
    have small : 0 < 4 * b * (m + t / 2) := by positivity
    have big : 0 < 8 * b * (4 * E + t) := by positivity
    have denom : 4 * (4 * b * (m + t / 2)) ≤ 8 * b * (4 * E + t) := by
      have scaled := mul_le_mul_of_nonneg_left mBound (show 0 ≤ 16 * b by positivity)
      linarith
    have ident : (t / 2) ^ 2 / (4 * b * (m + t / 2)) =
        t ^ 2 / (4 * (4 * b * (m + t / 2))) := by
      have numerator : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
      rw [numerator, div_div]
    rw [ident]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) denom
  have expBound := Real.exp_le_exp.mpr (neg_le_neg exponent)
  have chain := events.trans medianTail
  linarith

/-- Delcourt–Postle's linear Talagrand inequality for finitely supported
independent trials and positive certificate parameters. The cutoff and
tail constants are those of Theorem 4.4. -/
theorem finite_linear_talagrand {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (X : Outcome domain → ℝ) (good : Outcome domain → Prop) {r d θ B t : ℝ}
    (observable : ObservableOn X good r d) (rpos : 0 < r) (dpos : 0 < d)
    (nonneg : ∀ x, 0 ≤ X x) (upper : ∀ x, X x ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 96 * Real.sqrt (r * d * (independentTrials trials).expectation X) +
      128 * (r * d) + 8 * θ * B < t) :
    (independentTrials trials).mass (fun x => t < |X x - (independentTrials trials).expectation X|) ≤
      4 * Real.exp (-(t ^ 2 / (8 * (r * d) * (4 * (independentTrials trials).expectation X + t)))) +
        4 * θ := by
  let P := independentTrials trials
  let b := r * d
  have bpos : 0 < b := mul_pos rpos dpos
  obtain ⟨row, _, median⟩ := exists_finite_median P X
  let m := X row.1
  have m0 : 0 ≤ m := nonneg row.1
  have mB : m ≤ B := upper row.1
  let u := 8 * b + Real.sqrt (8 * b * m)
  have sqrt_nonneg := Real.sqrt_nonneg (8 * b * m)
  have sqrt_square := Real.sq_sqrt (show 0 ≤ 8 * b * m by positivity)
  have u0 : 0 < u := by dsimp [u]; linarith
  have base : 8 * b ≤ u := by dsimp [u]; linarith
  have square : 8 * b * m ≤ u ^ 2 := by
    dsimp [u]
    nlinarith [mul_nonneg bpos.le sqrt_nonneg]
  have separation := hasTailSeparation_independentTrials trials X good observable rpos dpos
  have nonnegAs : P.AlmostSure (fun x => 0 ≤ X x) := fun entry _ _ => nonneg entry.1
  have absoluteUpper : P.AlmostSure (fun x => |X x - m| ≤ B) := by
    intro entry _ _
    exact abs_le.mpr ⟨by linarith [nonneg entry.1], by linarith [upper entry.1]⟩
  have θ0 := (P.mass_nonneg (fun x => ¬ good x)).trans exception
  have average := expectation_le_of_talagrand_deviation_tail P (fun x => |X x - m|)
    B b m u θ bpos m0 u0 θ0 base square (fun _ _ _ => abs_nonneg _) absoluteUpper
    (fun _ positive => median_tail_of_separation P X good bpos nonnegAs m0 positive exception
      median.below median.above separation)
  exact mean_tail_of_median_bound P X good bpos nonneg m0 upper median exception separation average large

/-- An upper tail above a given bound on the mean. -/
theorem finite_linear_talagrand_upper {n : Nat} {domain : Fin n → Type u}
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (X : Outcome domain → ℝ) (good : Outcome domain → Prop) {r d θ B M t : ℝ}
    (observable : ObservableOn X good r d) (rpos : 0 < r) (dpos : 0 < d)
    (nonneg : ∀ x, 0 ≤ X x) (upper : ∀ x, X x ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (meanLe : (independentTrials trials).expectation X ≤ M)
    (large : 96 * Real.sqrt (r * d * M) + 128 * (r * d) + 8 * θ * B < t) :
    (independentTrials trials).mass (fun x => M + t < X x) ≤
      4 * Real.exp (-(t ^ 2 / (8 * (r * d) * (4 * M + t)))) + 4 * θ := by
  let P := independentTrials trials
  let b := r * d
  let E := P.expectation X
  have bpos : 0 < b := mul_pos rpos dpos
  have E0 : 0 ≤ E := P.expectation_nonneg X (fun row _ _ => nonneg row.1)
  have M0 : 0 ≤ M := E0.trans meanLe
  have θ0 : 0 ≤ θ := (P.mass_nonneg _).trans exception
  have B0 : 0 ≤ B := by
    obtain ⟨row, _, _⟩ := exists_finite_median P X
    exact (nonneg row.1).trans (upper row.1)
  have smaller : 96 * Real.sqrt (b * E) + 128 * b + 8 * θ * B < t := by
    have sqLe := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left meanLe bpos.le)
    change 96 * Real.sqrt (b * M) + 128 * b + 8 * θ * B < t at large
    linarith
  have tpos : 0 < t := by
    change 96 * Real.sqrt (b * M) + 128 * b + 8 * θ * B < t at large
    linarith [Real.sqrt_nonneg (b * M), mul_nonneg θ0 B0]
  have bound := finite_linear_talagrand trials X good observable rpos dpos nonneg upper exception smaller
  have included : P.mass (fun x => M + t < X x) ≤ P.mass (fun x => t < |X x - E|) := by
    apply mass_mono_event
    intro x hx
    linarith [le_abs_self (X x - E)]
  have rate : t ^ 2 / (8 * b * (4 * M + t)) ≤ t ^ 2 / (8 * b * (4 * E + t)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
    gcongr
  change P.mass (fun x => t < |X x - E|) ≤
    4 * Real.exp (-(t ^ 2 / (8 * b * (4 * E + t)))) + 4 * θ at bound
  change P.mass (fun x => M + t < X x) ≤
    4 * Real.exp (-(t ^ 2 / (8 * b * (4 * M + t)))) + 4 * θ
  linarith [included.trans bound, Real.exp_le_exp.mpr (neg_le_neg rate)]

end
end WeakTotalColoring.Talagrand
