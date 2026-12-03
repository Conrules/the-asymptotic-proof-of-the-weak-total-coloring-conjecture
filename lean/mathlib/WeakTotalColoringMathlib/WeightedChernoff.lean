import WeakTotalColoringMathlib.ExponentialFreedman
import WeakTotalColoringMathlib.RealWeightedSums

namespace WeakTotalColoring
namespace RealFiniteProbability

universe u

noncomputable section

variable {Ω : Type u} {B : ℝ}

private theorem centeredSum_one_sided_tail (trials : ℕ → BoundedTrial Ω B) (t : ℕ)
    (hB : 0 < B) (hMean : 0 < totalMean trials t) {z : ℝ} (hz : 0 < z)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    (centeredSumLaw trials t).mass (fun s => z ≤ sign * s) ≤
      Real.exp (-(z ^ 2) / (2 * (B * totalMean trials t + B * z))) := by
  have hsignAbs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsignSq : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  let score := fun (_ : ℕ) (s : ℝ) => sign * s
  let used := fun n (_ : ℝ) => totalVariance trials n
  have hstart : (point (0 : ℝ)).AlmostSure (fun s => score 0 s = 0 ∧ used 0 s = 0) :=
    almostSure_point (by simp [score, used, totalVariance])
  have hsteps : ∀ n < t, (centeredSumLaw trials n).AlmostSure
      (CenteredVarianceStep (centeredSumStep trials) score used B n) := by
    intro n _ row _ _
    have hinc : increment score n row.1 = fun next => sign * (next - row.1) := by
      funext next
      dsimp only [increment, score]
      ring
    constructor
    · rw [hinc]
      exact centeredSumStep_mean trials n row.1 sign
    · rw [hinc]
      exact centeredSumStep_bounded trials n row.1 sign hsignAbs
    · intro next _ _
      change totalVariance trials (n + 1) = totalVariance trials n +
        (centeredSumStep trials n row.1).expectation (fun s => increment score n row.1 s ^ 2)
      rw [hinc, centeredSumStep_secondMoment, hsignSq, one_mul]
      rfl
  have hvariance : (centeredSumLaw trials t).AlmostSure (fun s => used t s ≤ B * totalMean trials t) :=
    fun _ _ _ => totalVariance_le trials t
  exact (point (0 : ℝ)).finite_freedman_of_variance_bound (centeredSumStep trials) score used t
    hB (mul_pos hB hMean) hz hstart hsteps hvariance

/-- The positive-mean bound in Lemma 3.5 for independent finite real draws. -/
theorem finite_weighted_chernoff (trials : ℕ → BoundedTrial Ω B) (t : ℕ)
    (hB : 0 < B) (hMean : 0 < totalMean trials t) {z : ℝ} (hz : 0 < z) :
    (centeredSumLaw trials t).mass (fun s => z ≤ |s|) ≤
      2 * Real.exp (-(z ^ 2) / (2 * (B * totalMean trials t + B * z))) := by
  let bound := Real.exp (-(z ^ 2) / (2 * (B * totalMean trials t + B * z)))
  have hUpper : (centeredSumLaw trials t).mass (fun s => z ≤ s) ≤ bound := by
    simpa [bound] using centeredSum_one_sided_tail trials t hB hMean hz 1 (Or.inl rfl)
  have hLower : (centeredSumLaw trials t).mass (fun s => z ≤ -s) ≤ bound := by
    simpa [bound] using centeredSum_one_sided_tail trials t hB hMean hz (-1) (Or.inr rfl)
  have hevent : (fun s : ℝ => z ≤ |s|) = fun s => z ≤ s ∨ z ≤ -s := by
    funext s
    exact propext le_abs
  rw [hevent]
  calc
    _ ≤ (centeredSumLaw trials t).mass (fun s => z ≤ s) + (centeredSumLaw trials t).mass (fun s => z ≤ -s) :=
      (centeredSumLaw trials t).mass_or_le _ _
    _ ≤ bound + bound := add_le_add hUpper hLower
    _ = _ := by dsimp [bound]; ring

end
end RealFiniteProbability
end WeakTotalColoring
