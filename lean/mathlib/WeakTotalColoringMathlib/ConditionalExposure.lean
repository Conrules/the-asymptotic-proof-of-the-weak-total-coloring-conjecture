import WeakTotalColoring.AdaptiveExposure
import WeakTotalColoringMathlib.ExponentialFreedman
import WeakTotalColoringMathlib.FiniteRanges
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring
namespace AdaptiveExposure

universe u

noncomputable section
open FiniteProbability

variable {n : ℕ} {domain : Fin n → Type u}

abbrev Outcome (domain : Fin n → Type u) := (i : Fin n) → domain i

abbrev Trials (domain : Fin n → Type u) := (i : Fin n) → FiniteProbability (domain i)

abbrev TranscriptPositive (trials : Trials domain) (prior : List (CoordinateAnswer domain)) : Prop :=
  0 < (independentTrials trials).mass (transcriptEvent prior)

def posterior (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (h : TranscriptPositive trials prior) : FiniteProbability (Outcome domain) :=
  (independentTrials trials).condition (transcriptEvent prior) h

theorem nil_transcript_positive (trials : Trials domain) : TranscriptPositive trials [] := by
  change 0 < (independentTrials trials).mass (fun _ => true)
  simp

@[simp] theorem posterior_nil (trials : Trials domain) (h : TranscriptPositive trials []) :
    posterior trials [] h = independentTrials trials := by
  have extSupport {P Q : FiniteProbability (Outcome domain)} (he : P.support = Q.support) : P = Q := by
    cases P
    cases Q
    cases he
    rfl
  apply extSupport
  change (((independentTrials trials).condition (fun _ => true) h).support) = _
  simp [FiniteProbability.condition]

/-- Each coordinate can move the statistic by at most `K`. -/
def OscillatesBy (X : Outcome domain → Rat) (K : Rat) : Prop :=
  ∀ i (a b : Outcome domain), (∀ j, j ≠ i → a j = b j) → X a ≤ X b + K

/-- The conditional exponential bound for a binary request. Its variance proxy is weighted
by the conditional hit probability. -/
theorem binary_query_mgf_le (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (i : Fin n) (test : domain i → Bool) (X : Outcome domain → Rat) (K : Rat) (hK : 0 ≤ K)
    (hOsc : OscillatesBy X K) (hPrior : TranscriptPositive trials prior)
    (hHit : TranscriptPositive trials (⟨i, test⟩ :: prior))
    (hMiss : TranscriptPositive trials (⟨i, fun x => !test x⟩ :: prior))
    (lam : ℝ) (hLam : 0 ≤ lam) (hSmall : lam * (K : ℝ) < 1) :
    let before := (posterior trials prior hPrior).expectation X
    let hit := (posterior trials (⟨i, test⟩ :: prior) hHit).expectation X
    let miss := (posterior trials (⟨i, fun x => !test x⟩ :: prior) hMiss).expectation X
    let p := (posterior trials prior hPrior).mass (fun ω => test (ω i))
    (p : ℝ) * Real.exp (lam * ((hit : ℝ) - (before : ℝ))) +
        (1 - (p : ℝ)) * Real.exp (lam * ((miss : ℝ) - (before : ℝ))) ≤
      Real.exp (lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * ((K : ℝ) ^ 2 * (p : ℝ))) := by
  let base := posterior trials prior hPrior
  let before := base.expectation X
  let hit := (posterior trials (⟨i, test⟩ :: prior) hHit).expectation X
  let miss := (posterior trials (⟨i, fun x => !test x⟩ :: prior) hMiss).expectation X
  let query : Outcome domain → Bool := fun ω => test (ω i)
  let p := base.mass query
  let B := bernoulli p (base.mass_nonneg query) (base.mass_le_one query)
  let after : Bool → Rat := fun ans => if ans then hit else miss
  let Y : Bool → ℝ := fun ans => (after ans : ℝ)
  let W : Bool → ℝ := fun ans => Y ans - (before : ℝ)
  have hLocal := adaptive_binary_query_variance_le trials prior i test X K hK (hOsc i) hPrior hHit hMiss
  have hCenterRat : B.expectation after = before := hLocal.1
  have hCenter : B.toReal.expectation Y = (before : ℝ) := by
    dsimp only [Y]
    rw [expectation_toReal, hCenterRat]
  have hZero : B.toReal.expectation W = 0 := by
    dsimp only [W]
    rw [RealFiniteProbability.expectation_sub_const, hCenter, sub_self]
  have hSpan := conditional_means_of_query trials prior i test X K (hOsc i) hHit hMiss
  have hSpanRat (a b : Bool) : after a ≤ after b + K := by
    cases a <;> cases b <;> simp only [after, Bool.false_eq_true, ↓reduceIte]
    · linarith only [hK]
    · exact hSpan.2
    · exact hSpan.1
    · linarith only [hK]
  have hSpanReal (a b : Bool) : Y a ≤ Y b + (K : ℝ) := by
    dsimp only [Y]; exact_mod_cast hSpanRat a b
  have hAbs : B.toReal.AlmostSure (fun ans => |W ans| ≤ K) := by
    intro row _ _
    dsimp only [W]
    rw [← hCenter]
    exact RealFiniteProbability.centered_abs_le_of_span B.toReal Y K hSpanReal row.1
  have hVarRat : B.expectation (fun ans => (after ans - before) * (after ans - before)) ≤ p * (K * K) := hLocal.2
  have hVar : B.toReal.expectation (fun ans => W ans ^ 2) ≤ (K : ℝ) ^ 2 * (p : ℝ) := by
    have hF : (fun ans => W ans ^ 2) = fun ans => (((after ans - before) * (after ans - before) : Rat) : ℝ) := by
      funext ans
      simp [W, Y, pow_two, Rat.cast_sub, Rat.cast_mul]
    rw [hF, expectation_toReal, pow_two, mul_comm]
    exact_mod_cast hVarRat
  have hm := B.toReal.expectation_exp_le_of_centered W K lam hLam hSmall hAbs hZero
  have hC : 0 ≤ lam ^ 2 / (2 * (1 - lam * (K : ℝ))) := div_nonneg (sq_nonneg _) (by linarith)
  have hFinal := hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVar hC))
  rw [expectation_toReal_bernoulli] at hFinal
  exact hFinal

end
end AdaptiveExposure
end WeakTotalColoring
