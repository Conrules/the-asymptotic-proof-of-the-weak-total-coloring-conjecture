import WeakTotalColoringMathlib.ConditionalExposure
import WeakTotalColoringMathlib.FiniteConditionalFibers

namespace WeakTotalColoring
namespace AdaptiveExposure

universe u

noncomputable section
open scoped Classical
open FiniteProbability

variable {n : ℕ} {domain : Fin n → Type u}

/-- A miss records only failure of the test. A hit records the whole coordinate. -/
def requestResponse {A : Type u} (test : A → Bool) (a : A) : Option A :=
  if test a then some a else none

def requestTranscript (prior : List (CoordinateAnswer domain)) (i : Fin n) (test : domain i → Bool)
    (reply : Option (domain i)) : List (CoordinateAnswer domain) :=
  ⟨i, observationFiber (requestResponse test) reply⟩ :: prior

theorem request_positive_almostSure (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (hPrior : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool) :
    (posterior trials prior hPrior).toReal.AlmostSure (fun ω =>
      TranscriptPositive trials (requestTranscript prior i test (requestResponse test (ω i)))) := by
  let base := posterior trials prior hPrior
  let observe (ω : Outcome domain) := requestResponse test (ω i)
  have h := (almostSure_toReal base _).mpr (base.observation_fiber_pos observe)
  refine h.mono fun ω hw => ?_
  exact ((independentTrials trials).condition_mass_pos_iff (transcriptEvent prior) (observationFiber observe
    (observe ω)) hPrior).mp hw

/-- The conditional law along a request (including a full reveal) recombines to the prior law. -/
theorem expectation_request_disintegration (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (hPrior : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool)
    (f : (reply : Option (domain i)) → TranscriptPositive trials (requestTranscript prior i test reply) →
      Outcome domain → ℝ) :
    let P := (posterior trials prior hPrior).toReal
    let observe (ω : Outcome domain) := requestResponse test (ω i)
    P.expectation (fun ω => if h : TranscriptPositive trials (requestTranscript prior i test (observe ω)) then
      (posterior trials (requestTranscript prior i test (observe ω)) h).toReal.expectation (f (observe ω) h)
      else 0) =
    P.expectation (fun ω => if h : TranscriptPositive trials (requestTranscript prior i test (observe ω)) then
      f (observe ω) h ω else 0) := by
  let P := independentTrials trials
  let base := posterior trials prior hPrior
  let observe (ω : Outcome domain) := requestResponse test (ω i)
  let g (reply : Option (domain i)) : Outcome domain → ℝ :=
    if h : TranscriptPositive trials (requestTranscript prior i test reply) then f reply h else fun _ => 0
  have hPos := request_positive_almostSure trials prior hPrior i test
  calc
    _ = base.toReal.expectation (fun ω => if h : 0 < base.mass (observationFiber observe (observe ω)) then
        (base.condition (observationFiber observe (observe ω)) h).toReal.expectation (g (observe ω)) else 0) := by
      apply base.toReal.expectation_congr_of_almostSure
      refine hPos.mono fun ω hω => ?_
      have hObserved : TranscriptPositive trials (requestTranscript prior i test (observe ω)) := hω
      have hFiber : 0 < base.mass (observationFiber observe (observe ω)) :=
        (P.condition_mass_pos_iff (transcriptEvent prior) (observationFiber observe (observe ω))
          hPrior).mpr hObserved
      change (if h : TranscriptPositive trials (requestTranscript prior i test (observe ω)) then
        (posterior trials (requestTranscript prior i test (observe ω)) h).toReal.expectation (f (observe ω) h)
        else 0) = _
      simp only [dif_pos hObserved, dif_pos hFiber, g]
      exact (expectation_toReal_condition_condition P (transcriptEvent prior)
        (observationFiber observe (observe ω)) hPrior hObserved (f (observe ω) hObserved)).symm
    _ = base.toReal.expectation (fun ω => g (observe ω) ω) := base.expectation_toReal_observation_fibers observe g
    _ = _ := by
      apply base.toReal.expectation_congr_of_almostSure
      exact hPos.mono fun ω hω => by simp only [g, observe, dif_pos hω]

theorem expectation_request_means (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (hPrior : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool)
    (X : Outcome domain → Rat) :
    let base := posterior trials prior hPrior
    let history (ω : Outcome domain) := requestTranscript prior i test (requestResponse test (ω i))
    base.toReal.expectation (fun ω => if h : TranscriptPositive trials (history ω) then
      ((posterior trials (history ω) h).expectation X : ℝ) else 0) = (base.expectation X : ℝ) := by
  let base := posterior trials prior hPrior
  let history (ω : Outcome domain) := requestTranscript prior i test (requestResponse test (ω i))
  have hCenter := expectation_request_disintegration trials prior hPrior i test (fun _ _ w => (X w : ℝ))
  simp only [expectation_toReal] at hCenter
  dsimp only
  rw [hCenter, ← expectation_toReal]
  apply base.toReal.expectation_congr_of_almostSure
  exact (request_positive_almostSure trials prior hPrior i test).mono fun ω hw => if_pos hw

/-- Real conditional moment bound for a request whose hit also reveals the whole input.
Taking the test identically true gives the full-reveal bound. -/
theorem request_mgf_le (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (hPrior : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool)
    (X : Outcome domain → Rat) (K : Rat) (hOsc : OscillatesBy X K)
    (lam : ℝ) (hLam : 0 ≤ lam) (hSmall : lam * (K : ℝ) < 1) :
    let base := posterior trials prior hPrior
    let query := fun ω : Outcome domain => test (ω i)
    let observed (ω : Outcome domain) := requestTranscript prior i test (requestResponse test (ω i))
    base.toReal.expectation (fun ω => if h : TranscriptPositive trials (observed ω) then
      Real.exp (lam * (((posterior trials (observed ω) h).expectation X : ℝ) - (base.expectation X : ℝ)))
      else 0) ≤ Real.exp
        (lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * ((K : ℝ) ^ 2 * (base.mass query : ℝ))) := by
  let base := posterior trials prior hPrior
  let P := base.toReal
  let history := requestTranscript prior i test
  let response (ω : Outcome domain) := requestResponse test (ω i)
  let query (ω : Outcome domain) := test (ω i)
  let μ := (base.expectation X : ℝ)
  let m (a : Option (domain i)) (ha : TranscriptPositive trials (history a)) :=
    ((posterior trials (history a) ha).expectation X : ℝ)
  let Y (ω : Outcome domain) := if h : TranscriptPositive trials (history (response ω)) then m (response ω) h else 0
  let W (ω : Outcome domain) := Y ω - μ
  let indicator (ω : Outcome domain) : ℝ := if query ω then 1 else 0
  let p := (base.mass query : ℝ)
  let k := (K : ℝ)
  have hPos : P.AlmostSure (fun ω => TranscriptPositive trials (history (response ω))) :=
    request_positive_almostSure trials prior hPrior i test
  have hMean : P.expectation Y = μ := expectation_request_means trials prior hPrior i test X
  have hZero : P.expectation W = 0 := by
    dsimp only [W]
    rw [RealFiniteProbability.expectation_sub_const, hMean, sub_self]
  have hSpan (a b : Option (domain i)) (ha : TranscriptPositive trials (history a))
      (hb : TranscriptPositive trials (history b)) : m a ha ≤ m b hb + k := by
    have hRat := (conditional_means_of_restrictions trials prior i
      (observationFiber (requestResponse test) a) (observationFiber (requestResponse test) b)
      X K (hOsc i) ha hb).1
    dsimp only [m, k]
    exact_mod_cast hRat
  have hCenters : P.AlmostSure (fun ω => P.AlmostSure (fun v => Y ω ≤ Y v + k)) :=
    hPos.mono fun ω hω => hPos.mono fun v hv => by
      simp only [Y, dif_pos hω, dif_pos hv]
      exact hSpan _ _ hω hv
  have hBound : P.AlmostSure (fun ω => |W ω| ≤ k) := by
    dsimp only [W]
    rw [← hMean]
    exact P.centered_abs_le_of_almostSure_span Y k hCenters
  have hIndicator : P.expectation indicator = p := expectation_toReal_indicator base query
  have hVar : P.expectation (fun ω => W ω ^ 2) ≤ k ^ 2 * p := by
    by_cases hMiss : TranscriptPositive trials (history none)
    · let miss := m none hMiss
      have hCompare : P.AlmostSure (fun ω => (Y ω - miss) ^ 2 ≤ k ^ 2 * indicator ω) := by
        refine hPos.mono fun ω hω => ?_
        by_cases hHit : query ω = true
        · have hUpper := hSpan (response ω) none hω hMiss
          have hLower := hSpan none (response ω) hMiss hω
          have hprod : 0 ≤ (k - (m (response ω) hω - miss)) * (k + (m (response ω) hω - miss)) :=
            mul_nonneg (by dsimp only [miss]; linarith only [hUpper])
              (by dsimp only [miss]; linarith only [hLower])
          simp only [Y, dif_pos hω, indicator, hHit, ↓reduceIte, mul_one]
          nlinarith only [hprod]
        · have hResponse : response ω = none := by simp [response, requestResponse, query, hHit]
          simp only [Y, hResponse, dif_pos hMiss, miss, sub_self, zero_pow (by decide : 2 ≠ 0),
            indicator, if_neg hHit, mul_zero, le_refl]
      have hExp := P.expectation_mono_of_almostSure hCompare
      rw [RealFiniteProbability.expectation_mul, hIndicator] at hExp
      dsimp only [W]
      rw [← hMean]
      exact (P.variance_le_shifted_sq Y miss).trans hExp
    · have hHit : P.AlmostSure (fun ω => query ω = true) := by
        refine hPos.mono fun ω hω => ?_
        by_contra hno
        have he : response ω = none := by simp [response, requestResponse, query, hno]
        exact hMiss (he ▸ hω)
      have hp : p = 1 := by
        rw [← hIndicator, ← RealFiniteProbability.expectation_const P 1]
        exact P.expectation_congr_of_almostSure (hHit.mono fun ω hw => by simp [indicator, hw])
      rw [hp, mul_one, ← RealFiniteProbability.expectation_const P (k ^ 2)]
      exact P.expectation_mono_of_almostSure (hBound.mono fun _ hw => sq_le_sq.mpr (hw.trans (le_abs_self k)))
  have hSmall' : lam * k < 1 := hSmall
  have hC : 0 ≤ lam ^ 2 / (2 * (1 - lam * k)) := div_nonneg (sq_nonneg _) (by linarith)
  have hMGF := (P.expectation_exp_le_of_centered W k lam hLam hSmall' hBound hZero).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVar hC))
  have hFn :
    P.expectation (fun ω => if h : TranscriptPositive trials (history (response ω)) then
      Real.exp (lam * (m (response ω) h - μ)) else 0) = P.expectation (fun ω => Real.exp (lam * W ω)) := by
    apply P.expectation_congr_of_almostSure
    exact hPos.mono fun ω hω => by simp only [W, Y, dif_pos hω]
  dsimp only
  change P.expectation (fun ω => if h : TranscriptPositive trials (history (response ω)) then
    Real.exp (lam * (m (response ω) h - μ)) else 0) ≤ _
  rw [hFn]
  exact hMGF

end
end AdaptiveExposure
end WeakTotalColoring
