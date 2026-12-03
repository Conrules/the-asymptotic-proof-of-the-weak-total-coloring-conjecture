import WeakTotalColoringMathlib.ConditionalRequest

namespace WeakTotalColoring
namespace AdaptiveExposure

universe u

noncomputable section
open scoped Classical
open FiniteProbability

variable {n : ℕ} {domain : Fin n → Type u}

/-- An exposure plan on a finite law. An ask records a binary test. A request reveals the
entire coordinate on a hit. A request with the test always true is a full reveal. -/
inductive QueryPlan (trials : Trials domain) : List (CoordinateAnswer domain) → Type u where
  | stop {prior} (positive : TranscriptPositive trials prior) : QueryPlan trials prior
  | ask {prior} (positive : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool)
    (hit : QueryPlan trials (⟨i, test⟩ :: prior))
    (miss : QueryPlan trials (⟨i, fun x => !test x⟩ :: prior)) : QueryPlan trials prior
  | request {prior} (positive : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool)
    (next : (reply : Option (domain i)) → TranscriptPositive trials (requestTranscript prior i test reply) →
      QueryPlan trials (requestTranscript prior i test reply)) : QueryPlan trials prior

namespace QueryPlan

variable {trials : Trials domain} {prior : List (CoordinateAnswer domain)}

/-- Reveal the complete coordinate and choose a continuation based on its observed value. -/
def fullReveal (pos : TranscriptPositive trials prior) (i : Fin n)
    (next : (a : domain i) → TranscriptPositive trials (requestTranscript prior i (fun _ => true) (some a)) →
      QueryPlan trials (requestTranscript prior i (fun _ => true) (some a))) : QueryPlan trials prior :=
  .request pos i (fun _ => true) fun reply h =>
    match reply with
    | none => .stop h
    | some a => next a h

theorem positive : (plan : QueryPlan trials prior) → TranscriptPositive trials prior
  | .stop pos => pos
  | .ask pos _ _ _ _ => pos
  | .request pos _ _ _ => pos

def law (plan : QueryPlan trials prior) : FiniteProbability (Outcome domain) :=
  posterior trials prior plan.positive

def terminalMean (X : Outcome domain → Rat) :
    {prior : List (CoordinateAnswer domain)} → QueryPlan trials prior → Outcome domain → Rat
  | prior, .stop pos, _ => (posterior trials prior pos).expectation X
  | _, .ask _ i test hit miss, ω => if test (ω i) then terminalMean X hit ω else terminalMean X miss ω
  | prior, .request pos i test next, ω =>
    let reply := requestResponse test (ω i)
    if h : TranscriptPositive trials (requestTranscript prior i test reply) then terminalMean X (next reply h) ω
    else (posterior trials prior pos).expectation X

/-- The conditional law after all queries on the path determined by the outcome. -/
def leafLaw : {prior : List (CoordinateAnswer domain)} → QueryPlan trials prior → Outcome domain →
    FiniteProbability (Outcome domain)
  | prior, .stop pos, _ => posterior trials prior pos
  | _, .ask _ i test hit miss, ω => if test (ω i) then leafLaw hit ω else leafLaw miss ω
  | prior, .request pos i test next, ω =>
    let reply := requestResponse test (ω i)
    if h : TranscriptPositive trials (requestTranscript prior i test reply) then leafLaw (next reply h) ω
    else posterior trials prior pos

/-- The restrictions accumulated on the path, newest first. -/
def terminalTranscript : {prior : List (CoordinateAnswer domain)} →
    QueryPlan trials prior → Outcome domain → List (CoordinateAnswer domain)
  | prior, .stop _, _ => prior
  | _, .ask _ i test hit miss, ω => if test (ω i) then terminalTranscript hit ω else terminalTranscript miss ω
  | prior, .request _ i test next, ω =>
    let reply := requestResponse test (ω i)
    if h : TranscriptPositive trials (requestTranscript prior i test reply) then terminalTranscript (next reply h) ω
    else prior

private theorem posterior_almostSure_transcript (pos : TranscriptPositive trials prior) :
    (posterior trials prior pos).AlmostSure (fun v => transcriptEvent prior v = true) := by
  intro row hm _
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
  exact (List.mem_filter.mp hs).2

/-- Positive-weight completions of the terminal law satisfy each recorded restriction. -/
theorem leafLaw_almostSure_terminalTranscript (plan : QueryPlan trials prior) (ω : Outcome domain) :
    (plan.leafLaw ω).AlmostSure (fun v => transcriptEvent (plan.terminalTranscript ω) v = true) := by
  induction plan with
  | stop pos => exact posterior_almostSure_transcript pos
  | ask _ i test hit miss ihHit ihMiss =>
    rcases Bool.eq_false_or_eq_true (test (ω i)) with hq | hq <;>
      simp [leafLaw, terminalTranscript, *]
  | @request prior pos i test next ih =>
    by_cases h : TranscriptPositive trials (requestTranscript prior i test (requestResponse test (ω i)))
    · simpa only [leafLaw, terminalTranscript, dif_pos h] using ih _ h
    · simpa only [leafLaw, terminalTranscript, dif_neg h] using posterior_almostSure_transcript pos

theorem almostSure_of_terminalTranscript (plan : QueryPlan trials prior)
    (good : Outcome domain → Prop) (X : Outcome domain → Rat)
    (h : ∀ a, good a → ∀ b, good b → transcriptEvent (plan.terminalTranscript a) b = true → X b = X a) :
    plan.law.toReal.AlmostSure (fun a => good a →
      (plan.leafLaw a).toReal.AlmostSure (fun b => good b → X b = X a)) := by
  intro row _ _ ha
  rw [almostSure_toReal]
  exact (leafLaw_almostSure_terminalTranscript plan row.1).mono fun b hb hGood => h row.1 ha b hGood hb

theorem terminalMean_eq_expectation (plan : QueryPlan trials prior) (X : Outcome domain → Rat)
    (ω : Outcome domain) : terminalMean X plan ω = (plan.leafLaw ω).expectation X := by
  induction plan with
  | stop _ => rfl
  | ask _ i test hit miss ihHit ihMiss =>
    rcases Bool.eq_false_or_eq_true (test (ω i)) with hq | hq <;>
      simp [terminalMean, leafLaw, *]
  | @request prior pos i test next ih =>
    by_cases h : TranscriptPositive trials (requestTranscript prior i test (requestResponse test (ω i)))
    · simpa only [terminalMean, leafLaw, dif_pos h] using ih _ h
    · simp only [terminalMean, leafLaw, dif_neg h]

/-- Averaging the conditional terminal means recovers the initial mean. -/
theorem expectation_terminalMean (plan : QueryPlan trials prior) (X : Outcome domain → Rat) :
    plan.law.toReal.expectation (fun ω => (terminalMean X plan ω : ℝ)) = (plan.law.expectation X : ℝ) := by
  induction plan with
  | stop pos =>
    change (QueryPlan.stop pos).law.toReal.expectation
      (fun _ => ((QueryPlan.stop pos).law.expectation X : ℝ)) = _
    rw [RealFiniteProbability.expectation_const]
  | @ask prior pos i test hit miss ihHit ihMiss =>
    let query : Outcome domain → Bool := fun ω => test (ω i)
    let base := posterior trials prior pos
    let p := (base.mass query : ℝ)
    have hFn : (fun ω => (terminalMean X (QueryPlan.ask pos i test hit miss) ω : ℝ)) =
        fun ω => if query ω then (terminalMean X hit ω : ℝ) else (terminalMean X miss ω : ℝ) := by
      funext ω
      rcases Bool.eq_false_or_eq_true (test (ω i)) with hq | hq <;> simp [terminalMean, query, hq]
    rw [hFn]
    change base.toReal.expectation
        (fun ω => if query ω then (terminalMean X hit ω : ℝ) else (terminalMean X miss ω : ℝ)) =
      (base.expectation X : ℝ)
    have hTail :
        base.toReal.expectation
          (fun ω => if query ω then (terminalMean X hit ω : ℝ) else (terminalMean X miss ω : ℝ)) =
        p * hit.law.toReal.expectation (fun ω => (terminalMean X hit ω : ℝ)) +
          (1 - p) * miss.law.toReal.expectation (fun ω => (terminalMean X miss ω : ℝ)) :=
      expectation_toReal_condition_query_split (independentTrials trials) (transcriptEvent prior)
        query pos hit.positive miss.positive _ _
    rw [hTail, ihHit, ihMiss]
    have hCenter := expectation_condition_split (independentTrials trials) (transcriptEvent prior)
      query pos hit.positive miss.positive X
    change base.expectation X =
      base.mass query * hit.law.expectation X + (1 - base.mass query) * miss.law.expectation X at hCenter
    dsimp only [p]
    exact_mod_cast hCenter.symm
  | @request prior pos i test next ih =>
    let base := posterior trials prior pos
    let history := requestTranscript prior i test
    let response (ω : Outcome domain) := requestResponse test (ω i)
    let F (a : Option (domain i)) (ha : TranscriptPositive trials (history a)) (ω : Outcome domain) :=
      (terminalMean X (next a ha) ω : ℝ)
    have hPos := request_positive_almostSure trials prior pos i test
    have hTerm : base.toReal.AlmostSure (fun ω =>
        (terminalMean X (QueryPlan.request pos i test next) ω : ℝ) =
          if h : TranscriptPositive trials (history (response ω)) then F (response ω) h ω else 0) := by
      refine hPos.mono fun ω hw => ?_
      simp only [terminalMean, F, history, response, dif_pos hw]
    change base.toReal.expectation (fun ω => (terminalMean X (QueryPlan.request pos i test next) ω : ℝ)) =
      (base.expectation X : ℝ)
    rw [base.toReal.expectation_congr_of_almostSure hTerm]
    calc
      _ = base.toReal.expectation (fun ω =>
          if h : TranscriptPositive trials (history (response ω)) then
            (posterior trials (history (response ω)) h).toReal.expectation (F (response ω) h) else 0) :=
        (expectation_request_disintegration trials prior pos i test F).symm
      _ = base.toReal.expectation (fun ω =>
          if h : TranscriptPositive trials (history (response ω)) then
            ((posterior trials (history (response ω)) h).expectation X : ℝ) else 0) := by
        apply base.toReal.expectation_congr_of_almostSure
        refine hPos.mono fun ω hw => ?_
        have h : TranscriptPositive trials (history (response ω)) := hw
        simp only [dif_pos h, F]
        exact ih (response ω) h
      _ = _ := expectation_request_means trials prior pos i test X

/-- The sum of conditional hit probabilities on the sampled path. A full reveal contributes one. -/
def hitBudget : {prior : List (CoordinateAnswer domain)} → QueryPlan trials prior → Outcome domain → Rat
  | _, .stop _, _ => 0
  | prior, .ask pos i test hit miss, ω =>
    (posterior trials prior pos).mass (fun x => test (x i)) +
      (if test (ω i) then hitBudget hit ω else hitBudget miss ω)
  | prior, .request pos i test next, ω =>
    let reply := requestResponse test (ω i)
    (posterior trials prior pos).mass (fun x => test (x i)) +
      (if h : TranscriptPositive trials (requestTranscript prior i test reply) then hitBudget (next reply h) ω else 0)

theorem hitBudget_fullReveal (pos : TranscriptPositive trials prior) (i : Fin n)
    (next : (a : domain i) → TranscriptPositive trials (requestTranscript prior i (fun _ => true) (some a)) →
      QueryPlan trials (requestTranscript prior i (fun _ => true) (some a)))
    (ω : Outcome domain) (h : TranscriptPositive trials (requestTranscript prior i (fun _ => true) (some (ω i)))) :
    (fullReveal pos i next).hitBudget ω = 1 + (next (ω i) h).hitBudget ω := by
  simp [fullReveal, hitBudget, requestResponse, h]

private def dampedScore (plan : QueryPlan trials prior) (X : Outcome domain → Rat) (K : Rat) (lam : ℝ)
    (ω : Outcome domain) : ℝ :=
  Real.exp (lam * ((terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ)) -
    lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * ((K : ℝ) ^ 2 * (plan.hitBudget ω : ℝ)))

private theorem expectation_dampedScore_le_one (plan : QueryPlan trials prior) (X : Outcome domain → Rat)
    (K : Rat) (hK : 0 ≤ K) (hOsc : OscillatesBy X K) (lam : ℝ) (hLam : 0 ≤ lam)
    (hSmall : lam * (K : ℝ) < 1) : plan.law.toReal.expectation (dampedScore plan X K lam) ≤ 1 := by
  induction plan with
  | stop pos =>
    have hstop : dampedScore (QueryPlan.stop pos) X K lam = fun _ => 1 := by
      funext ω
      simp [dampedScore, terminalMean, law, hitBudget]
    rw [hstop, RealFiniteProbability.expectation_const]
  | @ask prior pos i test hit miss ihHit ihMiss =>
    let base := posterior trials prior pos
    let query : Outcome domain → Bool := fun ω => test (ω i)
    let p := (base.mass query : ℝ)
    let penalty := lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * ((K : ℝ) ^ 2 * p)
    let stepHit := lam * ((hit.law.expectation X : ℝ) - (base.expectation X : ℝ))
    let stepMiss := lam * ((miss.law.expectation X : ℝ) - (base.expectation X : ℝ))
    let hitFactor := Real.exp (stepHit - penalty)
    let missFactor := Real.exp (stepMiss - penalty)
    have hfactor :
        dampedScore (QueryPlan.ask pos i test hit miss) X K lam =
          fun ω => if query ω then hitFactor * dampedScore hit X K lam ω
            else missFactor * dampedScore miss X K lam ω := by
      funext ω
      rcases Bool.eq_false_or_eq_true (test (ω i)) with hq | hq
      · simp only [dampedScore, terminalMean, hitBudget, query, hq, ↓reduceIte, Rat.cast_add]
        dsimp only [hitFactor, stepHit, penalty, p, base, query]
        rw [← Real.exp_add]
        congr 1
        change lam * (_ - (base.expectation X : ℝ)) - _ = _
        ring
      · simp only [dampedScore, terminalMean, hitBudget, query, hq, Bool.false_eq_true, ↓reduceIte, Rat.cast_add]
        dsimp only [missFactor, stepMiss, penalty, p, base, query]
        rw [← Real.exp_add]
        congr 1
        change lam * (_ - (base.expectation X : ℝ)) - _ = _
        ring
    have hsplit :
        base.toReal.expectation
          (fun ω => if query ω then hitFactor * dampedScore hit X K lam ω
            else missFactor * dampedScore miss X K lam ω) =
          p * hit.law.toReal.expectation (fun ω => hitFactor * dampedScore hit X K lam ω) +
            (1 - p) * miss.law.toReal.expectation (fun ω => missFactor * dampedScore miss X K lam ω) :=
      expectation_toReal_condition_query_split (independentTrials trials) (transcriptEvent prior)
        query pos hit.positive miss.positive _ _
    have hp : 0 ≤ p := by
      dsimp only [p]
      exact_mod_cast base.mass_nonneg query
    have hp₁ : p ≤ 1 := by
      dsimp only [p]
      exact_mod_cast base.mass_le_one query
    have hmoment : p * Real.exp stepHit + (1 - p) * Real.exp stepMiss ≤ Real.exp penalty :=
      binary_query_mgf_le trials prior i test X K hK hOsc pos hit.positive miss.positive lam hLam hSmall
    change base.toReal.expectation (dampedScore (QueryPlan.ask pos i test hit miss) X K lam) ≤ 1
    rw [hfactor, hsplit, RealFiniteProbability.expectation_mul, RealFiniteProbability.expectation_mul]
    calc
      _ ≤ p * hitFactor + (1 - p) * missFactor := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (Real.exp_nonneg _) ihHit) hp
        · exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (Real.exp_nonneg _) ihMiss) (sub_nonneg.mpr hp₁)
      _ = Real.exp (-penalty) * (p * Real.exp stepHit + (1 - p) * Real.exp stepMiss) := by
        dsimp only [hitFactor, missFactor]
        rw [sub_eq_add_neg, sub_eq_add_neg stepMiss, Real.exp_add, Real.exp_add]
        ring
      _ ≤ Real.exp (-penalty) * Real.exp penalty :=
        mul_le_mul_of_nonneg_left hmoment (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  | @request prior pos i test next ih =>
    let base := posterior trials prior pos
    let query (ω : Outcome domain) := test (ω i)
    let history := requestTranscript prior i test
    let response (ω : Outcome domain) := requestResponse test (ω i)
    let p := (base.mass query : ℝ)
    let penalty := lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * ((K : ℝ) ^ 2 * p)
    let increment (a : Option (domain i)) (ha : TranscriptPositive trials (history a)) :=
      lam * (((next a ha).law.expectation X : ℝ) - (base.expectation X : ℝ))
    let factor (a : Option (domain i)) (ha : TranscriptPositive trials (history a)) :=
      Real.exp (increment a ha - penalty)
    let F (a : Option (domain i)) (ha : TranscriptPositive trials (history a)) (ω : Outcome domain) :=
      factor a ha * dampedScore (next a ha) X K lam ω
    have hPos := request_positive_almostSure trials prior pos i test
    have hFactor : base.toReal.AlmostSure (fun ω =>
        dampedScore (QueryPlan.request pos i test next) X K lam ω =
          if h : TranscriptPositive trials (history (response ω)) then F (response ω) h ω else 0) := by
      refine hPos.mono fun ω hw => ?_
      have h : TranscriptPositive trials (history (response ω)) := hw
      simp only [dampedScore, terminalMean, hitBudget, response, history, dif_pos hw, F, factor,
        increment, Rat.cast_add]
      rw [← Real.exp_add]
      congr 1
      change lam * (_ - (base.expectation X : ℝ)) - _ = _
      dsimp only [penalty, p, base, query]
      ring
    change base.toReal.expectation (dampedScore (QueryPlan.request pos i test next) X K lam) ≤ 1
    rw [base.toReal.expectation_congr_of_almostSure hFactor]
    calc
      _ = base.toReal.expectation (fun ω =>
          if h : TranscriptPositive trials (history (response ω)) then
            (posterior trials (history (response ω)) h).toReal.expectation (F (response ω) h) else 0) :=
        (expectation_request_disintegration trials prior pos i test F).symm
      _ ≤ base.toReal.expectation (fun ω =>
          if h : TranscriptPositive trials (history (response ω)) then factor (response ω) h else 0) := by
        apply base.toReal.expectation_mono_of_almostSure
        refine hPos.mono fun ω hw => ?_
        have h : TranscriptPositive trials (history (response ω)) := hw
        simp only [dif_pos h, F, RealFiniteProbability.expectation_mul]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (ih (response ω) h)
      _ = Real.exp (-penalty) * base.toReal.expectation (fun ω =>
          if h : TranscriptPositive trials (history (response ω)) then Real.exp (increment (response ω) h) else 0) := by
        rw [← RealFiniteProbability.expectation_mul]
        apply base.toReal.expectation_congr_of_almostSure
        refine hPos.mono fun ω hw => ?_
        have h : TranscriptPositive trials (history (response ω)) := hw
        simp only [dif_pos h, factor]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-penalty) * Real.exp penalty :=
        mul_le_mul_of_nonneg_left (request_mgf_le trials prior pos i test X K hOsc lam hLam hSmall)
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The terminal exponential tail bound on paths whose hit budget is at most B.
The terminal statistic is its conditional mean on the final transcript. -/
theorem terminal_tail_with_parameter (plan : QueryPlan trials prior) (X : Outcome domain → Rat)
    (K : Rat) (hK : 0 ≤ K) (hOsc : OscillatesBy X K) (B z lam : ℝ) (hLam : 0 ≤ lam)
    (hSmall : lam * (K : ℝ) < 1) :
    plan.law.toReal.mass (fun ω =>
      z ≤ (terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ) ∧ (plan.hitBudget ω : ℝ) ≤ B) ≤
      Real.exp (lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * ((K : ℝ) ^ 2 * B) - lam * z) := by
  let c := lam ^ 2 / (2 * (1 - lam * (K : ℝ)))
  have hc : 0 ≤ c := by dsimp only [c]; exact div_nonneg (sq_nonneg _) (by linarith)
  let cutoff := Real.exp (lam * z - c * ((K : ℝ) ^ 2 * B))
  have hcutoff : 0 < cutoff := Real.exp_pos _
  have hmass := plan.law.toReal.mass_le_expectation_div
    (fun ω => z ≤ (terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ) ∧ (plan.hitBudget ω : ℝ) ≤ B)
    (dampedScore plan X K lam) cutoff hcutoff
    (fun _ _ _ => Real.exp_nonneg _) (fun row _ _ he => by
      apply Real.exp_le_exp.mpr
      have hz := mul_le_mul_of_nonneg_left he.1 hLam
      have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.2 (sq_nonneg (K : ℝ))) hc
      change lam * z - c * ((K : ℝ) ^ 2 * B) ≤
        lam * ((terminalMean X plan row.1 : ℝ) - (plan.law.expectation X : ℝ)) -
          c * ((K : ℝ) ^ 2 * (plan.hitBudget row.1 : ℝ))
      linarith)
  calc
    _ ≤ plan.law.toReal.expectation (dampedScore plan X K lam) / cutoff := hmass
    _ ≤ 1 / cutoff :=
      div_le_div_of_nonneg_right (expectation_dampedScore_le_one plan X K hK hOsc lam hLam hSmall) hcutoff.le
    _ = _ := by
      dsimp only [cutoff, c]
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring

/-- Freedman's terminal bound for a finite adaptive exposure with per-coordinate oscillation
at most K. The predictable variance budget is bounded by K² * B on the event. -/
theorem terminal_tail (plan : QueryPlan trials prior) (X : Outcome domain → Rat)
    (K : Rat) (hK : 0 < K) (hOsc : OscillatesBy X K) (B z : ℝ) (hB : 0 < B) (hz : 0 < z) :
    plan.law.toReal.mass (fun ω =>
      z ≤ (terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ) ∧ (plan.hitBudget ω : ℝ) ≤ B) ≤
      Real.exp (-(z ^ 2) / (2 * ((K : ℝ) ^ 2 * B + (K : ℝ) * z))) := by
  let V := (K : ℝ) ^ 2 * B
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨lam, hLam, hSmall, hscalar⟩ := RealFiniteProbability.exists_freedman_parameter hKr
    (mul_pos (pow_pos hKr _) hB : 0 < V) hz
  have htail := terminal_tail_with_parameter plan X K hK.le hOsc B z lam hLam hSmall
  change _ ≤ Real.exp (lam ^ 2 / (2 * (1 - lam * (K : ℝ))) * V - lam * z) at htail
  rwa [hscalar] at htail

private theorem expectation_neg (P : FiniteProbability (Outcome domain)) (X : Outcome domain → Rat) :
    P.expectation (fun ω => -X ω) = -P.expectation X := by
  simpa only [neg_one_mul] using P.expectation_mul_left (-1) X

/-- Two-sided Freedman concentration for the stopped conditional mean of a finite exposure. -/
theorem terminal_abs_tail (plan : QueryPlan trials prior) (X : Outcome domain → Rat)
    (K : Rat) (hK : 0 < K) (hOsc : OscillatesBy X K) (B z : ℝ) (hB : 0 < B) (hz : 0 < z) :
    plan.law.toReal.mass (fun ω =>
      z ≤ |(terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ)| ∧ (plan.hitBudget ω : ℝ) ≤ B) ≤
      2 * Real.exp (-(z ^ 2) / (2 * ((K : ℝ) ^ 2 * B + (K : ℝ) * z))) := by
  let negX : Outcome domain → Rat := fun ω => -X ω
  let hi (ω : Outcome domain) :=
    z ≤ (terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ) ∧ (plan.hitBudget ω : ℝ) ≤ B
  let lo (ω : Outcome domain) :=
    z ≤ (terminalMean negX plan ω : ℝ) - (plan.law.expectation negX : ℝ) ∧ (plan.hitBudget ω : ℝ) ≤ B
  have hNegOsc : OscillatesBy negX K := by
    intro i a b hab
    have h := hOsc i b a (fun j hj => (hab j hj).symm)
    dsimp only [negX]
    linarith only [h]
  have hCenteredNeg (ω : Outcome domain) :
      (terminalMean negX plan ω : ℝ) - (plan.law.expectation negX : ℝ) =
        -((terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ)) := by
    rw [terminalMean_eq_expectation, terminalMean_eq_expectation]
    simp only [negX, expectation_neg, Rat.cast_neg]
    ring
  have hEvents : plan.law.toReal.AlmostSure (fun ω =>
      (z ≤ |(terminalMean X plan ω : ℝ) - (plan.law.expectation X : ℝ)| ∧ (plan.hitBudget ω : ℝ) ≤ B) →
        hi ω ∨ lo ω) := by
    intro row _ _ h
    rcases le_abs.mp h.1 with hhigh | hlow
    · exact Or.inl ⟨hhigh, h.2⟩
    · exact Or.inr ⟨hCenteredNeg row.1 ▸ hlow, h.2⟩
  calc
    _ ≤ plan.law.toReal.mass (fun ω => hi ω ∨ lo ω) := plan.law.toReal.mass_mono_of_almostSure hEvents
    _ ≤ plan.law.toReal.mass hi + plan.law.toReal.mass lo := plan.law.toReal.mass_or_le hi lo
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (terminal_tail plan X K hK hOsc B z hB hz)
        (terminal_tail plan negX K hK hNegOsc B z hB hz)

end QueryPlan

end
end AdaptiveExposure
end WeakTotalColoring
