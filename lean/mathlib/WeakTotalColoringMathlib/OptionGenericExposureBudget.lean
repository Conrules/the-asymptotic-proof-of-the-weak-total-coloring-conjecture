import WeakTotalColoringMathlib.OptionExposureDesign

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n)) (layout : A.ExposureDesign)

theorem exposureCoinSchedule_length (proposed : Finset A.Id) :
    (A.exposureCoinSchedule layout proposed).length =
      proposed.card + layout.heads.card + layout.colors.card := by
  simp [exposureCoinSchedule, Nat.add_assoc]

variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

/-- The three passes have a predictable hit budget proportional to the
test size times the proposal cap. Negative answers retain a known atom
of mass at least one minus the proposal rate. -/
theorem exposure_budget (small : p ≤ 1/4)
    (headBound : ∀ y, A.headLoad y ≤ 1) (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)
    (ω : A.RoundCoordinates) {w : ℚ}
    (supported : (ω,w) ∈ (independentTrials (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).support)
    
    (positive : 0 < w) (cap NSize : Nat)
    (primaryWeight : (∑ e ∈ layout.primary, A.weight e) ≤ 2*(NSize : ℚ))
    (primaryCount : (A.offersIn layout.primary (A.decodedOffers ω)).card ≤ NSize*cap)
    (headCount : layout.heads.card ≤ NSize) (colorCount : layout.colors.card ≤ NSize) :
    (A.exposurePlan J layout (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).hitBudget ω ≤
      4 * ((NSize : ℚ) + 1) * ((cap : ℚ) + 1) := by
  let trials := A.narrowCoordinateTrials p0 p1 acceptance heads colors
  let cost := A.requestCost p0 p1 acceptance heads colors
  let T := layout.primary
  let seen := A.offersIn T (A.decodedOffers ω)
  let schedule := A.exposurePrimarySchedule layout
  let first := CoordinateRequest.record schedule [] ω
  let U := A.touchedCompetitors J seen
  let secondSchedule := A.exposureSecondarySchedule J seen
  let second := CoordinateRequest.record secondSchedule first ω
  let lastSchedule := A.exposureCoinSchedule layout seen
  let N := (NSize : ℚ)
  let d := (cap : ℚ)
  have strict : p < 1 := by linarith only [small]
  have firstPos : TranscriptPositive trials first :=
    CoordinateRequest.record_positive trials schedule [] ω supported positive rfl
  have firstPass : transcriptEvent first ω = true := CoordinateRequest.record_passes schedule [] ω rfl
  have secondPos : TranscriptPositive trials second :=
    CoordinateRequest.record_positive trials secondSchedule first ω supported positive firstPass
  have secondPass : transcriptEvent second ω = true :=
    CoordinateRequest.record_passes secondSchedule first ω firstPass
  have firstCharge (req : CoordinateRequest A.roundDomain) (reqMem : req ∈ schedule) :
      (posterior trials [] (nil_transcript_positive trials)).mass (fun a => req.test (a req.site)) ≤ cost req := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp reqMem
    exact A.optionRequest_posterior_le p0 p1 acceptance heads colors [] _ x rfl T strict
  have firstBudget := QueryPlan.scan_hitBudget_le (A.afterPrimaryExposure J layout) schedule []
    (nil_transcript_positive trials) ω supported positive rfl (A.proposalSchedule_distinct T ∅) cost firstCharge
  change (A.exposurePlan J layout trials).hitBudget ω ≤ (schedule.map cost).sum +
    (A.afterPrimaryExposure J layout first firstPos).hitBudget ω at firstBudget
  unfold afterPrimaryExposure at firstBudget
  rw [A.exposureSeen_eq layout ω firstPos] at firstBudget
  have secondCharge (req : CoordinateRequest A.roundDomain) (reqMem : req ∈ secondSchedule) :
      (posterior trials first firstPos).mass (fun a => req.test (a req.site)) ≤ cost req := by
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp reqMem
    have notSeen : x ∉ seen.image A.source := (Finset.mem_sdiff.mp (Finset.mem_toList.mp xm)).2
    exact A.optionRequest_posterior_le p0 p1 acceptance heads colors first firstPos x
      (A.none_allowed_after_firstPass T ω x notSeen) U strict
  have secondBudget := QueryPlan.scan_hitBudget_le (A.finishExposure layout seen) secondSchedule first
    firstPos ω supported positive firstPass (A.proposalSchedule_distinct U (seen.image A.source)) cost secondCharge
  change (QueryPlan.scan (A.finishExposure layout seen) secondSchedule first firstPos).hitBudget ω ≤
    (secondSchedule.map cost).sum + (A.finishExposure layout seen second secondPos).hitBudget ω at secondBudget
  have thirdBudget : (A.finishExposure layout seen second secondPos).hitBudget ω ≤
      (lastSchedule.length : ℚ) := by
    have bound := QueryPlan.scan_hitBudget_le_length (fun _ cert => QueryPlan.stop cert)
      lastSchedule second secondPos ω supported positive secondPass
    change (QueryPlan.scan (fun _ cert => QueryPlan.stop cert) lastSchedule second secondPos).hitBudget ω ≤ _
    simpa only [QueryPlan.hitBudget, add_zero] using bound
  have divLow : 0 < 1-p := by linarith only [strict]
  have smallRate : p/(1-p) ≤ 1/3 := by
    apply (div_le_iff₀ divLow).mpr
    linarith only [small]
  have weightFirst := primaryWeight
  have weightSecond : (∑ e ∈ U, A.weight e) ≤ 2*(seen.card : ℚ) := by
    refine (A.weight_biUnion_le seen (A.competitors J)).trans ?_
    calc
      _ ≤ ∑ _e ∈ seen, (2 : ℚ) :=
        Finset.sum_le_sum (fun e _ => A.competitor_weight_le_two J headBound colorBound e)
      _ = _ := by simp [mul_comm]
  have seenCount : (seen.card : ℚ) ≤ N*d := by
    dsimp [seen,T,N,d]
    exact_mod_cast primaryCount
  have base1 : (schedule.map cost).sum ≤ (2/3:ℚ)*N := by
    have h := A.proposalSchedule_cost_le p0 p1 acceptance heads colors T ∅ strict
    change (schedule.map cost).sum ≤ (p * (∑ g ∈ T, A.weight g)) / (1-p) at h
    refine h.trans ?_
    rw [show (p * (∑ g ∈ T, A.weight g)) / (1-p) =
      (p/(1-p)) * (∑ g ∈ T, A.weight g) by ring]
    have N0 : 0 ≤ N := by dsimp [N]; positivity
    calc
      _ ≤ (1/3:ℚ)*(2*N) := mul_le_mul smallRate weightFirst
        (Finset.sum_nonneg (fun g _ => by unfold weight; positivity)) (by norm_num)
      _ = _ := by ring
  have base2 : (secondSchedule.map cost).sum ≤ (2/3:ℚ)*N*d := by
    have h := A.proposalSchedule_cost_le p0 p1 acceptance heads colors U (seen.image A.source) strict
    change (secondSchedule.map cost).sum ≤ (p * (∑ g ∈ U, A.weight g)) / (1-p) at h
    refine h.trans ?_
    rw [show (p * (∑ g ∈ U, A.weight g)) / (1-p) =
      (p/(1-p)) * (∑ g ∈ U, A.weight g) by ring]
    have first := mul_le_mul smallRate weightSecond
      (Finset.sum_nonneg (fun g _ => by unfold weight; positivity)) (show (0:ℚ) ≤ 1/3 by norm_num)
    calc
      _ ≤ (1/3:ℚ)*(2*seen.card) := first
      _ ≤ (1/3:ℚ)*(2*(N*d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left seenCount (by norm_num)) (by norm_num)
      _ = _ := by ring
  have base3 : (lastSchedule.length : ℚ) ≤ N*d+N+N := by
    have hc : (layout.heads.card : ℚ) ≤ N := by
      dsimp only [N]
      exact_mod_cast headCount
    have cc : (layout.colors.card : ℚ) ≤ N := by
      dsimp only [N]
      exact_mod_cast colorCount
    rw [A.exposureCoinSchedule_length layout seen]
    push_cast
    exact add_le_add (add_le_add seenCount hc) cc
  have h1 : (A.exposurePlan J layout trials).hitBudget ω ≤
      (schedule.map cost).sum +
        (QueryPlan.scan (A.finishExposure layout seen) secondSchedule first firstPos).hitBudget ω :=
    firstBudget
  have formula := h1.trans (add_le_add le_rfl (secondBudget.trans (add_le_add le_rfl thirdBudget)))
  have N0 : 0 ≤ N := by dsimp [N]; positivity
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  change _ ≤ 4*(N+1)*(d+1)
  nlinarith only [formula, base1, base2, base3, N0, d0, mul_nonneg N0 d0]

end

end WeakTotalColoring.OptionTable



