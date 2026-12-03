import WeakTotalColoringMathlib.OptionOfferQueries
import WeakTotalColoringMathlib.OptionExposureCaps

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
/-- The raw acceptance and retention-coin information used by a finite local statistic. -/
structure ExposureDesign where
  primary : Finset A.Id
  heads : Finset (Fin n)
  colors : Finset A.Id

variable (J : Graph (Fin n)) (layout : A.ExposureDesign)

def exposureFullRequest (i : Fin ((A.coinCount+n)+(A.coinCount+n))) : CoordinateRequest A.roundDomain :=
  ⟨i, fun _ => true⟩

def exposureCoinSchedule (proposed : Finset A.Id) : List (CoordinateRequest A.roundDomain) :=
  ((proposed.toList.map (fun e => A.exposureFullRequest (A.acceptSite e))) ++
    (layout.heads.toList.map (fun y => A.exposureFullRequest (A.headSite y)))) ++
      (layout.colors.toList.map (fun e => A.exposureFullRequest (A.colorSite e)))

theorem exposureFullRequest_reads (schedule : List (CoordinateRequest A.roundDomain))
    (prior : List (CoordinateAnswer A.roundDomain)) (ω v : A.RoundCoordinates)
    (passes : transcriptEvent (CoordinateRequest.record schedule prior ω) v = true)
    (i : Fin ((A.coinCount+n)+(A.coinCount+n))) (mem : A.exposureFullRequest i ∈ schedule) : v i = ω i := by
  have answer := CoordinateRequest.record_reads schedule prior ω v passes (A.exposureFullRequest i) mem
  simpa [exposureFullRequest, requestResponse] using answer

def exposurePrimarySchedule : List (CoordinateRequest A.roundDomain) :=
  A.proposalSchedule layout.primary ∅

def exposureSecondarySchedule (proposed : Finset A.Id) : List (CoordinateRequest A.roundDomain) :=
  A.proposalSchedule (A.touchedCompetitors J proposed) (proposed.image A.source)

/-- The complete exposure transcript for a given round outcome. The
second pass reads competitors of only the actual primary proposals. -/
def exposureHistory (ω : A.RoundCoordinates) : List (CoordinateAnswer A.roundDomain) :=
  let proposed := A.offersIn layout.primary (A.decodedOffers ω)
  let first := CoordinateRequest.record (A.exposurePrimarySchedule layout) [] ω
  let second := CoordinateRequest.record (A.exposureSecondarySchedule J proposed) first ω
  CoordinateRequest.record (A.exposureCoinSchedule layout proposed) second ω

variable {trials : Trials A.roundDomain}

def exposureSeen (prior : List (CoordinateAnswer A.roundDomain))
    (positive : TranscriptPositive trials prior) : Finset A.Id :=
  A.offersIn layout.primary (A.decodedOffers (transcriptCompletion trials prior positive))

def finishExposure (proposed : Finset A.Id)
    (prior : List (CoordinateAnswer A.roundDomain)) (positive : TranscriptPositive trials prior) :
    QueryPlan trials prior :=
  QueryPlan.scan (fun _ cert => QueryPlan.stop cert) (A.exposureCoinSchedule layout proposed) prior positive

def afterPrimaryExposure (prior : List (CoordinateAnswer A.roundDomain))
    (positive : TranscriptPositive trials prior) : QueryPlan trials prior :=
  let seen := A.exposureSeen layout prior positive
  QueryPlan.scan (A.finishExposure layout seen) (A.exposureSecondarySchedule J seen) prior positive

/-- Three finite passes implement the narrowing exposure: primary
proposal classes, competitors of positive proposals, and needed coins. -/
def exposurePlan (trials : Trials A.roundDomain) : QueryPlan trials [] :=
  QueryPlan.scan (A.afterPrimaryExposure J layout) (A.exposurePrimarySchedule layout) []
    (nil_transcript_positive trials)

theorem exposureSeen_eq (ω : A.RoundCoordinates)
    (pos : TranscriptPositive trials
      (CoordinateRequest.record (A.exposurePrimarySchedule layout) [] ω)) :
    A.exposureSeen layout _ pos =
      A.offersIn layout.primary (A.decodedOffers ω) := by
  unfold exposureSeen
  exact (A.knownOffers_agree layout.primary [] ω
    (transcriptCompletion trials _ pos) (transcriptCompletion_passes trials _ pos)).symm

theorem exposurePlan_terminal (trials : Trials A.roundDomain) (ω : A.RoundCoordinates)
    {w : ℚ} (supported : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    (A.exposurePlan J layout trials).terminalTranscript ω = A.exposureHistory J layout ω := by
  let schedule := A.exposurePrimarySchedule layout
  let first := CoordinateRequest.record schedule [] ω
  have firstPos : TranscriptPositive trials first :=
    CoordinateRequest.record_positive trials schedule [] ω supported positive rfl
  have firstPass := QueryPlan.scan_terminalTranscript
    (A.afterPrimaryExposure J layout) schedule [] (nil_transcript_positive trials) ω supported positive rfl
  change _ = (A.afterPrimaryExposure J layout first firstPos).terminalTranscript ω at firstPass
  change (A.exposurePlan J layout trials).terminalTranscript ω = _ at firstPass
  rw [firstPass]
  unfold afterPrimaryExposure
  rw [A.exposureSeen_eq layout ω firstPos]
  let proposed := A.offersIn layout.primary (A.decodedOffers ω)
  let secondSchedule := A.exposureSecondarySchedule J proposed
  let second := CoordinateRequest.record secondSchedule first ω
  have firstPasses : transcriptEvent first ω = true := CoordinateRequest.record_passes schedule [] ω rfl
  have secondPos : TranscriptPositive trials second :=
    CoordinateRequest.record_positive trials secondSchedule first ω supported positive firstPasses
  have secondPass := QueryPlan.scan_terminalTranscript (A.finishExposure layout proposed)
    secondSchedule first firstPos ω supported positive firstPasses
  change _ = (A.finishExposure layout proposed second secondPos).terminalTranscript ω at secondPass
  rw [secondPass]
  have secondPasses : transcriptEvent second ω = true :=
    CoordinateRequest.record_passes secondSchedule first ω firstPasses
  unfold finishExposure
  have last := QueryPlan.scan_terminalTranscript (fun _ cert => QueryPlan.stop cert)
    (A.exposureCoinSchedule layout proposed) second secondPos ω supported positive secondPasses
  exact last

/-- Any completion of the recorded passes has the same tested
acceptances and retention coin values. -/
theorem exposureHistory_reads (ω v : A.RoundCoordinates)
    (consistent : transcriptEvent (A.exposureHistory J layout ω) v = true) :
    (∀ e ∈ layout.primary, A.accepted J e (A.readNarrowingDraw ω).proposals =
      A.accepted J e (A.readNarrowingDraw v).proposals) ∧
    (∀ y ∈ layout.heads, (A.readNarrowingDraw ω).headCoins y = (A.readNarrowingDraw v).headCoins y) ∧
    (∀ e ∈ layout.colors, (A.readNarrowingDraw ω).colorCoins e = (A.readNarrowingDraw v).colorCoins e) := by
  let S := layout.primary
  let offered := A.offersIn S (A.decodedOffers ω)
  let first := CoordinateRequest.record (A.exposurePrimarySchedule layout) [] ω
  let second := CoordinateRequest.record (A.exposureSecondarySchedule J offered) first ω
  let final := A.exposureCoinSchedule layout offered
  change transcriptEvent (CoordinateRequest.record final second ω) v = true at consistent
  have secondReads := CoordinateRequest.record_contains_prior final second ω v consistent
  have firstReads := CoordinateRequest.record_contains_prior (A.exposureSecondarySchedule J offered)
      first ω v secondReads
  have primary (e : A.Id) (eS : e ∈ S) :
      A.accepted J e (A.readNarrowingDraw ω).proposals = A.accepted J e (A.readNarrowingDraw v).proposals := by
    have proposedSame := A.proposalSchedule_reads S ∅ [] ω v firstReads e eS (Finset.notMem_empty _)
    unfold accepted
    change ((A.proposed e (A.decodedOffers ω) && A.isolated J e (A.decodedOffers ω)) &&
      (A.readNarrowingDraw ω).proposals.2 e) =
        ((A.proposed e (A.decodedOffers v) && A.isolated J e (A.decodedOffers v)) &&
          (A.readNarrowingDraw v).proposals.2 e)
    cases before : A.proposed e (A.decodedOffers ω)
    · have after : A.proposed e (A.decodedOffers v) = false := proposedSame.symm.trans before
      simp [after]
    · have after : A.proposed e (A.decodedOffers v) = true := proposedSame.symm.trans before
      have inOffers : e ∈ offered := Finset.mem_filter.mpr ⟨eS,before⟩
      have coins : (A.readNarrowingDraw ω).proposals.2 e = (A.readNarrowingDraw v).proposals.2 e := by
        rw [A.read_acceptance, A.read_acceptance]
        apply congrArg (cast (A.acceptSite_type e))
        symm
        apply A.exposureFullRequest_reads final second ω v consistent
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨e,Finset.mem_toList.mpr inOffers,rfl⟩))
      have competitor (f : A.Id) (fm : f ∈ A.competitors J e) :
          A.proposed f (A.decodedOffers ω) = A.proposed f (A.decodedOffers v) := by
        by_cases skipped : A.source f ∈ offered.image A.source
        · have eq := A.confirmedSource_agrees S [] ω v firstReads (A.source f) skipped
          unfold proposed
          rw [eq]
        · have listed : f ∈ A.touchedCompetitors J offered := Finset.mem_biUnion.mpr ⟨e,inOffers,fm⟩
          exact A.proposalSchedule_reads _ _ first ω v secondReads f listed skipped
      have iso : A.isolated J e (A.decodedOffers ω) = A.isolated J e (A.decodedOffers v) := by
        unfold isolated
        apply congrArg Bool.not
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Finset.mem_toList]
        constructor
        · rintro ⟨f,mem,hit⟩
          exact ⟨f,mem,(competitor f mem).symm.trans hit⟩
        · rintro ⟨f,mem,hit⟩
          exact ⟨f,mem,(competitor f mem).trans hit⟩
      simp only [after, Bool.true_and, iso, coins]
  have headsSame (y : Fin n) (ym : y ∈ layout.heads) :
      (A.readNarrowingDraw ω).headCoins y = (A.readNarrowingDraw v).headCoins y := by
    rw [A.read_head, A.read_head]
    apply congrArg (cast (A.headSite_type y))
    symm
    apply A.exposureFullRequest_reads final second ω v consistent
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨y,Finset.mem_toList.mpr ym,rfl⟩))
  have colorsSame (e : A.Id) (em : e ∈ layout.colors) :
      (A.readNarrowingDraw ω).colorCoins e = (A.readNarrowingDraw v).colorCoins e := by
    rw [A.read_color, A.read_color]
    apply congrArg (cast (A.colorSite_type e))
    symm
    apply A.exposureFullRequest_reads final second ω v consistent
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,Finset.mem_toList.mpr em,rfl⟩)
  exact ⟨primary,headsSame,colorsSame⟩

end

end WeakTotalColoring.OptionTable

