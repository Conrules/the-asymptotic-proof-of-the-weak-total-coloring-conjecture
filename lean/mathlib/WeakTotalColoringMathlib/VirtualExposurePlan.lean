import WeakTotalColoringMathlib.VirtualExposureCore
import WeakTotalColoringMathlib.FiniteGroupedRequest

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open AdaptiveExposure FiniteProbability

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
variable (bits : Fin n → Bool) {domain : Fin n → Type u}
variable (raw : (i : Fin n) → domain i → RawDraw G bits M i)
variable (design : ExposureDesign n D) (trials : Trials domain)

namespace ExposureDesign

def firstSchedule : List (CoordinateRequest domain) :=
  groupedSchedule trials (design.primaryTest old bits raw) Finset.univ []

def firstRecord (ω : Outcome domain) : List (CoordinateAnswer domain) :=
  CoordinateRequest.record (design.firstSchedule old bits raw trials) [] ω

def secondTest (ω : Outcome domain) : (i : Fin n) → domain i → Bool :=
  competitionTest old bits raw (design.candidates old bits raw ω) ω

def secondSchedule (ω : Outcome domain) : List (CoordinateRequest domain) :=
  groupedSchedule trials (design.secondTest old bits raw ω) Finset.univ (design.firstRecord old bits raw trials ω)

def history (ω : Outcome domain) : List (CoordinateAnswer domain) :=
  CoordinateRequest.record (design.secondSchedule old bits raw trials ω)
    (design.firstRecord old bits raw trials ω) ω

theorem firstRecord_passes (ω : Outcome domain) :
    transcriptEvent (design.firstRecord old bits raw trials ω) ω = true :=
  CoordinateRequest.record_passes _ [] ω rfl

theorem firstRecord_reads (ω v : Outcome domain)
    (passes : transcriptEvent (design.firstRecord old bits raw trials ω) v = true) :
    design.PrimaryAgreement old bits raw ω v :=
  fun i => groupedSchedule_reads trials (design.primaryTest old bits raw) Finset.univ [] ω v rfl
    passes (Finset.mem_univ i)

theorem history_reads (ω v : Outcome domain)
    (passes : transcriptEvent (design.history old bits raw trials ω) v = true) :
    design.PrimaryAgreement old bits raw ω v ∧ design.SecondaryAgreement old bits raw ω v := by
  have first := CoordinateRequest.record_contains_prior _ _ ω v passes
  refine ⟨design.firstRecord_reads old bits raw trials ω v first,fun i => ?_⟩
  exact groupedSchedule_reads trials (design.secondTest old bits raw ω) Finset.univ
    (design.firstRecord old bits raw trials ω) ω v
    (design.firstRecord_passes old bits raw trials ω) passes (Finset.mem_univ i)

def afterFirstThen
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior)
    (prior : List (CoordinateAnswer domain)) (pos : TranscriptPositive trials prior) :
    QueryPlan trials prior :=
  let sample := transcriptCompletion trials prior pos
  QueryPlan.scan next
    (groupedSchedule trials (design.secondTest old bits raw sample) Finset.univ prior) prior pos

def planThen
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior) :
    QueryPlan trials [] :=
  QueryPlan.scan (design.afterFirstThen old bits raw trials next) (design.firstSchedule old bits raw trials)
    [] (nil_transcript_positive trials)

def plan : QueryPlan trials [] :=
  design.planThen old bits raw trials (fun _ h => .stop h)

@[simp] theorem planThen_law
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior) :
    (design.planThen old bits raw trials next).law = independentTrials trials :=
  posterior_nil trials _

@[simp] theorem plan_law : (design.plan old bits raw trials).law = independentTrials trials :=
  design.planThen_law old bits raw trials _

theorem secondTest_completion (ω : Outcome domain)
    (pos : TranscriptPositive trials (design.firstRecord old bits raw trials ω)) :
    design.secondTest old bits raw (transcriptCompletion trials _ pos) =
      design.secondTest old bits raw ω := by
  have together := design.firstRecord_reads old bits raw trials ω
    (transcriptCompletion trials _ pos) (transcriptCompletion_passes trials _ pos)
  funext i t
  exact design.competitionTest_agree old bits raw ω _ together i t

theorem history_positive (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    TranscriptPositive trials (design.history old bits raw trials ω) :=
  CoordinateRequest.record_positive trials (design.secondSchedule old bits raw trials ω)
    (design.firstRecord old bits raw trials ω) ω member positive (design.firstRecord_passes old bits raw trials ω)

theorem planThen_terminal
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior)
    (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    (design.planThen old bits raw trials next).terminalTranscript ω =
      (next (design.history old bits raw trials ω) (design.history_positive old bits raw trials ω member positive)).terminalTranscript ω := by
  unfold planThen
  rw [QueryPlan.scan_terminalTranscript _ _ _ _ ω member positive rfl]
  let pos : TranscriptPositive trials (design.firstRecord old bits raw trials ω) :=
    CoordinateRequest.record_positive trials (design.firstSchedule old bits raw trials) [] ω member positive rfl
  change (design.afterFirstThen old bits raw trials next (design.firstRecord old bits raw trials ω) pos).terminalTranscript ω = _
  dsimp only [afterFirstThen]
  rw [design.secondTest_completion old bits raw trials ω pos,
    QueryPlan.scan_terminalTranscript _ _ _ _ ω member positive (design.firstRecord_passes old bits raw trials ω)]
  rfl

theorem plan_terminal (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    (design.plan old bits raw trials).terminalTranscript ω = design.history old bits raw trials ω :=
  design.planThen_terminal old bits raw trials (fun _ h => .stop h) ω member positive

theorem planThen_hitBudget
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior)
    (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    (design.planThen old bits raw trials next).hitBudget ω ≤
      8*(∑ i, (trials i).mass (design.primaryTest old bits raw i)) +
      (8*(∑ i, (trials i).mass (design.secondTest old bits raw ω i)) +
        (next _ (design.history_positive old bits raw trials ω member positive)).hitBudget ω) := by
  have before (i : Fin n) : (trials i).mass (transcriptCoordinate [] i) = 1 := by
    have eq : transcriptCoordinate (domain := domain) [] i = fun _ => true := rfl
    simp [eq,mass_const]
  have first := QueryPlan.grouped_pass_budget trials (design.primaryTest old bits raw)
    (design.afterFirstThen old bits raw trials next) Finset.univ [] (nil_transcript_positive trials)
    ω member positive rfl (fun i _ _ => by rw [before]; norm_num)
  let pos : TranscriptPositive trials (design.firstRecord old bits raw trials ω) :=
    CoordinateRequest.record_positive trials (design.firstSchedule old bits raw trials) [] ω member positive rfl
  change _ ≤ _ + (design.afterFirstThen old bits raw trials next _ pos).hitBudget ω at first
  have remains (i : Fin n) (unresolved : ¬CoordinateResolved (design.firstRecord old bits raw trials ω) i) :
      (1/2 : Rat) ≤ (trials i).mass (transcriptCoordinate (design.firstRecord old bits raw trials ω) i) := by
    have lower := groupedSchedule_preserves_mass trials (design.primaryTest old bits raw) Finset.univ [] ω i 1
      (fun _ => (before i).ge) unresolved
    exact (by norm_num : (1/2 : Rat) ≤ 1-1/8).trans lower
  have second := QueryPlan.grouped_pass_budget trials (design.secondTest old bits raw ω)
    next Finset.univ (design.firstRecord old bits raw trials ω) pos
    ω member positive (design.firstRecord_passes old bits raw trials ω) (fun i _ => remains i)
  have secondBudget : (design.afterFirstThen old bits raw trials next _ pos).hitBudget ω ≤
      8*(∑ i, (trials i).mass (design.secondTest old bits raw ω i)) +
      (next _ (design.history_positive old bits raw trials ω member positive)).hitBudget ω := by
    dsimp only [afterFirstThen]
    rw [design.secondTest_completion old bits raw trials ω pos]
    exact second
  exact first.trans (add_le_add_right secondBudget _)

theorem plan_hitBudget (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    (design.plan old bits raw trials).hitBudget ω ≤
      8*(∑ i, (trials i).mass (design.primaryTest old bits raw i)) +
      8*(∑ i, (trials i).mass (design.secondTest old bits raw ω i)) := by
  have h := design.planThen_hitBudget old bits raw trials (fun _ pos => .stop pos) ω member positive
  change _ ≤ _ + (_ + (0 : Rat)) at h
  simpa only [plan,add_zero] using h

end ExposureDesign
end
end WeakTotalColoring.VirtualColoring
