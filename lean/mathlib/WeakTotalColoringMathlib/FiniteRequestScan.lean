import WeakTotalColoringMathlib.FiniteAdaptiveExposure
import WeakTotalColoringMathlib.FiniteConditionalFibers

namespace WeakTotalColoring.AdaptiveExposure

open FiniteProbability
open scoped Classical
noncomputable section

universe u
variable {n : Nat} {domain : Fin n → Type u}

/-- A coordinate request in one pass of a finite exposure. -/
structure CoordinateRequest (domain : Fin n → Type u) where
  site : Fin n
  test : domain site → Bool

namespace CoordinateRequest

def answer (req : CoordinateRequest domain) (ω : Outcome domain) : CoordinateAnswer domain :=
  ⟨req.site, observationFiber (requestResponse req.test) (requestResponse req.test (ω req.site))⟩

theorem answer_passes (req : CoordinateRequest domain) (ω : Outcome domain) :
    (req.answer ω).2 (ω (req.answer ω).1) = true := by
  simp [answer, observationFiber]

def record : List (CoordinateRequest domain) → List (CoordinateAnswer domain) →
    Outcome domain → List (CoordinateAnswer domain)
  | [], prior, _ => prior
  | req :: rest, prior, ω => record rest (req.answer ω :: prior) ω

theorem record_eq (schedule : List (CoordinateRequest domain)) (prior : List (CoordinateAnswer domain))
    (ω : Outcome domain) :
    record schedule prior ω = (schedule.map (fun req => req.answer ω)).reverse ++ prior := by
  induction schedule generalizing prior with
  | nil => rfl
  | cons req rest ih =>
    simp only [record, ih, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem record_passes (schedule : List (CoordinateRequest domain)) (prior : List (CoordinateAnswer domain))
    (ω : Outcome domain) (h : transcriptEvent prior ω = true) :
    transcriptEvent (record schedule prior ω) ω = true := by
  induction schedule generalizing prior with
  | nil => exact h
  | cons req rest ih =>
    apply ih
    simp only [transcriptEvent, List.all_cons]
    exact Bool.and_eq_true_iff.mpr ⟨req.answer_passes ω, h⟩

theorem record_contains_prior (schedule : List (CoordinateRequest domain))
    (prior : List (CoordinateAnswer domain)) (ω : Outcome domain)
    (v : Outcome domain) (passes : transcriptEvent (record schedule prior ω) v = true) :
    transcriptEvent prior v = true := by
  rw [transcriptEvent, List.all_eq_true] at passes ⊢
  intro observed mem
  exact passes observed (by rw [record_eq]; exact List.mem_append_right _ mem)

theorem record_reads (schedule : List (CoordinateRequest domain))
    (prior : List (CoordinateAnswer domain)) (ω v : Outcome domain)
    (passes : transcriptEvent (record schedule prior ω) v = true)
    (req : CoordinateRequest domain) (mem : req ∈ schedule) :
    requestResponse req.test (v req.site) = requestResponse req.test (ω req.site) := by
  have h := List.all_eq_true.mp passes (req.answer ω) (by
    rw [record_eq]
    apply List.mem_append_left
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨req,mem,rfl⟩))
  simpa only [answer, observationFiber, decide_eq_true_eq] using h

theorem record_coordinate_unchanged (schedule : List (CoordinateRequest domain))
    (prior : List (CoordinateAnswer domain)) (ω : Outcome domain)
    (i : Fin n) (away : ∀ r ∈ schedule, r.site ≠ i) :
    transcriptCoordinate (record schedule prior ω) i = transcriptCoordinate prior i := by
  induction schedule generalizing prior with
  | nil => rfl
  | cons req rest ih =>
    rw [record, ih (req.answer ω :: prior) (fun r hr => away r (List.mem_cons_of_mem _ hr))]
    funext a
    have different : i ≠ req.site := Ne.symm (away req List.mem_cons_self)
    simp [transcriptCoordinate, answer, different]

theorem record_positive (trials : Trials domain) (schedule : List (CoordinateRequest domain))
    (prior : List (CoordinateAnswer domain)) (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w)
    (consistent : transcriptEvent prior ω = true) :
    TranscriptPositive trials (record schedule prior ω) :=
  (independentTrials trials).mass_pos_of_positive_row _ member positive
    (record_passes schedule prior ω consistent)

end CoordinateRequest

/-- Choose a completion of a positive-mass transcript. Any information
that the transcript determines can be computed from this completion. -/
def transcriptCompletion (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (positive : TranscriptPositive trials prior) : Outcome domain :=
  (Classical.choose ((independentTrials trials).exists_of_mass_pos (transcriptEvent prior) positive)).1

theorem transcriptCompletion_passes (trials : Trials domain) (prior : List (CoordinateAnswer domain))
    (positive : TranscriptPositive trials prior) :
    transcriptEvent prior (transcriptCompletion trials prior positive) = true :=
  (Classical.choose_spec ((independentTrials trials).exists_of_mass_pos (transcriptEvent prior) positive)).2

namespace QueryPlan

variable {trials : Trials domain}

/-- Run one complete pass of fixed requests, then choose a continuation
from the resulting transcript. -/
def scan (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior →
    QueryPlan trials prior) : (schedule : List (CoordinateRequest domain)) →
      (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior
  | [], prior, pos => next prior pos
  | req :: rest, prior, pos => .request pos req.site req.test fun reply cert =>
      scan next rest (requestTranscript prior req.site req.test reply) cert

theorem scan_terminalTranscript (next : (prior : List (CoordinateAnswer domain)) →
    TranscriptPositive trials prior → QueryPlan trials prior)
    (schedule : List (CoordinateRequest domain)) (prior : List (CoordinateAnswer domain))
    (pos : TranscriptPositive trials prior) (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w)
    (consistent : transcriptEvent prior ω = true) :
    (scan next schedule prior pos).terminalTranscript ω =
      (next (CoordinateRequest.record schedule prior ω)
        (CoordinateRequest.record_positive trials schedule prior ω member positive consistent)).terminalTranscript ω := by
  induction schedule generalizing prior with
  | nil => rfl
  | cons req rest ih =>
    let new := req.answer ω :: prior
    have yes : transcriptEvent new ω = true := by
      exact Bool.and_eq_true_iff.mpr ⟨req.answer_passes ω, consistent⟩
    have newPos : TranscriptPositive trials new :=
      (independentTrials trials).mass_pos_of_positive_row _ member positive yes
    change (if cert : TranscriptPositive trials new then
      (scan next rest new cert).terminalTranscript ω else prior) = _
    rw [dif_pos newPos]
    exact ih new newPos yes

theorem posterior_coordinate_mass (prior : List (CoordinateAnswer domain))
    (pos : TranscriptPositive trials prior) (i : Fin n) (test : domain i → Bool) :
    (posterior trials prior pos).mass (fun ω => test (ω i)) =
      ((trials i).condition (transcriptCoordinate prior i) (transcript_coordinate_pos trials prior pos i)).mass test := by
  unfold posterior FiniteProbability.mass
  rw [expectation_condition_transcript]
  let restricted := fun j => (trials j).condition (transcriptCoordinate prior j)
    (transcript_coordinate_pos trials prior pos j)
  exact mass_coordinate restricted i test

/-- For a pass which reads each coordinate at most once, charge its
requests against the conditional laws at the start of the pass. -/
theorem scan_hitBudget_le
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior)
    (schedule : List (CoordinateRequest domain)) (prior : List (CoordinateAnswer domain))
    (pos : TranscriptPositive trials prior) (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w)
    (consistent : transcriptEvent prior ω = true)
    (distinct : (schedule.map CoordinateRequest.site).Nodup)
    (cost : CoordinateRequest domain → Rat)
    (bound : ∀ req ∈ schedule, (posterior trials prior pos).mass (fun ω => req.test (ω req.site)) ≤ cost req) :
    (scan next schedule prior pos).hitBudget ω ≤ (schedule.map cost).sum +
      (next (CoordinateRequest.record schedule prior ω)
        (CoordinateRequest.record_positive trials schedule prior ω member positive consistent)).hitBudget ω := by
  induction schedule generalizing prior with
  | nil =>
    simp only [scan, CoordinateRequest.record, List.map_nil, List.sum_nil, Rat.zero_add]
    exact le_rfl
  | cons req rest ih =>
    let new := req.answer ω :: prior
    have yes : transcriptEvent new ω = true :=
      Bool.and_eq_true_iff.mpr ⟨req.answer_passes ω, consistent⟩
    have newPos : TranscriptPositive trials new :=
      (independentTrials trials).mass_pos_of_positive_row _ member positive yes
    obtain ⟨apart, hRest⟩ := List.nodup_cons.mp (show
      (req.site :: rest.map CoordinateRequest.site).Nodup from distinct)
    have tailBound (ask : CoordinateRequest domain) (mem : ask ∈ rest) :
        (posterior trials new newPos).mass (fun ω => ask.test (ω ask.site)) ≤ cost ask := by
      have away : ask.site ≠ req.site := fun same =>
        apart (List.mem_map.mpr ⟨ask,mem,same⟩)
      have unchanged : transcriptCoordinate new ask.site = transcriptCoordinate prior ask.site := by
        funext a
        simp [new, transcriptCoordinate, CoordinateRequest.answer, away]
      have original := bound ask (List.mem_cons_of_mem _ mem)
      rw [posterior_coordinate_mass] at original ⊢
      simp only [mass_condition, unchanged]
      simpa only [mass_condition] using original
    have more := ih new newPos yes hRest tailBound
    change (posterior trials prior pos).mass (fun ω => req.test (ω req.site)) +
      (if cert : TranscriptPositive trials new then (scan next rest new cert).hitBudget ω else 0) ≤
      ((req :: rest).map cost).sum + _
    rw [dif_pos newPos, List.map_cons, List.sum_cons, Rat.add_assoc]
    exact add_le_add (bound req List.mem_cons_self) more

/-- A pass of full reveals costs at most the number of instructions.
The same bound holds for arbitrary requests or repeated coordinates. -/
theorem scan_hitBudget_le_length
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior)
    (schedule : List (CoordinateRequest domain)) (prior : List (CoordinateAnswer domain))
    (pos : TranscriptPositive trials prior) (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w)
    (consistent : transcriptEvent prior ω = true) :
    (scan next schedule prior pos).hitBudget ω ≤ (schedule.length : Rat) +
      (next (CoordinateRequest.record schedule prior ω)
        (CoordinateRequest.record_positive trials schedule prior ω member positive consistent)).hitBudget ω := by
  induction schedule generalizing prior with
  | nil =>
    simp only [scan, CoordinateRequest.record, List.length_nil, Nat.cast_zero, zero_add]
    exact le_rfl
  | cons req rest ih =>
    let new := req.answer ω :: prior
    have yes : transcriptEvent new ω = true :=
      Bool.and_eq_true_iff.mpr ⟨req.answer_passes ω, consistent⟩
    have newPos : TranscriptPositive trials new :=
      (independentTrials trials).mass_pos_of_positive_row _ member positive yes
    change (posterior trials prior pos).mass (fun ω => req.test (ω req.site)) +
      (if cert : TranscriptPositive trials new then (scan next rest new cert).hitBudget ω else 0) ≤
      ((rest.length + 1 : Nat) : Rat) + _
    rw [dif_pos newPos, Nat.cast_add, Nat.cast_one]
    have head := (posterior trials prior pos).mass_le_one (fun ω => req.test (ω req.site))
    have tail := ih new newPos yes
    change _ ≤ (rest.length : Rat) + 1 +
      (next (CoordinateRequest.record rest new ω)
        (CoordinateRequest.record_positive trials rest new ω member positive yes)).hitBudget ω
    linarith only [head, tail]

end QueryPlan

end

end WeakTotalColoring.AdaptiveExposure

