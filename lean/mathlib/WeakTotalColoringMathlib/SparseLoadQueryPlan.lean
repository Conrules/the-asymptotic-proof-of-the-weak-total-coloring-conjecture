import WeakTotalColoringMathlib.SparseLoadExposure
import WeakTotalColoringMathlib.VirtualExposurePlan
import WeakTotalColoringMathlib.VirtualExposureBudget

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure FiniteProbability VirtualColoring GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (sources heads : Finset (Fin n)) (colors : Finset (Fin n×Fin (D+1)))
variable (trials : Trials (OptionCoordinate G bits D M P))

def loadArtificialPass (prior : List (CoordinateAnswer (OptionCoordinate G bits D M P)))
    (pos : TranscriptPositive trials prior) : QueryPlan trials prior :=
  let a := transcriptCompletion trials prior pos
  QueryPlan.scan (fun _ hp => .stop hp)
    (groupedSchedule trials (artificialRequest old R bits sources a) Finset.univ prior) prior pos

def loadPlan : QueryPlan trials [] :=
  (loadExposureDesign (G := G) R missing sources heads colors).planThen old bits
    (optionRawProjection bits) trials (loadArtificialPass old R bits sources trials)

@[simp] theorem loadPlan_law : (loadPlan old R missing bits sources heads colors trials).law =
    independentTrials trials := posterior_nil trials _

def loadHistory (a : OptionSample G bits D M P) : List (CoordinateAnswer (OptionCoordinate G bits D M P)) :=
  let design := loadExposureDesign (G := G) R missing sources heads colors
  let prior := design.history old bits (optionRawProjection bits) trials a
  CoordinateRequest.record (groupedSchedule trials (artificialRequest old R bits sources a) Finset.univ prior) prior a

theorem load_first_two_passes_pass (a : OptionSample G bits D M P) :
    transcriptEvent ((loadExposureDesign (G := G) R missing sources heads colors).history old bits
      (optionRawProjection bits) trials a) a = true := by
  let design := loadExposureDesign (G := G) R missing sources heads colors
  exact CoordinateRequest.record_passes _ _ _ (design.firstRecord_passes old bits (optionRawProjection bits) trials a)

theorem artificialRequest_completion (a : OptionSample G bits D M P)
    (prior : List (CoordinateAnswer (OptionCoordinate G bits D M P)))
    (same : prior = (loadExposureDesign (G := G) R missing sources heads colors).history old bits
      (optionRawProjection bits) trials a) (positive : TranscriptPositive trials prior) :
    artificialRequest old R bits sources (transcriptCompletion trials prior positive) =
      artificialRequest old R bits sources a := by
  subst prior
  let design := loadExposureDesign (G := G) R missing sources heads colors
  have first := (design.history_reads old bits (optionRawProjection bits) trials a
    (transcriptCompletion trials _ positive) (transcriptCompletion_passes trials _ positive)).1
  funext i w
  exact artificialRequest_agrees old R missing bits a _ first i w

theorem loadPlan_terminal (a : OptionSample G bits D M P) {w : Rat}
    (supported : (a,w) ∈ (independentTrials trials).support) (positive : 0<w) :
    (loadPlan old R missing bits sources heads colors trials).terminalTranscript a =
      loadHistory old R missing bits sources heads colors trials a := by
  let design := loadExposureDesign (G := G) R missing sources heads colors
  let history := design.history old bits (optionRawProjection bits) trials a
  let next := loadArtificialPass old R bits sources trials
  have firstPasses := design.planThen_terminal old bits (optionRawProjection bits) trials next a supported positive
  change (loadPlan old R missing bits sources heads colors trials).terminalTranscript a =
    (next history _).terminalTranscript a at firstPasses
  rw [firstPasses]
  unfold next loadArtificialPass
  dsimp only
  rw [artificialRequest_completion old R missing bits sources heads colors trials a history rfl]
  rw [QueryPlan.scan_terminalTranscript _ _ _ _ a supported positive
    (load_first_two_passes_pass old R missing bits sources heads colors trials a)]
  rfl

theorem loadHistory_reads (a b : OptionSample G bits D M P)
    (passes : transcriptEvent (loadHistory old R missing bits sources heads colors trials a) b=true) :
    let design := loadExposureDesign (G := G) R missing sources heads colors
    design.PrimaryAgreement old bits (optionRawProjection bits) a b ∧
      design.SecondaryAgreement old bits (optionRawProjection bits) a b ∧
      ArtificialAgreement old R bits sources a b := by
  let design := loadExposureDesign (G := G) R missing sources heads colors
  let prior := design.history old bits (optionRawProjection bits) trials a
  have earlier := CoordinateRequest.record_contains_prior _ prior a b passes
  have h := design.history_reads old bits (optionRawProjection bits) trials a b earlier
  refine ⟨h.1,h.2,fun i => ?_⟩
  exact groupedSchedule_reads trials (artificialRequest old R bits sources a) Finset.univ prior a b
    (load_first_two_passes_pass old R missing bits sources heads colors trials a) passes (Finset.mem_univ _)

theorem loadPlan_hitBudget (a : OptionSample G bits D M P) {w : Rat}
    (supported : (a,w) ∈ (independentTrials trials).support) (positive : 0<w) :
    let design := loadExposureDesign (G := G) R missing sources heads colors
    (loadPlan old R missing bits sources heads colors trials).hitBudget a ≤
      8*(∑ i, (trials i).mass (design.primaryTest old bits (optionRawProjection bits) i)) +
      8*(∑ i, (trials i).mass (design.secondTest old bits (optionRawProjection bits) a i)) +
      8*(∑ i, (trials i).mass (artificialRequest old R bits sources a i)) := by
  let design := loadExposureDesign (G := G) R missing sources heads colors
  let history := design.history old bits (optionRawProjection bits) trials a
  let next := loadArtificialPass old R bits sources trials
  have total := design.planThen_hitBudget old bits (optionRawProjection bits) trials next a supported positive
  have empty (i : Fin n) : (trials i).mass (transcriptCoordinate [] i) = 1 := by
    change (trials i).mass (fun _ => true)=1
    rw [mass_const]
    rfl
  have firstMass (i : Fin n) (unresolved : ¬CoordinateResolved (design.firstRecord old bits (optionRawProjection bits) trials a) i) :
      1-1/8 ≤ (trials i).mass (transcriptCoordinate (design.firstRecord old bits (optionRawProjection bits) trials a) i) :=
    groupedSchedule_preserves_mass trials (design.primaryTest old bits (optionRawProjection bits)) Finset.univ [] a i 1
      (fun _ => (empty i).ge) unresolved
  have secondMass (i : Fin n) (unresolved : ¬CoordinateResolved history i) :
      1/2 ≤ (trials i).mass (transcriptCoordinate history i) := by
    have h := groupedSchedule_preserves_mass trials (design.secondTest old bits (optionRawProjection bits) a)
      Finset.univ (design.firstRecord old bits (optionRawProjection bits) trials a) a i (1-1/8)
      (firstMass i) unresolved
    exact (by norm_num : (1/2:Rat) ≤ 1-1/8-1/8).trans h
  have hpos := design.history_positive old bits (optionRawProjection bits) trials a supported positive
  have hThird := QueryPlan.grouped_pass_budget trials (artificialRequest old R bits sources a)
    (fun _ h => .stop h) Finset.univ history hpos a supported positive
    (load_first_two_passes_pass old R missing bits sources heads colors trials a) (fun i _ => secondMass i)
  have passCap : (next history hpos).hitBudget a ≤ 8*(∑ i, (trials i).mass (artificialRequest old R bits sources a i)) := by
    unfold next loadArtificialPass
    dsimp only
    rw [artificialRequest_completion old R missing bits sources heads colors trials a history rfl]
    change _ ≤ _+(0:Rat) at hThird
    simpa only [add_zero] using hThird
  change (loadPlan old R missing bits sources heads colors trials).hitBudget a ≤ _ + (_+(next history hpos).hitBudget a) at total
  linarith only [total,passCap]

omit missing heads colors in
theorem artificial_mass_sum_le (a : OptionSample G bits D M P) (bound : Nat) {ρ : Rat}
    (rho0 : 0≤ρ) (added : ∀ x, (R.artificialNeighbors (G := G) x).card≤bound)
    (color : ∀ i c, (trials i).mass
      (fun w => decide (drawnColor old bits i (optionRawProjection bits i w)=c))≤ρ) :
    (∑ i, (trials i).mass (artificialRequest old R bits sources a i)) ≤
      (sources.card:Rat)*((bound:Rat)*ρ) := by
  let test (i x : Fin n) (w : OptionCoordinate G bits D M P i) :=
    decide (R.Artificial (G := G) x i ∧
      drawnColor old bits x (rawOf bits a x)=drawnColor old bits i (optionRawProjection bits i w))
  have atSite (i : Fin n) : (trials i).mass (artificialRequest old R bits sources a i) ≤
      ∑ x ∈ sources, (trials i).mass (test i x) := by
    refine ((trials i).mass_mono (b := fun w => decide (∃ x ∈ sources, test i x w=true)) ?_).trans
      (mass_decide_exists_le (trials i) sources (test i) _)
    intro w yes
    obtain ⟨x,mem,edge,eq⟩ := of_decide_eq_true yes
    exact decide_eq_true ⟨x,mem,decide_eq_true ⟨edge,eq⟩⟩
  have fromSite (x : Fin n) : (∑ i, (trials i).mass (test i x)) ≤ (bound:Rat)*ρ := by
    apply sum_masked_mass_le trials (R.artificialNeighbors (G := G) x) (fun i => test i x)
      (added x) rho0
    · intro i notNeighbor
      funext w
      apply decide_eq_false
      intro h
      exact notNeighbor (Finset.mem_filter.mpr ⟨h.1.2.1,h.1⟩)
    · intro i _
      refine ((trials i).mass_mono (b := fun w => decide (drawnColor old bits i (optionRawProjection bits i w)=
        drawnColor old bits x (rawOf bits a x))) ?_).trans (color i _)
      intro w hit
      exact decide_eq_true (of_decide_eq_true hit).2.symm
  refine (Finset.sum_le_sum fun i _ => atSite i).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun x _ => fromSite x).trans_eq (by simp)

end
end WeakTotalColoring.SparseStartup
