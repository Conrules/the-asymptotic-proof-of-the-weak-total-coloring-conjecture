import WeakTotalColoringMathlib.OptionExposureDesign

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n)) (test : NarrowingTest n q)

def narrowingDesign : A.ExposureDesign :=
  ⟨A.testedAcceptances J test, A.testedHeads J test, A.testedColors J test⟩

abbrev narrowingReadHistory (ω : A.RoundCoordinates) : List (CoordinateAnswer A.roundDomain) :=
  A.exposureHistory J (A.narrowingDesign J test) ω

abbrev narrowingExposurePlan (trials : Trials A.roundDomain) : QueryPlan trials [] :=
  A.exposurePlan J (A.narrowingDesign J test) trials

theorem narrowingExposurePlan_terminal (trials : Trials A.roundDomain) (ω : A.RoundCoordinates)
    {w : ℚ} (supported : (ω,w) ∈ (independentTrials trials).support) (positive : 0 < w) :
    (A.narrowingExposurePlan J test trials).terminalTranscript ω = A.narrowingReadHistory J test ω :=
  A.exposurePlan_terminal J (A.narrowingDesign J test) trials ω supported positive

/-- Any completion of the valid exposure transcript has the same
narrowing statistic. -/
theorem narrowingReadHistory_determines (ω v : A.RoundCoordinates)
    (consistent : transcriptEvent (A.narrowingReadHistory J test ω) v = true) :
    A.statistic J (A.readNarrowingDraw v) test = A.statistic J (A.readNarrowingDraw ω) test := by
  obtain ⟨accept,heads,colors⟩ := A.exposureHistory_reads J (A.narrowingDesign J test) ω v consistent
  symm
  unfold statistic
  apply Finset.sum_congr rfl
  intro e em
  have flag := A.testFlag_agrees J test e (A.readNarrowingDraw ω) (A.readNarrowingDraw v)
    (fun f hf => accept f (Finset.mem_biUnion.mpr ⟨e,em,hf⟩))
    (fun y hy => heads y (Finset.mem_biUnion.mpr ⟨e,em,hy⟩))
    (fun f hf => colors f (Finset.mem_biUnion.mpr ⟨e,em,hf⟩))
  rw [flag]

end

end WeakTotalColoring.OptionTable
