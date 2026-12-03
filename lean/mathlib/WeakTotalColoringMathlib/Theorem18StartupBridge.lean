import WeakTotalColoringMathlib.Theorem18DenseCompletion
import WeakTotalColoringMathlib.Theorem18SparseNarrowScores
import WeakTotalColoringMathlib.AuxiliaryDenseNeighbors

namespace WeakTotalColoring

open DenseAssignments Rainbow.PaletteSampling VirtualAuxiliary
open scoped Classical

universe u

theorem virtualProposalClock_positive (D : Nat) : 0 < virtualProposalClock D := by
  unfold virtualProposalClock
  omega

/-- The proof of Theorem 1.8 from the exact starting probability tests.
All deterministic geometry and subsequent choices are internal. -/
theorem theorem_1_8_of_startup_plan (scale J slackPower : Nat)
    (scaleLarge : 6560 ≤ scale) (slackScale : 32768*slackPower ≤ scale)
    (deep : 2 ≤ J) (errors : degreeErrorExponent 8 ≤ 8*J)
    (ε : Rat) (εpos : 0 < ε) (εsmall : ε ≤ 1)
    (startup : ∃ cutoff : Nat, ∀ D ≥ cutoff,
      ∀ {n : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
      (initial : BalancedPartitionCut partition regular (virtualProposalClock_positive D) ε (denseHeavyThreshold D scale+1))
      (prepared : NarrowPartition partition initial.coloring regular),
      ∃ P, Nonempty (SparsePrefixStartupPlan partition initial.coloring regular prepared initial.bits J
        (virtualProposalClock D) P slackPower)) :
    Theorem18.{u} := by
  obtain ⟨prefixCutoff,_,complete⟩ :=
    eventually_completed_sparse_prefix_of_plan scale J slackPower scaleLarge slackScale
  obtain ⟨probabilityCutoff,propose⟩ := startup
  apply theorem_1_8_of_completed_sparse_prefix scale J (by omega) deep errors ε εpos εsmall
    virtualProposalClock virtualProposalClock_positive
  refine ⟨max prefixCutoff probabilityCutoff,?_⟩
  intro D large n G partition regular initial prepared
  obtain ⟨_, ⟨plan⟩⟩ := propose D ((Nat.le_max_right _ _).trans large) initial prepared
  exact complete ((Nat.le_max_left _ _).trans large) partition initial.coloring regular prepared initial.bits plan
    initial.missingNeighbor

end WeakTotalColoring
