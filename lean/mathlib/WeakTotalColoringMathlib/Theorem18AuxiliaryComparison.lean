import WeakTotalColoringMathlib.BalancedAuxiliaryMargins
import WeakTotalColoringMathlib.Theorem18StartupParameters

namespace WeakTotalColoring

open DenseAssignments ColorCut VirtualAuxiliary
open scoped Classical

noncomputable section

/-- The conditional auxiliary probability for the actual initial cut is
uniformly close to the homogeneous occupancy used in the startup plan. -/
theorem eventually_prefix_auxiliary_cut_comparison (scale a : Nat) (room : 4*(a+1) ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400}
        {regular : G.Regular D} {m : 0 < virtualProposalClock D} {ε : Rat} {light : Nat}
        (initial : BalancedPartitionCut partition regular m ε light) (x : Fin n) (c : Fin (D+1)),
        |auxiliaryComparison initial.coloring m initial.degree x c initial.bits -
          prefixAuxiliaryOccupancy (D := D) G x| ≤ rootRate (dyadicDegreeRoot D scale) a := by
  obtain ⟨cutoff, positive, approximate⟩ := eventually_balanced_partition_auxiliary_error scale a room
  refine ⟨cutoff, positive, ?_⟩
  intro D large n G partition regular m ε light initial x c
  exact (approximate D large initial x c).le

end

end WeakTotalColoring
