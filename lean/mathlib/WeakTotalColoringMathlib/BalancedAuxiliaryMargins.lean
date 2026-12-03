import WeakTotalColoringMathlib.BalancedPartitionCut
import WeakTotalColoringMathlib.Section5AuxiliaryScales

namespace WeakTotalColoring.DenseAssignments

open scoped Classical
open ColorCut VirtualAuxiliary GraphFinsets

noncomputable section

variable {n D M scale exponent : Nat} {G : Graph (Fin n)}
  {partition : DenseDecomposition G D scale exponent} {regular : G.Regular D}
  {m : 0 < M} {ε : Rat} {light : Nat}

/-- The auxiliary comparison on the same bits in a balanced partition cut,
with the homogeneous probability as reference. -/
theorem BalancedPartitionCut.auxiliary_homogeneous_error
    (initial : BalancedPartitionCut partition regular m ε light)
    (x : Fin n) (c : Fin (D+1)) :
    let baseline := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
      (le_trans (inverseDegreeMark_half initial.degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
    |auxiliaryComparison initial.coloring m initial.degree x c initial.bits - baseline| <
      auxiliaryTolerance D + (8 + 3*(cutMissingCap 12000016 D : ℝ)) / (D : ℝ) := by
  have absent (y : Fin n) (d : Fin (D+1)) :
      (cutMissingSites initial.coloring regular (cutNeighbors G y) d).length ≤ cutMissingCap 12000016 D := by
    rw [← colorPartner_fixed_neighbors_card initial.coloring d regular y]
    simpa only [colorPartner_eq_self_iff_missingColor initial.coloring d regular] using initial.missingNeighbor y d
  have error := auxiliaryComparison_mean_error initial.coloring regular initial.degree m absent x c
  let f := auxiliaryComparison initial.coloring m initial.degree x c
  let baseline := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
    (le_trans (inverseDegreeMark_half initial.degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
  change |f initial.bits - baseline| < _
  exact (abs_sub_le (f initial.bits) ((RandomCut.law n).toReal.expectation f) baseline).trans_lt
    (add_lt_add_of_lt_of_le (initial.auxiliary x c) error)

theorem eventually_balanced_partition_auxiliary_error (scale a : Nat) (room : 4*(a+1) ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n M exponent : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale exponent}
        {regular : G.Regular D} {m : 0 < M} {ε : Rat} {light : Nat}
        (initial : BalancedPartitionCut partition regular m ε light) (x : Fin n) (c : Fin (D+1)),
        let baseline := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
          (le_trans (inverseDegreeMark_half initial.degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
        |auxiliaryComparison initial.coloring m initial.degree x c initial.bits - baseline| <
          rootRate (dyadicDegreeRoot D scale) a := by
  obtain ⟨cutoff, positive, rate⟩ := eventually_auxiliary_comparison_error_le_rootRate scale 12000016 a room
  exact ⟨cutoff, positive, fun D large _ _ _ _ _ _ _ _ _ initial x c =>
    (initial.auxiliary_homogeneous_error x c).trans_le (rate D large)⟩

/-- The conditional auxiliary probability at each sparse vertex retains
the margin contributed by its missing pairs and dense-block neighbors. -/
theorem eventually_balanced_partition_auxiliary_sparse_margin (scale a : Nat)
    (room : 4*(a+1) ≤ scale) (gain : 400 < a) :
    ∃ cutoff : Nat, 16 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400}
        {regular : G.Regular D} {m : 0 < virtualProposalClock D} {ε : Rat} {light : Nat}
        (initial : BalancedPartitionCut partition regular m ε light) (x : Fin n) (c : Fin (D+1)),
        x ∈ partition.sparse →
        1-VirtualColoring.retentionLimit+(Real.exp (-8)/512)*
          (rootRate (dyadicDegreeRoot D scale) 400+
            ((neighbors G x \ partition.sparse).card:ℝ)/(D:ℝ)) ≤
          auxiliaryComparison initial.coloring m initial.degree x c initial.bits := by
  obtain ⟨errorCut, _, error⟩ := eventually_balanced_partition_auxiliary_error scale a room
  obtain ⟨marginCut, marginLarge, margin⟩ := eventually_sparse_auxiliary_margin_stable scale a (by omega) gain
  refine ⟨max errorCut marginCut, marginLarge.trans (Nat.le_max_right _ _), ?_⟩
  intro D large n G partition regular m ε light initial x c sparse
  have close := error D ((Nat.le_max_left _ _).trans large) initial x c
  exact margin D ((Nat.le_max_right _ _).trans large) partition regular m initial.degree x sparse
    (auxiliaryComparison initial.coloring m initial.degree x c initial.bits) close.le

end

end WeakTotalColoring.DenseAssignments
