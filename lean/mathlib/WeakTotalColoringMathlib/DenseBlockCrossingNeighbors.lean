import WeakTotalColoringMathlib.BalancedPartitionCut
import WeakTotalColoringMathlib.VirtualProposalKernel

namespace WeakTotalColoring.DenseAssignments.DenseDecomposition

noncomputable section
open scoped Classical
open GraphFinsets ColorCut VirtualColoring

variable {n D M scale exponent : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale exponent) (bits : Fin n → Bool)

def blockCrossingNeighbors (x : Fin n) (b : partition.Index) : Finset (Fin n) :=
  (neighbors G x ∩ partition.blocks b).filter (fun y => bits x ≠ bits y)

theorem mem_blockCrossingNeighbors (x y : Fin n) (b : partition.Index) :
    y ∈ partition.blockCrossingNeighbors bits x b ↔
      y ∈ crossingHeads G bits x ∧ y ∈ partition.blocks b := by
  simp only [blockCrossingNeighbors,Finset.mem_filter,Finset.mem_inter,mem_neighbors,mem_crossingHeads]
  tauto

theorem blockCrossingNeighbors_card_eq_starCount (x : Fin n) (b : partition.Index) :
    (partition.blockCrossingNeighbors bits x b).card =
      starCount x (cutSubset G partition.cutTag x (some (some b))) bits := by
  unfold starCount
  rw [← List.toFinset_card_of_nodup
    ((cutSubset_nodup partition.cutTag x (some (some b))).filter _)]
  congr 1
  ext y
  simp only [List.mem_toFinset,List.mem_filter,partition.cutSubset_block,bne_iff_ne,blockCrossingNeighbors,
    Finset.mem_filter]

variable {regular : G.Regular D} {timePositive : 0 < M} {ε : Rat} {light : Nat}

theorem blockCrossingNeighbors_balance
    (setup : BalancedPartitionCut partition regular timePositive ε light) (x : Fin n) (b : partition.Index) :
    |((partition.blockCrossingNeighbors setup.bits x b).card : ℝ) -
      ((neighbors G x ∩ partition.blocks b).card : ℝ)/2| ≤ (cutError D : ℝ) := by
  have compare := (setup.cut.1 x (some (some b))).le
  rw [← partition.blockCrossingNeighbors_card_eq_starCount setup.bits x b,partition.cutSubset_block_length x b]
    at compare
  have real := (Rat.cast_le (K := ℝ)).mpr compare
  push_cast at real
  exact real

theorem blockCrossingNeighbors_internal_lower
    (setup : BalancedPartitionCut partition regular timePositive ε light)
    (cutSmall : (cutError D : ℝ) ≤ (D : ℝ)/200) (x : Fin n) (b : partition.Index) (inside : x ∈ partition.blocks b) :
    (37/100 : ℝ)*(D : ℝ) ≤ (partition.blockCrossingNeighbors setup.bits x b).card := by
  have degree := partition.inside_exterior_degree_le regular b x inside
  have both := Finset.card_sdiff_add_card_inter (neighbors G x) (partition.blocks b)
  rw [neighbors_card,regular x] at both
  have enough : 3*D ≤ 4*(neighbors G x ∩ partition.blocks b).card := by omega
  have enoughReal : (3 : ℝ)*(D : ℝ) ≤ 4*((neighbors G x ∩ partition.blocks b).card : ℝ) := by
    exact_mod_cast enough
  have balance := (abs_le.mp (partition.blockCrossingNeighbors_balance setup x b)).1
  linarith only [enoughReal,balance,cutSmall]

end
end WeakTotalColoring.DenseAssignments.DenseDecomposition
