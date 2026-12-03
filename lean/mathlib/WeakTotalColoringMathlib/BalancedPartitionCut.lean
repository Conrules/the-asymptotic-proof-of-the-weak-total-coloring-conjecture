import WeakTotalColoringMathlib.BalancedColoringCut
import WeakTotalColoringMathlib.DenseCutTags
import WeakTotalColoringMathlib.NeutralMissingCounts
import WeakTotalColoringMathlib.VizingBridge

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets ColorCut CoordinateKempeMixing MixingPotentials NeutralSelection
open scoped Classical
noncomputable section

variable {n D M scale exponent : Nat} {G : Graph (Fin n)}

/-- The old edge coloring and first cut, together with their estimates
on the actual dense blocks and vertex neighborhoods. -/
structure BalancedPartitionCut (partition : DenseDecomposition G D scale exponent)
    (regular : G.Regular D) (timePositive : 0 < M) (ε : Rat) (light : Nat) where
  coloring : EdgeColoring G (Fin (D+1))
  bits : Fin n → Bool
  degree : 2 ≤ D
  cut : Section5CutGood coloring regular partition.cutTag (cutMissingCap 12000016 D) (cutError D) bits
  cutoff : (cutError D + (cutMissingCap 12000016 D : ℚ)/2)^4 ≤ 256*(D : ℚ)^3
  missingNeighbor : ∀ x c,
    ((neighbors G x).filter (fun y => coloring.missingColor regular y = c)).card ≤ cutMissingCap 12000016 D
  missingBlock : ∀ b c,
    ((partition.blocks b).filter (fun x => coloring.missingColor regular x = c)).card ≤ cutMissingCap 12000016 D
  lightMissing : ∀ b c, lightMissingFootprint coloring regular (partition.blocks b).toList light c ≤
    528*partition.radius+12000000*(max 1 light)*(D.log2+1)^4
  equalMissing : ∀ v, (equalMissingCount coloring regular v : Rat) ≤ (2+ε)*D
  auxiliary : ∀ x c, let f := auxiliaryComparison coloring timePositive degree x c
    |f bits - (RandomCut.law n).toReal.expectation f| < auxiliaryTolerance D

private theorem lightMissingFootprint_perm (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
    {S T : List (Fin n)} (perm : S.Perm T) (light : Nat) (c : Fin (D+1)) :
    lightMissingFootprint old regular S light c = lightMissingFootprint old regular T light c := by
  unfold lightMissingFootprint
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have h : G.degreeWithin S x = G.degreeWithin T x := perm.countP_eq (G.adj x)
  have membership : (x ∈ S) = (x ∈ T) := propext perm.mem_iff
  simp only [lightBoundaryWeight, h, membership]

private theorem boundary_factor (D : Nat) {size radius : Nat} (bounded : size ≤ 66*radius*D) :
    (1+1/logarithmicReserve D)^2*((size : ℚ)*uniformCoefficient D) ≤ 528*(radius : ℚ) := by
  let L := logarithmicReserve D
  have L1 : 1 ≤ L := by
    change (1 : ℚ) ≤ ((D.log2+1 : Nat) : ℚ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have L0 : 0 < L := by linarith only [L1]
  have f : (1+1/L)^2 ≤ 4 := by
    have inv : (1 : ℚ)/L ≤ 1 := (div_le_iff₀ L0).mpr (by simpa using L1)
    have base : (1 : ℚ)+1/L ≤ 2 := by linarith only [inv]
    exact (pow_le_pow_left₀ (by positivity) base 2).trans (by norm_num)
  have coeff0 : 0 ≤ uniformCoefficient D := by unfold uniformCoefficient; positivity
  have sizeR : (size : ℚ) ≤ 66*(radius : ℚ)*(D : ℚ) := by exact_mod_cast bounded
  have mass : (size : ℚ)*uniformCoefficient D ≤ 132*(radius : ℚ) := calc
    _ ≤ (66*(radius : ℚ)*(D : ℚ))*uniformCoefficient D :=
      mul_le_mul_of_nonneg_right sizeR coeff0
    _ = (66*(radius : ℚ))*((D : ℚ)*uniformCoefficient D) := by ring
    _ ≤ (66*(radius : ℚ))*2 :=
      mul_le_mul_of_nonneg_left (uniform_neighbor_mass_le_two D) (by positivity)
    _ = _ := by ring
  change (1+1/L)^2*((size : ℚ)*uniformCoefficient D) ≤ _
  exact (mul_le_mul f mass (by positivity) (by norm_num)).trans_eq (by ring)

/-- Use the actual block tags to run the old-color and cut construction
with one degree threshold for every finite regular graph. -/
theorem eventually_balanced_partition_cut (ε : Rat) (positive : 0 < ε) (small : ε ≤ 1) :
    ∃ cutoff : Nat, 128 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n M scale exponent : Nat} {G : Graph (Fin n)}
      (partition : DenseDecomposition G D scale exponent)
      (regular : G.Regular D) (_old : EdgeColoring G (Fin (D+1))) (timePositive : 0 < M) (light : Nat),
      Nonempty (BalancedPartitionCut partition regular timePositive ε light) := by
  obtain ⟨cutoff, large, choose⟩ := eventually_balanced_coloring_and_cut.{0,0} ε positive small
  refine ⟨cutoff, large, ?_⟩
  intro D hd n M scale exponent G partition regular old timePositive light
  have D2 : 2 ≤ D := (by decide : 2 ≤ 128).trans (large.trans hd)
  have size (b : partition.Index) : (partition.lists b).length ≤ 2*D := by
    rw [← partition.blocks_card b]
    exact (partition.blocks_size_linear D2 b).2
  obtain ⟨coloring, bits, cut, scales, neighborsBound, blocksBound, lightBound, eqMissing, auxiliaries⟩ :=
    choose D hd old regular timePositive D2 partition.cutTag (List.finRange partition.count) partition.lists light
      (List.nodup_finRange _) (fun b => (partition.quality b).nodup) size
      (fun b c ne x inside => partition.separated ne x inside)
  refine ⟨{
    coloring := coloring
    bits := bits
    degree := D2
    cut := cut
    cutoff := scales
    missingNeighbor := fun x c => ?_
    missingBlock := fun b c => ?_
    lightMissing := fun b c => ?_
    equalMissing := eqMissing
    auxiliary := auxiliaries }⟩
  · rw [← missingCount_neighbors_eq_card_filter]
    exact_mod_cast neighborsBound x c
  · rw [← missingCount_eq_card_filter]
    have tested : (fun x => decide (x ∈ partition.blocks b)) = (fun x => decide (x ∈ partition.lists b)) := by
      funext x
      exact decide_eq_decide.mpr (partition.mem_blocks b x)
    rw [tested]
    exact_mod_cast blocksBound b (List.mem_finRange b) c
  · have perm : (partition.blocks b).toList.Perm (partition.lists b) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (partition.quality b).nodup).mpr
        (fun x => Finset.mem_toList.trans (partition.mem_blocks b x))
    rw [lightMissingFootprint_perm coloring regular perm]
    have h := lightBound b (List.mem_finRange b) c
    have bound := boundary_factor D (partition.quality b).boundary
    have result : (lightMissingFootprint coloring regular (partition.lists b) light c : ℚ) ≤
        528*(partition.radius : ℚ)+12000000*((max 1 light : Nat) : ℚ)*((D.log2+1 : Nat) : ℚ)^4 :=
      h.trans (add_le_add bound le_rfl)
    exact_mod_cast result

/-- Construct the dense blocks, old edge coloring, and first cut from
the regular graph, uniformly in the size of its vertex type. -/
theorem eventually_decomposed_coloring_and_cut (scale exponent : Nat) (exponentPos : 0 < exponent)
    (fits : exponent ≤ scale) (ε : Rat) (positive : 0 < ε) (small : ε ≤ 1) :
    ∃ cutoff : Nat, 128 ≤ cutoff ∧ ∀ D ≥ cutoff, ∀ {n M : Nat} (G : Graph (Fin n)) (regular : G.Regular D)
      (timePositive : 0 < M) (light : Nat),
      ∃ partition : DenseDecomposition G D scale exponent,
        Nonempty (BalancedPartitionCut partition regular timePositive ε light) := by
  obtain ⟨decomposition, _, split⟩ := eventually_dense_decomposition.{0} scale exponent exponentPos fits
  obtain ⟨coloring, positiveCut, choose⟩ := eventually_balanced_partition_cut ε positive small
  refine ⟨max decomposition coloring, positiveCut.trans (Nat.le_max_right _ _), ?_⟩
  intro D hd n M G regular timePositive light
  obtain ⟨partition⟩ := split D ((Nat.le_max_left _ _).trans hd) G regular
  obtain ⟨old⟩ := exists_edgeColoring_succ G D (fun v => (regular v).le)
  exact ⟨partition, choose D ((Nat.le_max_right _ _).trans hd) partition regular old timePositive light⟩

end
end WeakTotalColoring.DenseAssignments
