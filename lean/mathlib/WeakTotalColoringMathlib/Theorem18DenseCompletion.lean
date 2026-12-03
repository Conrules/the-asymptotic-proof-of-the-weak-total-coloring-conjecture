import WeakTotalColoringMathlib.Theorem18Placements
import WeakTotalColoringMathlib.Theorem18OldFootprint
import WeakTotalColoringMathlib.PreNeutralAssembly
import WeakTotalColoringMathlib.FiniteRegularReduction

namespace WeakTotalColoring

open DenseAssignments NeutralSelection PointChoices GraphFinsets ColorCut Rainbow.PaletteSampling
open scoped Classical BigOperators
noncomputable section

theorem eventually_totalColorable_of_completed_sparse_prefix (scale J : Nat)
    (fit : 401 ≤ scale) (deep : 2 ≤ J) (errors : degreeErrorExponent 8 ≤ 8*J) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff, ∀ {n M : Nat} {G : Graph (Fin n)}
      {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
      {timePositive : 0 < M} {ε : Rat}
      (initial : BalancedPartitionCut partition regular timePositive ε (denseHeavyThreshold D scale+1))
      {prepared : NarrowPartition partition initial.coloring regular},
      CompletedSparsePrefix partition initial.coloring regular prepared initial.bits J → TotalColorable G (D+3) := by
  let C := denseBoundaryConstant scale
  have kpos : 1 ≤ 8*J+3 := by omega
  obtain ⟨arithmetic,ap,available⟩ := eventually_availability_scales scale C (8*J+3) fit kpos
  obtain ⟨stages,_,placements⟩ := eventually_pair_moderate_placement scale J fit
  obtain ⟨footprints,_,oldLight⟩ := eventually_old_light_footprint_fit scale fit
  obtain ⟨finishDegree,_,finish⟩ := eventually_totalColorable_of_scaled_preNeutral.{0,0}
    scale J 16 2 C fit (by decide) deep errors
  let cutoff := max (max arithmetic stages) (max footprints finishDegree)
  refine ⟨cutoff,ap.trans_le ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)),?_⟩
  intro D large n M G partition regular timePositive ε initial prepared sparse
  by_cases blockExists : Nonempty partition.Index
  · let default := Classical.choice blockExists
    have left : max arithmetic stages ≤ D := (Nat.le_max_left _ _).trans large
    have right : max footprints finishDegree ≤ D := (Nat.le_max_right _ _).trans large
    have numerical := available D ((Nat.le_max_left _ _).trans left)
    obtain ⟨paired,moderateCount,⟨moderate⟩⟩ := placements D ((Nat.le_max_right _ _).trans left)
      sparse initial.missingNeighbor initial.missingBlock
    let r := dyadicDegreeRoot D scale
    let L := finalReplayBudget D scale
    let H := denseHeavyThreshold D scale
    have r0 : 0 < r := dyadicDegreeRoot_pos D scale
    have Dpos : 0 < D := by have h := initial.degree; omega
    have missingSmall : cutMissingCap 12000016 D ≤ L :=
      numerical.missing.trans (Nat.pow_le_pow_right r0 (by omega))
    have highLight : densePairThreshold D scale ≤ H := Nat.pow_le_pow_right r0 (by omega)
    have highWidth : densePairThreshold D scale ≤ finalWidth D scale 2 := by
      change densePairThreshold D scale ≤ 2*H
      exact highLight.trans (by omega)
    have near (b : partition.Index) : D+1 ≤ (partition.blocks b).card+L :=
      (partition_size_scaled partition b).1.trans (Nat.add_le_add_left numerical.gap _)
    have pairCount (b : partition.Index) : (prepared.pairs b).card ≤ L :=
      (prepared.pairCount b).trans numerical.pairs
    have narrowCount (b : partition.Index) :
        (narrowFor (old := initial.coloring) partition.blocks prepared.pairs (denseNarrowWidth D scale)
          (fun {b d} ne => partition.blocks_disjoint ne)).need b ≤ L :=
      (prepared.narrowCount b).trans numerical.narrow
    obtain ⟨missingScores,lightScores⟩ := spread_scores_after_moderate sparse paired moderate
    have enough (b : partition.Index) : (partition.blocks b).card ≤ (prepared.pairs b).card+(D+1) := by
      simpa only [Nat.add_assoc] using prepared.enoughColors b
    have boundary (b : partition.Index) :
        (∑ x ∈ G.vertices.toFinset, exteriorWeight G (partition.blocks b) x) ≤ finalBoundaryBudget D scale C := by
      rw [exteriorWeight_sum_boundary]
      exact partition_boundary_scaled partition Dpos (by omega) b
    let result := scaledPreNeutral_of_placements (J := J) (scale := scale) (Cw := 2) (Cm := C)
      sparse.narrow prepared.legal paired moderate.valid moderate.complete rfl
      (partition.owner default) (partition.owner_eq default) initial.bits sparse.crosses
      (fun x hx => (sparse.domain x).mpr ((partition.mem_sparse x).mpr hx))
      numerical.belowDegree near (fun b => (partition.blocks_size_linear initial.degree b).2) enough
      pairCount narrowCount moderateCount sparse.sparseHeads missingSmall
      (fun x => initial.missingNeighbor x (initial.coloring.missingColor regular x)) initial.missingBlock
      (oldLight D ((Nat.le_max_left _ _).trans right) initial)
      prepared.covered highLight numerical.exterior highWidth (denseInitiallyModerateLoss_cast_le D J)
      missingScores lightScores boundary
    exact finish D ((Nat.le_max_right _ _).trans right) initial.coloring regular result
  · exact sparse.selection.colorable_of_cover_and_cut
      (fun x => (sparse.domain x).mpr ((partition.mem_sparse x).mpr
        (fun b _ => False.elim (blockExists ⟨b⟩)))) initial.bits sparse.crosses

/-- The graph-uniform construction from regular extension through the
final total coloring, with the sparse sampling and rounding stage as
its remaining input. -/
theorem theorem_1_8_of_completed_sparse_prefix.{u} (scale J : Nat)
    (fit : 401 ≤ scale) (deep : 2 ≤ J) (errors : degreeErrorExponent 8 ≤ 8*J)
    (ε : Rat) (εpos : 0 < ε) (εsmall : ε ≤ 1)
    (time : Nat → Nat) (timePos : ∀ D, 0 < time D)
    (sparseStage : ∃ cutoff : Nat, ∀ D ≥ cutoff, ∀ {n : Nat} {G : Graph (Fin n)}
      {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
      (initial : BalancedPartitionCut partition regular (timePos D) ε (denseHeavyThreshold D scale+1))
      (prepared : NarrowPartition partition initial.coloring regular),
      Nonempty (CompletedSparsePrefix partition initial.coloring regular prepared initial.bits J)) :
    Theorem18.{u} := by
  obtain ⟨graphDegree,g128,graphStage⟩ := eventually_decomposed_coloring_and_cut scale 400 (by decide)
    (by omega) ε εpos εsmall
  obtain ⟨prepareDegree,_,prepareStage⟩ := eventually_prepare_partition_narrow scale fit
  obtain ⟨sparseDegree,selectSparse⟩ := sparseStage
  obtain ⟨denseDegree,_,denseStage⟩ := eventually_totalColorable_of_completed_sparse_prefix scale J fit deep errors
  let cutoff := max (max graphDegree prepareDegree) (max sparseDegree denseDegree)
  have positive : 0 < cutoff := (by decide : 0 < 128).trans_le
    (g128.trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))
  refine theorem_1_8_of_fin_regular_case cutoff positive ?_
  intro n G D large regular
  have left : max graphDegree prepareDegree ≤ D := (Nat.le_max_left _ _).trans large
  have right : max sparseDegree denseDegree ≤ D := (Nat.le_max_right _ _).trans large
  obtain ⟨partition,⟨initial⟩⟩ := graphStage D ((Nat.le_max_left _ _).trans left)
    G regular (timePos D) (denseHeavyThreshold D scale+1)
  obtain ⟨prepared⟩ := prepareStage D ((Nat.le_max_right _ _).trans left)
    partition initial.coloring regular initial.missingNeighbor
  obtain ⟨sparse⟩ := selectSparse D ((Nat.le_max_left _ _).trans right) initial prepared
  exact denseStage D ((Nat.le_max_right _ _).trans right) initial sparse

end
end WeakTotalColoring
