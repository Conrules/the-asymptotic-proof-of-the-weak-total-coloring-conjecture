import WeakTotalColoringMathlib.Theorem18SparseStartupPlan
import WeakTotalColoringMathlib.SparseWeightedCompletion

namespace WeakTotalColoring

open PointChoices DenseAssignments NeutralSelection OptionTable SparseStartup GraphFinsets NarrowCells ColorCut
open scoped Classical BigOperators
noncomputable section

def narrowPrefixScoreBound (D scale boundary cap : Nat) : ℝ :=
  8*Real.exp 1*((2/((D/4 : Nat) : ℚ) : ℚ) : ℝ)*(boundary : ℝ) +
    4*((Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D)) : ℝ)+1)*(cap : ℝ)

def NarrowPrefixScoreInputs {n D scale : Nat} {G : Graph (Fin n)}
    (partition : DenseDecomposition G D scale 400) : Prop :=
  ∀ b, let boundary := (Layout.exteriorBoundary G (partition.blocks b)).card
    narrowPrefixScoreBound D scale boundary (prefixNarrowDegreeCap D scale) ≤ (finalReplayBudget D scale : ℝ) ∧
    narrowPrefixScoreBound D scale boundary (prefixMissingCap D) ≤ (finalReplayBudget D scale : ℝ)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 1400 in
/-- Obtain the concrete sparse and narrow prefix from the joint startup
plan, weighted option selection, and bounds on the narrow footprints. -/
theorem eventually_completed_sparse_prefix (scale J slackPower : Nat)
    (scaleLarge : 6560 ≤ scale) (slackScale : 32768*slackPower ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D : Nat} {G : Graph (Fin n)},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400)
        (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
        (prepared : NarrowPartition partition old regular) (bits : Fin n → Bool)
        {M P : Nat} (_plan : SparsePrefixStartupPlan partition old regular prepared bits J M P slackPower),
      (∀ x c, ((neighbors G x).filter (fun y => old.missingColor regular y = c)).card ≤ prefixMissingCap D) →
      NarrowPrefixScoreInputs partition →
      Nonempty (CompletedSparsePrefix partition old regular prepared bits J) := by
  let C := denseBoundaryConstant scale
  have scale0 : 0 < scale := by omega
  have s400 : 400 ≤ scale := by omega
  have s8 : 8 ≤ scale := by omega
  obtain ⟨chooseCut,choose0,chooser⟩ := eventually_complete_sparse_with_scores.{0} scale C 5 slackPower scaleLarge slackScale
  obtain ⟨degreeCut,_,degrees⟩ := eventually_blockRestrictions_bounds.{0} scale 100 20 C (8*J+3)
    (by decide) (by decide) (by decide) (by omega)
  obtain ⟨rootCut,_,rootBound⟩ := eventually_dyadicDegreeRoot_ge scale 2 scale0
  let logCut : Nat := 12000016
  let cutoff := max (max chooseCut degreeCut) (max rootCut (2^logCut))
  refine ⟨cutoff,choose0.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n D G enough partition old regular prepared bits M P plan missingBound narrowNumeric
  let R := denseSparseRestrictions partition old J
  let L := prepared.layout partition old regular
  let r := dyadicDegreeRoot D scale
  let light := prefixLight partition
  let missing := old.missingColor regular
  let absent := old.missingColor_isMissing regular
  let tests : Finset (partition.Index × SparseScore (D+1)) := Finset.univ ×ˢ footprintScores D
  have degree (x : Fin n) : G.degree x ≤ D := (regular x).le
  have chooseReady : chooseCut ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans enough)
  have degreeReady : degreeCut ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans enough)
  have rootReady : rootCut ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans enough)
  have D0 : 0 < D := choose0.trans_le chooseReady
  have r2 : 2 ≤ r := rootBound D rootReady
  have r0 : 0 < r := by omega
  have logDegree : 2^logCut ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans enough)
  have hlog : logCut ≤ D.log2 := (Nat.le_log2 D0.ne').mpr logDegree
  have apart : ∀ ⦃b b' : partition.Index⦄, b ≠ b' → Disjoint (partition.blocks b) (partition.blocks b') :=
    fun ⦃_ _⦄ h => partition.blocks_disjoint h
  have sourceDegree : ∀ x, (R.sourceGraph G).degree x ≤ 2*D := by
    exact (degrees D degreeReady old partition.blocks partition.sparse regular (fun ⦃_ _⦄ h => apart h)
      (partition_boundary_scaled partition D0 s400)).2.2.2.2.2.1
  have lightDegree (b : partition.Index) (x : Fin n) (sx : x ∈ R.sparse) (lit : light b x) :
      (neighbors G x ∩ L.block b).card ≤ denseHeavyThreshold D scale := by
    have outside : x ∉ partition.blocks b := (partition.mem_sparse x).mp sx b
    simpa only [light,prefixLight,exteriorWeight,if_pos outside,L,NarrowPartition.layout_block] using lit
  have miss0 : 0 < prefixMissingCap D := by unfold prefixMissingCap cutMissingCap; positivity
  have missLe : prefixMissingCap D ≤ (D.log2+1)^5 := by
    unfold prefixMissingCap cutMissingCap
    have h : 12000016 ≤ D.log2+1 := (show 12000016 ≤ D.log2 from hlog).trans (by omega)
    exact (Nat.mul_le_mul_right _ h).trans_eq (by rw [pow_succ (D.log2+1) 4,mul_comm])
  have light0 : 0 < denseHeavyThreshold D scale := pow_pos r0 _
  have lightLe : denseHeavyThreshold D scale*r^20 ≤ (C+1)*D := by
    change r^(scale-20)*r^20 ≤ (C+1)*D
    rw [← pow_add,show scale-20+20=scale by omega]
    exact (dyadicDegreeRoot_power_bounds D0 scale0).1.trans
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right D (show 1 ≤ C+1 by omega))
  obtain ⟨startup,early⟩ := plan.exists_prepared partition old regular prepared bits J D0
  obtain ⟨completion,proper,bans,scores⟩ := chooser chooseReady degree sourceDegree plan.quotaLower
    plan.slackLower plan.slackUpper startup light tests (prefixMissingCap D) (denseHeavyThreshold D scale)
    (fun ⦃_ _⦄ h => apart h) (partition_sparseBoundary_weighted partition D0 s400)
    missingBound lightDegree miss0 missLe light0 lightLe
  let selection := completion.selection
  have outside (x : Fin n) (hx : selection.Domain x) (b : partition.Index) :
      x ∉ L.block b := (partition.mem_sparse x).mp ((completion.domain x).mp hx) b
  let narrow := startup.narrow.withCompletedSparse selection completion.compatible_narrow outside
  have sameNarrow : narrow.selection = startup.narrow.selection :=
    startup.narrow.withCompletedSparse_selection selection completion.compatible_narrow outside
  have score (b : partition.Index) (kind : SparseScore (D+1)) :
      sparseSelectionScore selection (partition.blocks b) (light b) missing kind ≤ finalReplayBudget D scale := by
    have mem : (b,kind) ∈ tests := Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_footprintScores _⟩
    have oldBound := early b kind
    have lateBound : r^(scale-8) ≤ r^(scale-3) := Nat.pow_le_pow_right r0 (by omega)
    exact (scores (b,kind) mem).trans ((Nat.add_le_add oldBound lateBound).trans
      (replayBudget_ge_two_early_scores r2 (by omega)))
  refine ⟨⟨selection,completion.domain,completion.crosses,fun x y c => proper,
    fun x c => bans,narrow,?_,?_,?_,?_,?_⟩⟩
  · intro b
    have eq : sparseHeads partition.blocks (sparse := selection) b =
        (partition.blocks b).filter (fun z => ∃ x, selection.HasArc x z) := by
      ext x
      simp only [sparseHeads,Finset.mem_filter]
    rw [eq]
    exact (sparseHeads_card_le_score selection (partition.blocks b) (light b) missing).trans (score b .incomingHead)
  · intro b c
    exact (sparseSelectionScore_light_eq selection (partition.blocks b) (light b) missing c (fun x h => outside x h b)).trans_le
      (score b (.lightColor c))
  · intro b
    exact (sparseSelectionScore_missing_eq selection (partition.blocks b) (light b) missing (fun x h => outside x h b)).trans_le
      (score b .missingColor)
  · intro b c
    change selectionLightScore narrow.selection (partition.blocks b) (light b) c ≤ _
    rw [sameNarrow]
    refine (lightScore_le_exteriorColorSources startup.narrow.selection (partition.blocks b) (light b) c).trans ?_
    have h := startup.scores.2.1 b c
    have cap := (narrowNumeric b).1
    unfold narrowPrefixScoreBound at cap
    rw [prepared.layout_block partition old regular b] at h
    have there := h.trans cap
    unfold exteriorColorSources
    exact_mod_cast there
  · intro b
    change priorExteriorMissingScore missing narrow.selection (L.block b) ≤ _
    rw [sameNarrow, startup.narrow.priorMissingScore_eq missing b]
    have h := startup.scores.2.2 b
    have cap := (narrowNumeric b).2
    unfold narrowPrefixScoreBound at cap
    rw [prepared.layout_block partition old regular b] at h
    change startup.narrow.missingFootprint (old.missingColor regular) b ≤ finalReplayBudget D scale
    exact_mod_cast h.trans cap

end

end WeakTotalColoring
