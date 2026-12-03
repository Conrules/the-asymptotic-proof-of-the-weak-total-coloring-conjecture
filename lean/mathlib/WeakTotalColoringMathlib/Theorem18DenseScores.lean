import WeakTotalColoringMathlib.Theorem18Prefix
import WeakTotalColoringMathlib.DenseModerateFeasibility
import WeakTotalColoringMathlib.ModerateStageOutput

namespace WeakTotalColoring

open PointChoices DenseAssignments NeutralSelection ColorCut
open scoped Classical BigOperators
noncomputable section

variable {n D scale J : Nat} {G : Graph (Fin n)}
variable {partition : DenseDecomposition G D scale 400} {old : EdgeColoring G (Fin (D+1))}
variable {regular : G.Regular D} {prepared : NarrowPartition partition old regular}
variable {bits : Fin n → Bool}
variable (sparse : CompletedSparsePrefix partition old regular prepared bits J)

theorem CompletedSparsePrefix.beforePairs_light (b : partition.Index) (c : Fin (D+1)) :
    selectionLightScore
      (beforePairs partition.blocks prepared.pairs (denseNarrowWidth D scale) (fun {b d} ne => partition.blocks_disjoint ne) sparse.narrow)
      (partition.blocks b) (fun x => exteriorWeight G (partition.blocks b) x ≤ denseHeavyThreshold D scale) c ≤
      2*finalReplayBudget D scale := by
  unfold beforePairs
  rw [selectionLightScore_merge]
  exact (Nat.add_le_add (sparse.sparseLight b c) (sparse.narrowLight b c)).trans_eq (by omega)

variable (paired : PairedStage sparse.narrow prepared.legal regular (denseHeavyThreshold D scale)
  (denseInitiallyModerateLoss D J) (finalReplayBudget D scale))
variable (moderate : ModerateStage sparse.narrow prepared.legal paired)

theorem spread_scores_after_moderate :
    let prior := beforeNeutral sparse.narrow prepared.legal paired.omitted (denseHeavyThreshold D scale)
      (denseInitiallyModerateLoss D J) paired.valid moderate.valid
    (∀ b, priorExteriorMissingScore (old.missingColor regular) prior (partition.blocks b) ≤
      4*finalReplayBudget D scale) ∧
    ∀ b c, selectionLightScore prior (partition.blocks b)
      (fun x => exteriorWeight G (partition.blocks b) x ≤ denseHeavyThreshold D scale) c ≤
        4*finalReplayBudget D scale := by
  let cap := denseHeavyThreshold D scale
  let loss := denseInitiallyModerateLoss D J
  let missing := old.missingColor regular
  let light (b : partition.Index) (x : Fin n) := exteriorWeight G (partition.blocks b) x ≤ cap
  let early := beforePairs partition.blocks prepared.pairs (denseNarrowWidth D scale)
    (fun {b d} ne => partition.blocks_disjoint ne) sparse.narrow
  let P := pairLayout partition.blocks prepared.pairs (denseNarrowWidth D scale)
    (fun {b d} ne => partition.blocks_disjoint ne) sparse.narrow prepared.legal paired.omitted
  let p := P.plan old early cap loss
  let chosenPairs := p.chosen early paired.valid
  let afterPairs := p.merge early paired.valid
  let m := moderateLayout sparse.narrow prepared.legal paired.omitted cap loss paired.valid
  let columns := m.plan old
  let chosenColumns := columns.chosen afterPairs moderate.valid
  let afterColumns := columns.merge afterPairs moderate.valid
  constructor
  · intro b
    have hP := P.chosen_priorMissingScore_eq old early cap loss paired.valid missing light b
    have hC := m.chosen_priorMissingScore_eq afterPairs moderate.valid missing light b
    have hPl : priorExteriorMissingScore missing chosenPairs (partition.blocks b) ≤ finalReplayBudget D scale :=
      hP.trans_le (paired.scores (.inr b))
    have hCl : priorExteriorMissingScore missing chosenColumns (partition.blocks b) ≤ finalReplayBudget D scale :=
      hC.trans_le (moderate.scores (.inr b))
    have hS := sparse.sparseMissing b
    have hN := sparse.narrowMissing b
    change priorExteriorMissingScore missing afterColumns (partition.blocks b) ≤ _
    have eq : priorExteriorMissingScore missing afterColumns (partition.blocks b) =
        priorExteriorMissingScore missing early (partition.blocks b)+
          priorExteriorMissingScore missing chosenPairs (partition.blocks b)+
            priorExteriorMissingScore missing chosenColumns (partition.blocks b) := by
      change priorExteriorMissingScore missing (afterPairs.merge _ _) _ = _
      rw [priorExteriorMissingScore_merge]
      change priorExteriorMissingScore missing (early.merge _ _) _+_ = _
      rw [priorExteriorMissingScore_merge]
    rw [eq]
    change priorExteriorMissingScore missing (sparse.selection.merge sparse.narrow.selection sparse.narrow.compatible_early) _+_+_ ≤ _
    rw [priorExteriorMissingScore_merge]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS hN) hPl) hCl).trans_eq (by omega)
  · intro b c
    have hP := P.chosen_lightFootprintScore_eq old early cap loss paired.valid missing light b c
    have hC := m.chosen_lightFootprintScore_eq afterPairs moderate.valid missing light b c
    have hPl : selectionLightScore chosenPairs (partition.blocks b) (light b) c ≤ finalReplayBudget D scale :=
      hP.trans_le (paired.scores (.inl (b,c)))
    have hCl : selectionLightScore chosenColumns (partition.blocks b) (light b) c ≤ finalReplayBudget D scale :=
      hC.trans_le (moderate.scores (.inl (b,c)))
    have hEarly := sparse.beforePairs_light b c
    change selectionLightScore afterColumns (partition.blocks b) (light b) c ≤ _
    have eq : selectionLightScore afterColumns (partition.blocks b) (light b) c =
        selectionLightScore early (partition.blocks b) (light b) c+
          selectionLightScore chosenPairs (partition.blocks b) (light b) c+
            selectionLightScore chosenColumns (partition.blocks b) (light b) c := by
      change selectionLightScore (afterPairs.merge _ _) _ _ _ = _
      rw [selectionLightScore_merge]
      change selectionLightScore (early.merge _ _) _ _ _+_ = _
      rw [selectionLightScore_merge]
    rw [eq]
    exact (Nat.add_le_add (Nat.add_le_add hEarly hPl) hCl).trans_eq (by omega)

end
end WeakTotalColoring
