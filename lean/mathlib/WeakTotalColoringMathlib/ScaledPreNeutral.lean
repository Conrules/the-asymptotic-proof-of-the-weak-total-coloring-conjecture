import WeakTotalColoringMathlib.NeutralCompletionScales
import WeakTotalColoringMathlib.NeutralResidualOutput

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection GraphFinsets ColorCut Rainbow.CutSampling Rainbow.PaletteSampling
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} [DecidableEq V] {G : Graph V} {D : Nat}

def pinnedSites (G : Graph V) (fixed : V → Option Bool) : Finset V :=
  G.vertices.toFinset.filter (fun x => (fixed x).isSome)

@[simp] theorem pinnedSites_card (G : Graph V) (fixed : V → Option Bool) :
    (pinnedSites G fixed).card = G.vertices.countP (fun x => (fixed x).isSome) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (G.vertices_nodup.filter _),
    List.toFinset_filter]
  congr 1

/-- The actual choices and balanced matrices after the moderate stage,
with the dyadic degree, footprint, and pin budgets for the last two
dense stages. -/
structure ScaledPreNeutral (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
    (B : Type w) (scale J C Cw Cm : Nat) where
  blocks : B → Finset V
  owner : V → B
  data : B → BlockData V (Fin (D+1))
  fixed : B → V → Option Bool
  earlier : Selection old
  sparseBit : V → Bool
  light : Nat
  rowLoss : Nat
  columnLoss : Nat
  exteriorLoss : Nat
  footprintLoss : Nat
  geometry : PreparedGeometry old regular earlier blocks owner data (cutMissingCap 12000016 D)
    light rowLoss columnLoss exteriorLoss footprintLoss
  owner_eq : ∀ b x, x ∈ blocks b → owner x = b
  headsInside : ∀ b, (data b).heads ⊆ blocks b
  covered : ∀ x, earlier.Domain x ∨ ∃ b, x ∈ (data b).rows
  clearHeads : ∀ b z, z ∈ (data b).heads → ∀ x, ¬ earlier.HasArc x z
  clearColors : ∀ b x c, (data b).allowed x c → allowedBy earlier x c
  sparseCrossing : ∀ x z, earlier.HasArc x z → (∀ b, x ∉ blocks b) → sparseBit x ≠ sparseBit z
  densePins : ∀ x z, earlier.HasArc x z → ∀ b, x ∈ blocks b →
    z ∈ blocks b ∧ ∃ a c, fixed b x = some a ∧ fixed b z = some c ∧ a ≠ c
  removed : ∀ b, D+1-(data b).colors.card ≤ C*finalReplayBudget D scale
  pins : ∀ b, G.vertices.countP (fun x => (fixed b x).isSome) ≤ C*finalReplayBudget D scale
  priorMissing : ∀ b, priorExteriorMissingScore (old.missingColor regular) earlier (blocks b) ≤
    C*finalReplayBudget D scale
  rowLossBound : rowLoss ≤ C*finalReplayBudget D scale
  footprintLossBound : footprintLoss ≤ C*finalReplayBudget D scale
  columnLossBound : (columnLoss : ℝ) ≤ initialWideError D J + ((C*finalReplayBudget D scale : Nat) : ℝ)
  exteriorLossBound : exteriorLoss ≤ finalWidth D scale Cw
  boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤ finalBoundaryBudget D scale Cm

namespace ScaledPreNeutral

variable {B : Type w} {old : EdgeColoring G (Fin (D+1))} {regular : G.Regular D}
variable {scale J C Cw Cm : Nat} (sys : ScaledPreNeutral old regular B scale J C Cw Cm)

theorem ready (margins : NeutralCompletionMargins D scale J C Cw) :
    Prepared old regular sys.earlier sys.blocks sys.owner sys.data (fun b => pinnedSites G (sys.fixed b))
      (cutMissingCap 12000016 D) sys.light sys.rowLoss sys.columnLoss sys.exteriorLoss sys.footprintLoss where
  geometry := sys.geometry
  ineligible b := by
    have pins : (pinnedSites G (sys.fixed b)).card ≤ C*finalReplayBudget D scale := by
      rw [pinnedSites_card]
      exact sys.pins b
    have count := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right (cutMissingCap 12000016 D) (sys.removed b)) pins) (sys.priorMissing b)
    have bad := (Nat.mul_le_mul_left 12 count).trans margins.eligibility
    have large := sys.geometry.rowsLower b
    omega

def residualBlocks (margins : NeutralCompletionMargins D scale J C Cw)
    (stage : ResidualStage sys.earlier sys.blocks sys.data denseNeutralActivationExponent
      (sys.rowLoss+sys.exteriorLoss) (sys.columnLoss+sys.footprintLoss)) :
    ResidualBlocks old B denseNeutralActivationExponent J
      (finalWidth D scale Cw) (finalReplayBudget D scale) (finalBoundaryBudget D scale Cm) := by
  let P := finalReplayBudget D scale
  let W := finalWidth D scale Cw
  let half := (matchingTolerance D denseNeutralActivationExponent J : ℝ)*(D : ℝ)/2000
  let full := (matchingTolerance D denseNeutralActivationExponent J : ℝ)*(D : ℝ)/1000
  have hHalf : half ≥ 0 := by
    have positive : 0 < matchingTolerance D denseNeutralActivationExponent J :=
      pow_pos (activationProbability_range D denseNeutralActivationExponent).1 _
    have rpos : (0 : ℝ) ≤ (matchingTolerance D denseNeutralActivationExponent J : ℝ) :=
      Rat.cast_nonneg.mpr positive.le
    dsimp only [half]
    positivity
  have halves : full = half+half := by dsimp only [full,half]; ring
  have compare : W ≤ Cw*P :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (dyadicDegreeRoot_pos D scale) (by omega))
  have polynomial {m : Nat} (cap : m ≤ 2*C+Cw+1) : ((m*P : Nat) : ℝ) ≤ half :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ cap)).trans margins.earlierLoss
  have beforeRow : ((sys.rowLoss+sys.exteriorLoss : Nat) : ℝ) ≤ half := by
    have sizes : sys.rowLoss+sys.exteriorLoss ≤ (C+Cw)*P := by
      simpa only [Nat.add_mul] using Nat.add_le_add sys.rowLossBound (sys.exteriorLossBound.trans compare)
    exact (Nat.cast_le.mpr sizes).trans (polynomial (by omega))
  have beforeColumn : ((sys.columnLoss+sys.footprintLoss : Nat) : ℝ) ≤ full := by
    have h : ((sys.columnLoss+sys.footprintLoss : Nat) : ℝ) ≤ initialWideError D J + ((2*C*P : Nat) : ℝ) := by
      have footprint : (sys.footprintLoss : ℝ) ≤ ((C*P : Nat) : ℝ) := Nat.cast_le.mpr sys.footprintLossBound
      push_cast at footprint ⊢
      have column := sys.columnLossBound
      push_cast at column
      linarith only [footprint, column]
    exact h.trans ((add_le_add margins.wideLoss (polynomial (by omega))).trans_eq halves.symm)
  have maxLoss : ((max (sys.rowLoss+sys.exteriorLoss) (sys.columnLoss+sys.footprintLoss) : Nat) : ℝ) ≤ full := by
    rw [Nat.cast_max]
    exact max_le (beforeRow.trans (by rw [halves]; exact le_add_of_nonneg_right hHalf)) beforeColumn
  have pins (b : B) : (G.vertices.countP (fun x => (sys.fixed b x).isSome) : ℝ) ≤ full :=
    (Nat.cast_le.mpr (sys.pins b)).trans ((polynomial (by omega)).trans
      (by rw [halves]; exact le_add_of_nonneg_right hHalf))
  have exterior : ((max W P : Nat) : ℝ) ≤ full := by
    have small : max W P ≤ (Cw+1)*P := by
      apply max_le
      · exact compare.trans (Nat.mul_le_mul_right _ (by omega))
      · simpa only [Nat.one_mul] using Nat.mul_le_mul_right P (show 1 ≤ Cw+1 by omega)
    exact (Nat.cast_le.mpr small).trans ((polynomial (by omega)).trans
      (by rw [halves]; exact le_add_of_nonneg_right hHalf))
  exact stage.toResidualBlocks sys.owner sys.fixed sys.sparseBit sys.geometry.disjoint sys.owner_eq
    sys.geometry.inside sys.headsInside sys.covered sys.geometry.fresh sys.clearHeads sys.clearColors
    sys.sparseCrossing sys.densePins sys.geometry.headsUpper maxLoss pins exterior
    (fun b x hx => (sys.geometry.exteriorLoss_le b x hx).trans sys.exteriorLossBound) sys.boundary

end ScaledPreNeutral

/-- Complete the neutral selection and the final dense matching from
the actual balanced post-moderate data. No small-loss, eligibility,
or entropy margins are additional hypotheses at this interface. -/
theorem eventually_totalColorable_of_scaled_preNeutral (scale J C Cw Cm : Nat)
    (size : 401 ≤ scale) (widthPos : 0 < Cw) (deep : 2 ≤ J)
    (errors : degreeErrorExponent denseNeutralActivationExponent ≤ denseNeutralActivationExponent*J) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {V : Type u} {B : Type w} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
      {G : Graph V} (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D),
      ScaledPreNeutral old regular B scale J C Cw Cm → TotalColorable G (D+3) := by
  obtain ⟨geometryDegree, geometryPos, neutral⟩ :=
    eventually_residual_stage.{u,w} denseNeutralActivationExponent 12000016 (by decide)
  obtain ⟨numericDegree, _, numeric⟩ := eventually_neutral_completion_margins scale J C Cw size
  obtain ⟨finishDegree, _, finish⟩ := eventually_totalColorable_of_scaled_residual_blocks.{u,w}
    denseNeutralActivationExponent J scale (scale-20) (2*scale-400) (scale-2) (scale-2) Cw Cm
    (by decide) deep errors (by omega) (by omega) (by omega) (by omega)
  refine ⟨max geometryDegree (max numericDegree finishDegree), geometryPos.trans_le (Nat.le_max_left ..), ?_⟩
  intro D large V B _ _ _ _ G old regular sys
  have geometryLarge := (Nat.le_max_left geometryDegree _).trans large
  have remaining := (Nat.le_max_right geometryDegree _).trans large
  have numericLarge := (Nat.le_max_left numericDegree _).trans remaining
  have finishLarge := (Nat.le_max_right numericDegree _).trans remaining
  have margins := numeric D numericLarge
  obtain ⟨stage⟩ := neutral D geometryLarge old regular sys.earlier sys.blocks sys.owner sys.data
    (fun b => pinnedSites G (sys.fixed b)) (cutMissingCap 12000016 D)
    sys.light sys.rowLoss sys.columnLoss sys.exteriorLoss sys.footprintLoss le_rfl (sys.ready margins)
  have W0 : 0 < finalWidth D scale Cw := Nat.mul_pos widthPos (Nat.pow_pos (dyadicDegreeRoot_pos D scale))
  exact finish D finishLarge old (sys.residualBlocks margins stage) (fun x => (regular x).le) W0 le_rfl le_rfl le_rfl

end
end WeakTotalColoring.DenseAssignments
