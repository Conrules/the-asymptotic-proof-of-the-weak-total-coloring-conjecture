import WeakTotalColoringMathlib.ScaledPreNeutral
import WeakTotalColoringMathlib.PreNeutralGeometry
import WeakTotalColoringMathlib.DensePairFeasibility
import WeakTotalColoringMathlib.NeutralStagePreparation

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets NeutralSelection ColorCut
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] [Fintype B]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}
variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
variable {regular : G.Regular D} {lightCap initialLoss L : Nat}
variable (paired : PairedStage narrow legal regular lightCap initialLoss L)
variable {t : ModerateUnit narrow legal paired.omitted lightCap initialLoss paired.valid → Option V}
variable (selected : ((moderateLayout narrow legal paired.omitted lightCap initialLoss paired.valid).plan old).Valid
  (beforeModerate narrow legal paired.omitted lightCap initialLoss paired.valid) t)

local notation "prior" => beforeNeutral narrow legal paired.omitted lightCap initialLoss paired.valid selected
local notation "rows" => postModerateRows narrow legal paired.omitted lightCap initialLoss paired.valid
  (t := t)
local notation "colors" => postModerateColors narrow legal paired.omitted lightCap initialLoss paired.valid
local notation "sites" => preNeutralPinnedSites narrow legal paired.omitted lightCap initialLoss paired.valid
  (t := t)
local notation "columnSet" => unusedModerate narrow legal paired.omitted lightCap initialLoss paired.valid

private theorem placed_pin_count (b : B)
    (pairSmall : (pairs b).card ≤ L)
    (narrowSmall : (narrowFor (old := old) blocks pairs width apart).need b ≤ L)
    (moderateSmall : (columnSet b).card ≤ L) :
    (sites b).card ≤ 8*L := by
  let p := pairLayout blocks pairs width apart narrow legal paired.omitted
  let m := moderateLayout narrow legal paired.omitted lightCap initialLoss paired.valid
  have sources : (ComplementMatching.used (pairs b)).card ≤ 2*L := by
    rw [ComplementMatching.used_card (legal b)]
    exact Nat.mul_le_mul_left _ pairSmall
  have narrowEnds := (narrowUsedVertices_card_le blocks pairs width apart narrow b).trans
    (Nat.mul_le_mul_left 2 narrowSmall)
  have unitCount : (p.blockUnits b).card = (pairs b).card :=
    PairLayout.ofComplementMatching_blockUnits_card blocks pairs legal apart
      (pairFixed blocks pairs width apart narrow) (pairUnavailable blocks pairs width apart narrow paired.omitted) b
  have pairHeads : (p.usedHeads old paired.assignment b).card ≤ 2*L :=
    (p.usedHeads_card (s := paired.assignment) old b).trans
      (Nat.mul_le_mul_left 2 (unitCount.trans_le pairSmall))
  have fixed : (m.fixed b).card ≤ 6*L := by
    change (((ComplementMatching.used (pairs b) ∪ narrow.usedVertices b) ∪
      p.usedHeads old paired.assignment b).card ≤ _)
    have count := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add sources narrowEnds)) pairHeads)
    exact count.trans (by omega)
  have columnCount := moderateLayout_columnCount narrow legal paired.omitted lightCap initialLoss paired.valid b
  have moderateEnds : (m.usedEndpoints old t b).card ≤ 2*L :=
    (m.usedEndpoints_card (old := old) t b).trans
      (Nat.mul_le_mul_left 2 (columnCount.trans_le moderateSmall))
  change (m.fixed b ∪ m.usedEndpoints old t b).card ≤ _
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add fixed moderateEnds).trans (by omega))

private theorem placed_color_loss (b : B)
    (close : D+1 ≤ (blocks b).card+L)
    (pairSmall : (pairs b).card ≤ L)
    (narrowSmall : (narrowFor (old := old) blocks pairs width apart).need b ≤ L)
    (moderateSmall : (columnSet b).card ≤ L) :
    D+1-(colors b).card ≤ 5*L := by
  let p := pairLayout blocks pairs width apart narrow legal paired.omitted
  have omitEq : (paired.omitted b).card = D+1-((blocks b).card-(pairs b).card) := (paired.omissions b).1
  have omitSmall : (paired.omitted b).card ≤ 2*L := by omega
  have narrowColors : (narrow.chosenColors b).card ≤ L :=
    (narrow.chosenColors_card b).trans_le narrowSmall
  have pairColors : (p.labelsInBlock paired.assignment b).card ≤ L := by
    rw [p.labelsInBlock_card_eq (beforePairs blocks pairs width apart narrow) lightCap initialLoss
      paired.valid paired.complete b]
    exact (PairLayout.ofComplementMatching_blockUnits_card blocks pairs legal apart
      (pairFixed blocks pairs width apart narrow) (pairUnavailable blocks pairs width apart narrow paired.omitted) b).trans_le pairSmall
  let used := assignedOrOmitted narrow legal paired.omitted paired.assignment b ∪ columnSet b
  have usedSmall : used.card ≤ 5*L := by
    change (((paired.omitted b ∪ narrow.chosenColors b) ∪ p.labelsInBlock paired.assignment b) ∪ columnSet b).card ≤ _
    have count := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add omitSmall narrowColors)) pairColors)) moderateSmall)
    exact count.trans (by omega)
  have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
  rw [Finset.card_univ, Fintype.card_fin] at split
  change (colors b).card + used.card = D+1 at split
  omega

variable {scale J Cw Cm highCap : Nat}
local notation "P" => finalReplayBudget D scale
local notation "K" => cutMissingCap 12000016 D

set_option maxHeartbeats 700000 in
/-- Assemble the actual post-moderate matrices and their fixed cut bits.
The available heads, supports, and compatibility are computed from the
earlier placements. The hypotheses are degree and footprint estimates. -/
def scaledPreNeutral_of_placements
    (complete : ∀ u, ∃ x, t u=some x)
    (budget : L = P)
    (owner : V → B) (ownerEq : ∀ b x, x ∈ blocks b → owner x = b)
    (sparseBit : V → Bool) (sparseCrosses : sparse.Crosses sparseBit)
    (sparseCovers : ∀ x, (∀ b, x ∉ blocks b) → sparse.Domain x)
    (large : 1000*P ≤ D)
    (close : ∀ b, D+1 ≤ (blocks b).card+P)
    (blockUpper : ∀ b, (blocks b).card ≤ 2*D)
    (enoughColors : ∀ b, (blocks b).card ≤ (pairs b).card+(D+1))
    (pairSmall : ∀ b, (pairs b).card ≤ P)
    (narrowSmall : ∀ b, (narrowFor (old := old) blocks pairs width apart).need b ≤ P)
    (moderateSmall : ∀ b, (columnSet b).card ≤ P)
    (headSmall : ∀ b, (sparseHeads blocks (sparse := sparse) b).card ≤ P)
    (missingSmall : K ≤ P)
    (missingNeighbor : ∀ x, ((neighbors G x).filter (fun y => old.missingColor regular y =
      old.missingColor regular x)).card ≤ K)
    (missingBlock : ∀ b c, ((blocks b).filter (fun x => old.missingColor regular x = c)).card ≤ K)
    (lightMissing : ∀ b c, CoordinateKempeMixing.lightMissingFootprint old regular
      (blocks b).toList (lightCap+1) c ≤ P)
    (highCovered : ∀ b, ComplementMatching.highExterior G (blocks b) highCap ⊆
      ComplementMatching.used (pairs b))
    (highLight : highCap ≤ lightCap) (highSmall : highCap ≤ P)
    (highWidth : highCap ≤ finalWidth D scale Cw)
    (initialWide : (initialLoss : ℝ) ≤ initialWideError D J)
    (priorMissing : ∀ b, priorExteriorMissingScore (old.missingColor regular) prior (blocks b) ≤ 4*P)
    (priorLight : ∀ b c, selectionLightScore prior (blocks b)
      (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c ≤ 4*P)
    (boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (blocks b) x) ≤
      finalBoundaryBudget D scale Cm) :
    ScaledPreNeutral old regular B scale J 16 Cw Cm := by
  have positive : 0 < P := Nat.pow_pos (dyadicDegreeRoot_pos D scale)
  let m := moderateLayout narrow legal paired.omitted lightCap initialLoss paired.valid
  have balance (b : B) : (colors b).card = (rows b).card :=
    postModerate_balanced narrow legal paired.omitted lightCap initialLoss paired.valid selected
      b paired.complete complete (paired.omissions b).1 (paired.omissions b).2.2 (enoughColors b)
  let data b := stageBlockData prior (blocks b) (rows b) (sites b) (colors b) (balance b)
  have rowsInside (b : B) : (data b).rows ⊆ blocks b :=
    Finset.sdiff_subset.trans (m.rowsInside b)
  have insideClear (b : B) (x : V) (hx : x ∈ blocks b) (c : Fin (D+1)) (hc : c ∈ (data b).colors) :=
    beforeNeutral_inside_clear narrow legal paired.omitted lightCap initialLoss paired.valid selected b x hx c hc
  have priorPins (b : B) :=
    exists_preNeutral_pins narrow legal paired.omitted lightCap initialLoss paired.valid selected b
  let fixed (b : B) : V → Option Bool := (priorPins b).choose
  have fixedSites (b : B) (x : V) : (fixed b x).isSome = true ↔ x ∈ sites b :=
    (priorPins b).choose_spec.1 x
  have densePins (x z : V) (arc : (prior).HasArc x z) (b : B) (inside : x ∈ blocks b) :
      z ∈ blocks b ∧ ∃ a c, fixed b x = some a ∧ fixed b z = some c ∧ a ≠ c := by
    obtain ⟨atBlock, sparseArc | pinned⟩ := (priorPins b).choose_spec.2 x z arc inside
    · exact False.elim (narrow.early_outside x (sparse.head_colored sparseArc) b inside)
    · exact ⟨atBlock,pinned⟩
  have pinsSmall (b : B) : (sites b).card ≤ 8*P :=
    (placed_pin_count narrow legal paired b ((pairSmall b).trans budget.ge)
      ((narrowSmall b).trans budget.ge) ((moderateSmall b).trans budget.ge)).trans
      (Nat.mul_le_mul_left 8 budget.le)
  have removedSmall (b : B) : D+1-(data b).colors.card ≤ 5*P :=
    (placed_color_loss narrow legal paired b ((close b).trans (Nat.add_le_add_left budget.ge _))
      ((pairSmall b).trans budget.ge) ((narrowSmall b).trans budget.ge) ((moderateSmall b).trans budget.ge)).trans
      (Nat.mul_le_mul_left 5 budget.le)
  have headsSmall (b : B) : (blocks b \ (data b).heads).card ≤ 9*P := by
    have occupied (x z : V) (arc : (prior).HasArc x z) (inside : z ∈ blocks b) :
        z ∈ sites b ∪ sparseHeads blocks (sparse := sparse) b := by
      by_cases atDense : ∃ d, x ∈ blocks d
      · obtain ⟨d,hx⟩ := atDense
        obtain ⟨there,_,bit,_,pinned,_⟩ := densePins x z arc d hx
        have same : d=b := (ownerEq d z there).symm.trans (ownerEq b z inside)
        subst d
        exact Finset.mem_union_left _ ((fixedSites b z).mp (by simp [pinned]))
      · have sparseArc := beforeNeutral_sparse_arc narrow legal paired.omitted lightCap initialLoss
          paired.valid selected x z arc (fun d h => atDense ⟨d,h⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inside,⟨x,sparseArc⟩⟩)
    have included : blocks b \ (data b).heads ⊆ sites b ∪ sparseHeads blocks (sparse := sparse) b := by
      intro z hz
      obtain ⟨inside,removed⟩ := Finset.mem_sdiff.mp hz
      by_cases pinned : z ∈ sites b
      · exact Finset.mem_union_left _ pinned
      · have hit : ∃ x, (prior).HasArc x z := by
          by_contra absent
          exact removed (Finset.mem_filter.mpr ⟨inside,pinned,fun x arc => absent ⟨x,arc⟩⟩)
        obtain ⟨x,arc⟩ := hit
        exact occupied x z arc inside
    exact (Finset.card_le_card included).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add (pinsSmall b) (headSmall b)).trans (by omega)))
  have singletonExterior (b : B) (x : V) (hx : x ∈ singletonRows narrow b) :
      (neighbors G x \ blocks b).card ≤ highCap := by
    obtain ⟨inside,fresh⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1
    exact Nat.le_of_not_gt fun excess => fresh (highCovered b (Finset.mem_filter.mpr ⟨inside,excess⟩))
  have singletonLight (b : B) (x : V) (hx : x ∈ singletonRows narrow b) (d : B) :
      exteriorWeight G (blocks d) x ≤ lightCap :=
    exteriorWeight_le_of_block_exterior b d x (m.rowsInside b hx) apart
      ((singletonExterior b x hx).trans highLight)
  have exteriorRows (b : B) (x : V) (hx : x ∈ (data b).rows) : (neighbors G x \ blocks b).card ≤ highCap :=
    singletonExterior b x (Finset.mem_sdiff.mp hx).1
  refine
    { blocks := blocks
      owner := owner
      data := data
      fixed := fixed
      earlier := prior
      sparseBit := sparseBit
      light := lightCap+1
      rowLoss := 12*P
      columnLoss := initialLoss+14*P
      exteriorLoss := highCap
      footprintLoss := P
      geometry := ?_
      owner_eq := ownerEq
      headsInside := fun b => remainingHeads_subset prior (blocks b) (sites b)
      covered := beforeNeutral_cover narrow legal paired.omitted lightCap initialLoss paired.valid
        selected paired.complete sparseCovers
      clearHeads := fun b _ hz => remainingHeads_clear prior (blocks b) (sites b) hz
      clearColors := fun _ _ _ => id
      sparseCrossing := fun x z arc outside => sparseCrosses x z
        (beforeNeutral_sparse_arc narrow legal paired.omitted lightCap initialLoss paired.valid
          selected x z arc outside)
      densePins := densePins
      removed := fun b => (removedSmall b).trans (by omega)
      pins := ?_
      priorMissing := fun b => (priorMissing b).trans (by omega)
      rowLossBound := by omega
      footprintLossBound := by omega
      columnLossBound := ?_
      exteriorLossBound := highWidth
      boundary := boundary }
  · refine
      { disjoint := apart
        inside := rowsInside
        owned := fun b x hx => ownerEq b x (rowsInside b hx)
        fresh := beforeNeutral_rowFresh narrow legal paired.omitted lightCap initialLoss paired.valid
          selected
        priorInside := insideClear
        rowsLower := ?_
        rowsUpper := fun b => (Finset.card_le_card (rowsInside b)).trans (blockUpper b)
        headsUpper := fun b => (Finset.card_le_card
          (remainingHeads_subset prior (blocks b) (sites b))).trans (blockUpper b)
        missingNeighbor := missingNeighbor
        missingBlock := ?_
        rowLoss_le := ?_
        columnLoss_le := ?_
        exteriorLoss_le := exteriorRows
        light_margin := highLight.trans_lt (Nat.lt_succ_self _)
        missingFootprint_le := lightMissing }
    · intro b
      have removed := removedSmall b
      change D+1-(colors b).card ≤ 5*P at removed
      rw [balance b] at removed
      change D ≤ 3*(rows b).card
      omega
    · intro b c
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (rowsInside b))).trans (missingBlock b c)
    · intro b x hx
      have loss := stageRow_missing_positions_le old regular prior (blocks b) (rows b)
        (sites b) (colors b) (balance b) x (insideClear b)
      have outside := exteriorRows b x hx
      have heads := headsSmall b
      change _ ≤ 2*(neighbors G x \ blocks b).card+(blocks b \ (data b).heads).card+1 at loss
      exact loss.trans (by omega)
    · intro b c hc
      let col : (data b).Column := ⟨c,hc⟩
      have wide := wide_of_not_moderate old
        (beforeModerate narrow legal paired.omitted lightCap initialLoss paired.valid) (blocks b)
        initialLoss lightCap c (postModerateColor_not_moderate narrow legal paired.omitted
          lightCap initialLoss paired.valid b c hc)
      have missing : ((blocks b).filter (fun x => old.IsMissing x c)).card ≤ P := by
        rw [column_missing_count_eq (blocks b) old regular c,
          missingCount_eq_card_filter old regular (blocks b) c]
        exact (missingBlock b c).trans missingSmall
      have exterior : (∑ x ∈ exteriorColorSources prior (blocks b) c, (neighbors G x ∩ blocks b).card) ≤ 4*P := by
        rw [exteriorColorSources_score_eq_light prior (blocks b)
          (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c]
        · exact priorLight b c
        · intro x _ label
          exact beforeNeutral_exterior_light narrow legal paired.omitted lightCap initialLoss
            paired.valid selected b c hc singletonLight x label
      have loss := stageColumn_loss_of_wide prior (blocks b) (rows b) (sites b) (colors b) (balance b)
        col (rowsInside b) (fun y hy => insideClear b y hy c hc) wide (headsSmall b) missing exterior
      exact loss.trans (by omega)
  · intro b
    have eq : pinnedSites G (fixed b) = sites b := by
      ext x
      exact ⟨fun hx => (fixedSites b x).mp (Finset.mem_filter.mp hx).2,
        fun hx => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (G.mem_vertices x), (fixedSites b x).mpr hx⟩⟩
    rw [← pinnedSites_card,eq]
    exact (pinsSmall b).trans (by omega)
  · push_cast
    have p0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
    linarith

end
end WeakTotalColoring.DenseAssignments
