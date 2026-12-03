import WeakTotalColoringMathlib.DensePairFeasibility
import WeakTotalColoringMathlib.PairModerateCapacity
import WeakTotalColoringMathlib.DenseModerateCatalogue

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets NeutralSelection
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] [Fintype V] [Fintype B]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}
variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
variable {regular : G.Regular D} {lightCap initialLoss L : Nat}
variable (paired : PairedStage narrow legal regular lightCap initialLoss L)

structure ModerateStage where
  assignment : ModerateUnit narrow legal paired.omitted lightCap initialLoss paired.valid → Option V
  complete : ∀ u, ∃ x, assignment u=some x
  valid : ((moderateLayout narrow legal paired.omitted lightCap initialLoss paired.valid).plan old).Valid
    (beforeModerate narrow legal paired.omitted lightCap initialLoss paired.valid) assignment
  scores : ∀ test, optionScore (columnWeight G blocks (old.missingColor regular)
    (fun b x => exteriorWeight G (blocks b) x ≤ lightCap)
    (moderateLayout narrow legal paired.omitted lightCap initialLoss paired.valid).columns) assignment test ≤ L

include legal in
theorem singletonRows_removed_card (b : B) :
    (blocks b \ singletonRows narrow b).card ≤ 2*(pairs b).card+(narrow.chosenRows b).card := by
  have incl : blocks b \ singletonRows narrow b ⊆ ComplementMatching.used (pairs b) ∪ narrow.chosenRows b := by
    intro x hx
    obtain ⟨inside,excluded⟩ := Finset.mem_sdiff.mp hx
    by_cases pair : x ∈ ComplementMatching.used (pairs b)
    · exact Finset.mem_union_left _ pair
    · apply Finset.mem_union_right
      by_contra unused
      exact excluded (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inside,pair⟩,unused⟩)
  exact (Finset.card_le_card incl).trans (by
    rw [← ComplementMatching.used_card (legal b)]
    exact Finset.card_union_le _ _)

theorem singletonRows_exterior_bound (highCap : Nat)
    (covered : ∀ b, ComplementMatching.highExterior G (blocks b) highCap ⊆ ComplementMatching.used (pairs b))
    (b : B) (x : V) (hx : x ∈ singletonRows narrow b) :
    (neighbors G x \ blocks b).card ≤ highCap := by
  obtain ⟨inside,fresh⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1
  exact Nat.le_of_not_gt fun excess => fresh (covered b (Finset.mem_filter.mpr ⟨inside,excess⟩))

theorem moderate_count_le (b : B) :
    (unusedModerate narrow legal paired.omitted lightCap initialLoss paired.valid b).card ≤
      (initiallyModerate old (blocks b) initialLoss).card+(heavyVertices G (blocks b) lightCap).card := by
  let prior := beforeModerate narrow legal paired.omitted lightCap initialLoss paired.valid
  refine (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left (heavyLabels_card_le old prior (blocks b) lightCap) _

theorem exists_moderate_placement {W M R J highCap K heavySiteCapacity : Nat}
    (W0 : 0 < W) (R0 : 1 ≤ R) (budget : 8*R < L)
    (margin : 2*W ≤ L/(W.log2+1)) (supply : 12*M ≤ R*(L/(W.log2+1)))
    (low : J*(2*W) ≤ L/(W.log2+1)) (records : 4*D*(D+1) ≤ 2^(J+1))
    (large : 1000*L ≤ D) (widthLarge : 100*L ≤ width) (initialLossSmall : 100*initialLoss ≤ D)
    (close : ∀ b, D+1 ≤ (blocks b).card+L) (size : ∀ b, (blocks b).card ≤ 2*D)
    (pairSmall : ∀ b, (pairs b).card ≤ L)
    (narrowSmall : ∀ b, (narrowFor (old := old) blocks pairs width apart).need b ≤ L)
    (headSmall : ∀ b, (sparseHeads blocks (sparse := sparse) b).card ≤ L)
    (moderateSmall : ∀ b, (initiallyModerate old (blocks b) initialLoss).card+
      (heavyVertices G (blocks b) lightCap).card ≤ L)
    (thresholds : highCap ≤ lightCap)
    (covered : ∀ b, ComplementMatching.highExterior G (blocks b) highCap ⊆ ComplementMatching.used (pairs b))
    (sparsePolicy : HeavyColorPolicy sparse blocks lightCap initialLoss)
    (pairLow : ∀ b e, e ∈ pairs b →
      e.1 ∉ ComplementMatching.highExterior G (blocks b) highCap ∨
      e.2 ∉ ComplementMatching.highExterior G (blocks b) highCap)
    (heavySite : ∀ b x, exteriorWeight G (blocks b) x ≤ heavySiteCapacity)
    (heavyRoom : 4*heavySiteCapacity ≤ 3*D)
    (beforeLight : ∀ b c, selectionLightScore (beforePairs blocks pairs width apart narrow) (blocks b)
      (fun x => exteriorWeight G (blocks b) x ≤ lightCap) c ≤ 2*L)
    (lightWeight : lightCap ≤ W) (missingWeight : K ≤ W) (missingSmall : K ≤ L)
    (missingBound : ∀ b x c, (insideMissingRow G (old.missingColor regular) (blocks b) x c).card ≤ K)
    (blockMissing : ∀ b c, ((blocks b).filter (fun x => old.IsMissing x c)).card ≤ K)
    (boundary : ∀ b, (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤ M) :
    Nonempty (ModerateStage narrow legal paired) := by
  let P := pairLayout blocks pairs width apart narrow legal paired.omitted
  let first := beforePairs blocks pairs width apart narrow
  let prior := beforeModerate narrow legal paired.omitted lightCap initialLoss paired.valid
  let m := moderateLayout narrow legal paired.omitted lightCap initialLoss paired.valid
  let light (b : B) (x : V) := exteriorWeight G (blocks b) x ≤ lightCap
  let missing := old.missingColor regular
  let U := ModerateUnit narrow legal paired.omitted lightCap initialLoss paired.valid
  by_cases existsUnit : Nonempty U
  · letI := existsUnit
    letI : DecidableEq U := Classical.decEq U
    have firstPolicy : HeavyColorPolicy first blocks lightCap initialLoss :=
      sparsePolicy.merge_light narrow.compatible_early (narrowAssigned_light narrow highCap lightCap thresholds covered)
    have policy : HeavyColorPolicy prior blocks lightCap initialLoss :=
      P.merge_heavyColorPolicy first lightCap initialLoss paired.valid firstPolicy
        (pair_singleHeavy_endpoint narrow legal paired.omitted highCap lightCap thresholds pairLow)
    have priorLight (b : B) (c : Fin (D+1)) : selectionLightScore prior (blocks b) (light b) c ≤ 3*L := by
      let plan := P.plan old first lightCap initialLoss
      change selectionLightScore (first.merge (plan.chosen first paired.valid)
        (plan.chosen_compatible first paired.valid)) (P.blocks b) (light b) c ≤ _
      rw [selectionLightScore_merge,
        P.chosen_lightFootprintScore_eq old first lightCap initialLoss paired.valid missing light b c]
      exact (Nat.add_le_add (beforeLight b c) (paired.scores (.inl (b,c)))).trans_eq (by omega)
    have count (b : B) : (m.blockColumns b).card ≤ L :=
      (moderateLayout_columnCount narrow legal paired.omitted lightCap initialLoss paired.valid b).trans_le
        ((moderate_count_le narrow legal paired b).trans (moderateSmall b))
    have fixed (b : B) : (m.fixed b).card ≤ 6*L := by
      have used := ComplementMatching.used_card (legal b)
      have endpoints := narrowUsedVertices_card_le blocks pairs width apart narrow b
      have headCap := P.usedHeads_card old (s := paired.assignment) b
      have cardUnits : (P.blockUnits b).card = (pairs b).card :=
        PairLayout.ofComplementMatching_blockUnits_card blocks pairs legal apart
          (pairFixed blocks pairs width apart narrow) (pairUnavailable blocks pairs width apart narrow paired.omitted) b
      have cardA := Finset.card_union_le (ComplementMatching.used (pairs b)) (narrow.usedVertices b)
      have cardB := Finset.card_union_le (ComplementMatching.used (pairs b) ∪ narrow.usedVertices b)
        (P.usedHeads old paired.assignment b)
      change (m.fixed b).card ≤ _ at cardB
      have pairCap := pairSmall b
      have narrowCap := narrowSmall b
      omega
    have occupied (b : B) : (m.occupied b).card ≤ 7*L := by
      have sum : (m.occupied b).card ≤ (m.fixed b).card+(sparseHeads blocks (sparse := sparse) b).card :=
        Finset.card_union_le _ _
      have f := fixed b
      have h := headSmall b
      omega
    have rowLight (u : U) (x : V) (hx : x ∈ m.rows (m.owner u)) (b : B) (_ : x ∉ m.blocks b) :
        light b x :=
      exteriorWeight_le_of_block_exterior (m.owner u) b x (m.rowsInside _ hx) apart
        ((singletonRows_exterior_bound narrow highCap covered _ x hx).trans thresholds)
    have support (u : U) :
        L+2*((m.fixed (m.owner u)).card+2*(m.blockColumns (m.owner u)).card)+(m.occupied (m.owner u)).card+
          m.exteriorScore prior (m.owner u) (m.color u)+L ≤
          (rawColumn old (m.blocks (m.owner u)) (m.rows (m.owner u)) (m.color u)).card := by
      apply moderateLayout_support_of_counts narrow legal paired.omitted lightCap initialLoss paired.valid L L (3*L)
        heavySiteCapacity policy (fun b => (paired.omissions b).2.1) heavySite priorLight u.1 u.2
      let b := u.1
      have unusedRows : (blocks b \ m.rows b).card ≤ 3*L := by
        have h := singletonRows_removed_card narrow legal b
        rw [narrow.chosenRows_card] at h
        change (blocks b \ m.rows b).card ≤ _ at h
        have a := pairSmall b
        have d := narrowSmall b
        omega
      have miss : ((m.rows b).filter (fun x => old.IsMissing x u.2.val)).card ≤ L :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (m.rowsInside b))).trans
          ((blockMissing b u.2.val).trans missingSmall)
      have f := fixed b
      have h := occupied b
      have cols := count b
      have n := narrowSmall b
      have near := close b
      rw [← narrow.chosenRows_card] at n
      change (L+2*((m.fixed b).card+2*(m.blockColumns b).card)+(m.occupied b).card+3*L+L+
        ((m.rows b).filter (fun x => old.IsMissing x u.2.val)).card)+(narrow.chosenRows b).card ≤ width ∧
        (L+2*((m.fixed b).card+2*(m.blockColumns b).card)+(m.occupied b).card+3*L+L+
        ((m.rows b).filter (fun x => old.IsMissing x u.2.val)).card)+
          heavySiteCapacity+(blocks b \ m.rows b).card+initialLoss ≤ (blocks b).card
      exact ⟨by omega,by omega⟩
    have slotCount (u : U) := moderate_local_catalogue_bound G blocks missing light m.columns W D
      (fun x => (regular x).le) (fun {b d} ne => apart ne) u
    have slotPolynomial (u : U) : (blocks (m.owner u)).card*(2*D) ≤ 4*D*(D+1) := by
      calc
        _ ≤ (2*D)*(2*D) := Nat.mul_le_mul_right _ (size _)
        _ ≤ (2*D)*(2*(D+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨assignment,complete,valid,scores⟩ := m.exists_moderate_assignment prior missing light
      W0 R0 budget margin supply low records
      (moderateLayout_rowFresh narrow legal paired.omitted lightCap initialLoss paired.valid)
      (moderateLayout_colorFresh narrow legal paired.omitted lightCap initialLoss paired.valid)
      (moderateLayout_headBan narrow legal paired.omitted lightCap initialLoss paired.valid)
      rowLight support (fun b x h => h.trans lightWeight)
      (fun b x c => (missingBound b x c).trans missingWeight)
      (fun b => by rw [exteriorWeight_sum_boundary]; exact boundary b)
      (fun u => (slotCount u).trans (slotPolynomial u))
    exact ⟨⟨assignment,complete,valid,scores⟩⟩
  · refine ⟨⟨fun _ => none,fun u => False.elim (existsUnit ⟨u⟩),?_,?_⟩⟩
    · exact (m.plan old).valid_empty prior
    · intro t
      simp [optionScore]

end
end WeakTotalColoring.DenseAssignments
