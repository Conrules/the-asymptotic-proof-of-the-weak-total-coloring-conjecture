import WeakTotalColoringMathlib.PairModerateSetup
import WeakTotalColoringMathlib.DenseStageData

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets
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
variable (omitted : B → Finset (Fin (D+1))) (lightCap initialLoss : Nat)
variable {s : PairLayout.ComplementUnit pairs → Option (Fin (D+1))}

variable (valid : ((pairLayout blocks pairs width apart narrow legal omitted).plan old (beforePairs blocks pairs width apart narrow) lightCap initialLoss).Valid (beforePairs blocks pairs width apart narrow) s)
variable {t : (ModerateUnit narrow legal omitted lightCap initialLoss valid) → Option V} (selected : ((moderateLayout narrow legal omitted lightCap initialLoss valid).plan old).Valid (beforeModerate narrow legal omitted lightCap initialLoss valid) t)

def beforeNeutral : Selection old := ((moderateLayout narrow legal omitted lightCap initialLoss valid).plan old).merge (beforeModerate narrow legal omitted lightCap initialLoss valid) selected

def chosenModerateRows (b : B) : Finset V := PairLayout.valuesIn ((moderateLayout narrow legal omitted lightCap initialLoss valid).blockColumns b) t

def postModerateRows (b : B) : Finset V :=
  singletonRows narrow b \ chosenModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b

def postModerateColors (b : B) : Finset (Fin (D+1)) :=
  Finset.univ \ (assignedOrOmitted narrow legal omitted s b ∪ unusedModerate narrow legal omitted lightCap initialLoss valid b)

include selected in
theorem chosenModerateRows_inside (b : B) :
    chosenModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b ⊆ singletonRows narrow b := by
  intro x atRow
  obtain ⟨u,hu,picked⟩ := (PairLayout.mem_valuesIn _ _ _).mp atRow
  have same : (moderateLayout narrow legal omitted lightCap initialLoss valid).owner u=b := (Finset.mem_filter.mp hu).2
  exact same ▸ (selected.allowed u x picked).1.1

include selected in
theorem chosenModerateRows_card (complete : ∀ u, ∃ x, t u = some x) (b : B) :
    (chosenModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b).card =
      (unusedModerate narrow legal omitted lightCap initialLoss valid b).card := by
  let row (u : (ModerateUnit narrow legal omitted lightCap initialLoss valid)) := (complete u).choose
  have eq : chosenModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b =
      ((moderateLayout narrow legal omitted lightCap initialLoss valid).blockColumns b).image row := by
    ext x
    rw [chosenModerateRows,PairLayout.mem_valuesIn,Finset.mem_image]
    exact exists_congr (fun u => and_congr_right fun _ => by rw [(complete u).choose_spec,Option.some.injEq])
  have inj : Set.InjOn row ((moderateLayout narrow legal omitted lightCap initialLoss valid).blockColumns b : Set (ModerateUnit narrow legal omitted lightCap initialLoss valid)) := by
    intro u hu v hv same
    by_contra ne
    have separate := (selected.pairwise ne (complete u).choose_spec (complete v).choose_spec).2
    have first : row u ∈ NarrowCells.endpoints old ((moderateLayout narrow legal omitted lightCap initialLoss valid).pickedCell u (row u)) := row_mem_endpoints old _
    have other : row v ∈ NarrowCells.endpoints old ((moderateLayout narrow legal omitted lightCap initialLoss valid).pickedCell v (row v)) := row_mem_endpoints old _
    exact Finset.disjoint_left.mp separate first (same.symm ▸ other)
  rw [eq,Finset.card_image_of_injOn inj]
  exact moderateLayout_columnCount narrow legal omitted lightCap initialLoss valid b

include selected in
theorem beforeNeutral_rowFresh (b : B) (x : V)
    (remaining : x ∈ postModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b) :
    ¬(beforeNeutral narrow legal omitted lightCap initialLoss valid selected).Domain x := by
  rintro ⟨c,label⟩
  have row := (Finset.mem_sdiff.mp remaining).1
  have here : x ∈ blocks b := (moderateLayout narrow legal omitted lightCap initialLoss valid).rowsInside b row
  change (((moderateLayout narrow legal omitted lightCap initialLoss valid).plan old).merge (beforeModerate narrow legal omitted lightCap initialLoss valid) selected).colors.color x = some c at label
  rcases (((moderateLayout narrow legal omitted lightCap initialLoss valid).plan old).merge_color (beforeModerate narrow legal omitted lightCap initialLoss valid) selected x c).mp label with earlier | later
  · exact moderateLayout_rowFresh narrow legal omitted lightCap initialLoss valid b x row ⟨c,earlier⟩
  · obtain ⟨u,y,picked,hit⟩ := later
    have good := (selected.allowed u y picked).1
    obtain ⟨rfl,_⟩ := ((moderateLayout narrow legal omitted lightCap initialLoss valid).part_color good x c).mp hit
    have own : (moderateLayout narrow legal omitted lightCap initialLoss valid).owner u=b := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart ne) ((moderateLayout narrow legal omitted lightCap initialLoss valid).rowsInside _ good.1) here
    exact (Finset.mem_sdiff.mp remaining).2 ((PairLayout.mem_valuesIn _ _ _).mpr
      ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,own⟩,picked⟩)

include selected in
theorem postModerate_balanced (b : B)
    (completePair : ∀ u, ∃ c, s u=some c) (completeColumns : ∀ u, ∃ x, t u=some x)
    (omitCount : (omitted b).card = (narrowFor (old := old) blocks pairs width apart).omissionCount b)
    (omitDisjoint : Disjoint (omitted b) (narrow.chosenColors b))
    (enoughColors : (blocks b).card ≤ (pairs b).card+(D+1)) :
    (postModerateColors narrow legal omitted lightCap initialLoss valid b).card =
      (postModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b).card := by
  have pairCount := (pairLayout blocks pairs width apart narrow legal omitted).labelsInBlock_card_eq (beforePairs blocks pairs width apart narrow) lightCap initialLoss valid completePair b
  rw [show ((pairLayout blocks pairs width apart narrow legal omitted).blockUnits b).card = (pairs b).card from
    PairLayout.ofComplementMatching_blockUnits_card blocks pairs legal apart
      (pairFixed blocks pairs width apart narrow) (pairUnavailable blocks pairs width apart narrow omitted) b] at pairCount
  have pairSeparate := (pairLayout blocks pairs width apart narrow legal omitted).labelsInBlock_disjoint (beforePairs blocks pairs width apart narrow) lightCap initialLoss valid b
  have removedColorCount : (assignedOrOmitted narrow legal omitted s b).card =
      (omitted b).card+(narrowFor (old := old) blocks pairs width apart).need b+(pairs b).card := by
    unfold assignedOrOmitted
    rw [Finset.card_union_of_disjoint pairSeparate.symm,pairCount]
    change (omitted b ∪ narrow.chosenColors b).card+_ = _
    rw [Finset.card_union_of_disjoint omitDisjoint,narrow.chosenColors_card]
  have disjointModerate : Disjoint (assignedOrOmitted narrow legal omitted s b)
      (unusedModerate narrow legal omitted lightCap initialLoss valid b) := by
    apply Finset.disjoint_left.mpr
    intro c earlier later
    exact (Finset.mem_sdiff.mp later).2 earlier
  have rowSplit : (singletonRows narrow b).card + (narrowFor (old := old) blocks pairs width apart).need b +
      2*(pairs b).card = (blocks b).card := by
    have free := Finset.card_sdiff_add_card_eq_card (narrowRows_unmatched blocks pairs width apart narrow b)
    rw [narrow.chosenRows_card] at free
    have split := Finset.card_sdiff_add_card_eq_card (ComplementMatching.used_subset (legal b))
    rw [ComplementMatching.used_card (legal b)] at split
    unfold singletonRows ComplementMatching.unmatched at *
    omega
  have omitEq : (omitted b).card = D+1-((blocks b).card-(pairs b).card) := omitCount
  have rowsRemain := Finset.card_sdiff_add_card_eq_card
    (chosenModerateRows_inside narrow legal omitted lightCap initialLoss valid selected b)
  rw [chosenModerateRows_card narrow legal omitted lightCap initialLoss valid selected completeColumns] at rowsRemain
  have colorsRemain := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    (assignedOrOmitted narrow legal omitted s b ∪ unusedModerate narrow legal omitted lightCap initialLoss valid b))
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint disjointModerate,removedColorCount] at colorsRemain
  change (postModerateColors narrow legal omitted lightCap initialLoss valid b).card + _ = _ at colorsRemain
  change (postModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b).card + _ = _ at rowsRemain
  omega

end
end WeakTotalColoring.DenseAssignments
