import WeakTotalColoringMathlib.NarrowPairSetup
import WeakTotalColoringMathlib.DenseModerateSelection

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

variable (valid : (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).Valid (beforePairs blocks pairs width apart narrow) s)

def beforeModerate : Selection old := (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge (beforePairs blocks pairs width apart narrow) valid

def assignedOrOmitted (s : PairLayout.ComplementUnit pairs → Option (Fin (D+1))) (b : B) : Finset (Fin (D+1)) :=
  ((pairLayout blocks pairs width apart narrow legal omitted).usedOrOmitted b) ∪ (pairLayout blocks pairs width apart narrow legal omitted).labelsInBlock s b

def unusedModerate (b : B) : Finset (Fin (D+1)) :=
  moderateColors old (beforeModerate narrow legal omitted lightCap initialLoss valid) (blocks b) initialLoss lightCap \
    assignedOrOmitted narrow legal omitted s b

def singletonRows (b : B) : Finset V :=
  ComplementMatching.unmatched (blocks b) (pairs b) \ narrow.chosenRows b

def internalFixed (s : PairLayout.ComplementUnit pairs → Option (Fin (D+1))) (b : B) : Finset V :=
  (ComplementMatching.used (pairs b) ∪ narrow.usedVertices b) ∪ (pairLayout blocks pairs width apart narrow legal omitted).usedHeads old s b

abbrev ModerateUnit := Σ b : B, ↥(unusedModerate narrow legal omitted lightCap initialLoss valid b)

def moderateLayout : ModerateLayout (ModerateUnit narrow legal omitted lightCap initialLoss valid) B V (Fin (D+1)) where
  columns :=
    { owner := Sigma.fst
      label := fun u => u.2.val
      unique := by
        intro a b same
        rcases a with ⟨a,c⟩
        rcases b with ⟨b,d⟩
        have own : a=b := congrArg Prod.fst same
        subst b
        have label : c=d := Subtype.ext (congrArg Prod.snd same)
        rw [label] }
  blocks := blocks
  rows := singletonRows narrow
  fixed := internalFixed narrow legal omitted s
  occupied b := internalFixed narrow legal omitted s b ∪ sparseHeads blocks (sparse := sparse) b
  rowsInside _ := Finset.sdiff_subset.trans Finset.sdiff_subset
  apart := apart


include valid in
theorem beforeModerate_color_mem (b : B) (x : V) (c : Fin (D+1)) (inside : x ∈ blocks b)
    (color : (beforeModerate narrow legal omitted lightCap initialLoss valid).colors.color x = some c) :
    c ∈ assignedOrOmitted narrow legal omitted s b := by
  change ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge (beforePairs blocks pairs width apart narrow) valid).colors.color x = some c at color
  rcases ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge_color (beforePairs blocks pairs width apart narrow) valid x c).mp color with earlier | chosen
  · exact Finset.mem_union_left _ (beforePairs_color_mem blocks pairs width apart narrow omitted b x c inside earlier)
  · obtain ⟨u,d,picked,hit⟩ := chosen
    obtain ⟨source,rfl⟩ := ((pairLayout blocks pairs width apart narrow legal omitted).part_color old (beforePairs blocks pairs width apart narrow) lightCap initialLoss
      (valid.allowed u d picked).1 x c).mp hit
    have own : (pairLayout blocks pairs width apart narrow legal omitted).owner u = b := by
      by_contra different
      exact Finset.disjoint_left.mp (apart different) ((pairLayout blocks pairs width apart narrow legal omitted).sources_inside u source) inside
    exact Finset.mem_union_right _ ((PairLayout.mem_valuesIn _ _ _).mpr
      ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,own⟩,picked⟩)

include valid in
theorem moderateLayout_colorFresh
    (u : ModerateUnit narrow legal omitted lightCap initialLoss valid) (x : V)
    (inside : x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).blocks ((moderateLayout narrow legal omitted lightCap initialLoss valid).owner u)) :
    (beforeModerate narrow legal omitted lightCap initialLoss valid).colors.color x ≠ some ((moderateLayout narrow legal omitted lightCap initialLoss valid).color u) := by
  intro same
  exact (Finset.mem_sdiff.mp u.2.property).2
    (beforeModerate_color_mem narrow legal omitted lightCap initialLoss valid u.1 x u.2.val inside same)

include valid in
theorem moderateLayout_rowFresh (b : B) (x : V) (row : x ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).rows b) : ¬(beforeModerate narrow legal omitted lightCap initialLoss valid).Domain x := by
  rintro ⟨c,color⟩
  have singleton := (Finset.mem_sdiff.mp row).1
  have inside := (Finset.mem_sdiff.mp singleton).1
  change ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge (beforePairs blocks pairs width apart narrow) valid).colors.color x = some c at color
  rcases ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge_color (beforePairs blocks pairs width apart narrow) valid x c).mp color with earlier | chosen
  · change (sparse.colors.color x).or (narrow.selection.colors.color x) = some c at earlier
    cases early : sparse.colors.color x with
    | some d => exact narrow.early_outside x ⟨d,early⟩ b inside
    | none =>
      have hit : narrow.selection.colors.color x=some c := by simpa [early] using earlier
      obtain ⟨j,exactRow,_⟩ := (narrow.selection_color x c).mp hit
      have own : j.1=b := by
        by_contra different
        exact Finset.disjoint_left.mp (apart different)
          (exactRow ▸ narrow.endpoints_in j (row_mem_endpoints old _)) inside
      have used : x ∈ narrow.chosenRows j.1 := Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,exactRow⟩
      exact (Finset.mem_sdiff.mp row).2 (own ▸ used)
  · obtain ⟨u,d,picked,hit⟩ := chosen
    have source := ((pairLayout blocks pairs width apart narrow legal omitted).part_color old (beforePairs blocks pairs width apart narrow) lightCap initialLoss (valid.allowed u d picked).1 x c).mp hit |>.1
    have own : u.1=b := by
      by_contra different
      exact Finset.disjoint_left.mp (apart different) ((pairLayout blocks pairs width apart narrow legal omitted).sources_inside u source) inside
    have used : x ∈ ComplementMatching.used (pairs u.1) := by
      rw [PairLayout.ofComplementMatching_sources blocks pairs legal apart (pairFixed blocks pairs width apart narrow)
        (pairUnavailable blocks pairs width apart narrow omitted)]
      exact Finset.mem_biUnion.mpr ⟨u.2,Finset.mem_attach _ _,source⟩
    exact (Finset.mem_sdiff.mp singleton).2 (own ▸ used)

include valid in
theorem moderateLayout_headBan (b : B) (z : V) (inside : z ∈ blocks b) (x : V)
    (arc : (beforeModerate narrow legal omitted lightCap initialLoss valid).HasArc x z) : z ∈ (moderateLayout narrow legal omitted lightCap initialLoss valid).occupied b := by
  change ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge (beforePairs blocks pairs width apart narrow) valid).HasArc x z at arc
  rcases ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).merge_arc (beforePairs blocks pairs width apart narrow) valid x z).mp arc with earlier | chosen
  · have fixed := beforePairs_head_mem blocks pairs width apart narrow b z inside x earlier
    rcases Finset.mem_union.mp fixed with paired | other
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ paired))
    · rcases Finset.mem_union.mp other with narrowEnd | sparseHead
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ narrowEnd))
      · exact Finset.mem_union_right _ sparseHead
  · have exactArc := ((pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).chosen_arc (beforePairs blocks pairs width apart narrow) valid x z).mpr chosen
    have covered := (pairLayout blocks pairs width apart narrow legal omitted).chosen_head_mem_usedHeads (beforePairs blocks pairs width apart narrow) lightCap initialLoss valid b x z exactArc inside
    exact Finset.mem_union_left _ (Finset.mem_union_right _ covered)

include valid in
theorem moderateLayout_columnCount (b : B) :
    ((moderateLayout narrow legal omitted lightCap initialLoss valid).blockColumns b).card = (unusedModerate narrow legal omitted lightCap initialLoss valid b).card := by
  let column (c : ↥(unusedModerate narrow legal omitted lightCap initialLoss valid b)) :
      ModerateUnit narrow legal omitted lightCap initialLoss valid := ⟨b,c⟩
  have eq : (moderateLayout narrow legal omitted lightCap initialLoss valid).blockColumns b =
      (unusedModerate narrow legal omitted lightCap initialLoss valid b).attach.image column := by
    ext u
    constructor
    · intro h
      rcases u with ⟨d,c⟩
      have owner : d=b := (Finset.mem_filter.mp h).2
      subst d
      exact Finset.mem_image.mpr ⟨c,Finset.mem_attach _ _,rfl⟩
    · rintro h
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  rw [eq,Finset.card_image_of_injective,Finset.card_attach]
  intro a b same
  exact eq_of_heq (Sigma.ext_iff.mp same).2

end
end WeakTotalColoring.DenseAssignments
