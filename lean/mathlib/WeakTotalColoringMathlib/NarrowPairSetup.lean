import WeakTotalColoringMathlib.DensePairOutput
import WeakTotalColoringMathlib.ComplementNarrowLayout
import WeakTotalColoringMathlib.NarrowResult

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] [Fintype B]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable (blocks : B → Finset V) (pairs : B → Finset (V×V)) (width : Nat)
variable (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))

abbrev narrowFor : Layout B V (Fin (D+1)) :=
  ComplementMatching.activeNarrowLayout old blocks pairs width (D+1) apart

variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)

def beforePairs : Selection old := sparse.merge narrow.selection narrow.compatible_early

def sparseHeads (b : B) : Finset V := (blocks b).filter (fun z => ∃ x, sparse.HasArc x z)

def pairFixed (b : B) : Finset V :=
  ComplementMatching.used (pairs b) ∪ (narrow.usedVertices b ∪ sparseHeads blocks (sparse := sparse) b)

def pairUnavailable (omitted : B → Finset (Fin (D+1))) (b : B) : Finset (Fin (D+1)) :=
  omitted b ∪ narrow.chosenColors b

variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))

def pairLayout (omitted : B → Finset (Fin (D+1))) :
    PairLayout G B (PairLayout.ComplementUnit pairs) (Fin (D+1)) :=
  PairLayout.ofComplementMatching blocks pairs legal apart
    (pairUnavailable blocks pairs width apart narrow omitted) (pairFixed blocks pairs width apart narrow)

def pairPlanAfterNarrow (omitted : B → Finset (Fin (D+1))) (lightCap initialLoss : Nat) :
    SelectionPlan old (PairLayout.ComplementUnit pairs) (Fin (D+1)) :=
  (pairLayout blocks pairs width apart narrow legal omitted).plan old
    (beforePairs blocks pairs width apart narrow) lightCap initialLoss

theorem exists_omission_palettes :
    ∃ omitted : B → Finset (Fin (D+1)), ∀ b,
      (omitted b).card = (narrowFor (old := old) blocks pairs width apart).omissionCount b ∧
      omitted b ∩ (narrowFor (old := old) blocks pairs width apart).narrowColors b = narrow.omittedNarrow b ∧
      Disjoint (omitted b) (narrow.chosenColors b) := by
  have each (b : B) := narrow.exists_omittedColors b (by
    rw [Fintype.card_fin]
    exact Nat.sub_le _ _)
  exact ⟨fun b => (each b).choose,fun b => (each b).choose_spec⟩

theorem narrowColors_subset_pairUnavailable (omitted : B → Finset (Fin (D+1))) (b : B)
    (exactOmission :
      omitted b ∩ (narrowFor (old := old) blocks pairs width apart).narrowColors b = narrow.omittedNarrow b) :
    (narrowFor (old := old) blocks pairs width apart).narrowColors b ⊆
      pairUnavailable blocks pairs width apart narrow omitted b := by
  intro c small
  by_cases selected : c ∈ narrow.chosenColors b
  · exact Finset.mem_union_right _ selected
  · have omittedNarrow : c ∈ narrow.omittedNarrow b := Finset.mem_sdiff.mpr ⟨small,selected⟩
    rw [← exactOmission] at omittedNarrow
    exact Finset.mem_union_left _ (Finset.mem_inter.mp omittedNarrow).1

theorem narrowRows_unmatched (b : B) : narrow.chosenRows b ⊆ ComplementMatching.unmatched (blocks b) (pairs b) := by
  intro x hx
  have good := narrow.selectedRow_mem_goodRows b hx
  let L := ComplementMatching.narrowLayout old blocks pairs width (D+1) apart
  change x ∈ (if 0 < L.need b then L.goodRows b else ∅) at good
  split at good
  · exact Finset.sdiff_subset good
  · simpa using good

theorem pairLayout_sourceFree (omitted : B → Finset (Fin (D+1)))
    (u : PairLayout.ComplementUnit pairs) (x : V)
    (source : x ∈ (pairLayout blocks pairs width apart narrow legal omitted).sources u) :
    ¬(beforePairs blocks pairs width apart narrow).Domain x := by
  rintro ⟨c,hc⟩
  let P := pairLayout blocks pairs width apart narrow legal omitted
  have atBlock : x ∈ blocks u.1 := P.sources_inside u source
  have paired : x ∈ ComplementMatching.used (pairs u.1) := by
    rw [PairLayout.ofComplementMatching_sources blocks pairs legal apart (pairFixed blocks pairs width apart narrow)
      (pairUnavailable blocks pairs width apart narrow omitted)]
    exact Finset.mem_biUnion.mpr ⟨u.2,Finset.mem_attach _ _,source⟩
  cases oldColor : sparse.colors.color x with
  | some d => exact narrow.early_outside x ⟨d,oldColor⟩ u.1 atBlock
  | none =>
    change (sparse.colors.color x).or (narrow.selection.colors.color x) = some c at hc
    have color : narrow.selection.colors.color x=some c := by simpa [oldColor] using hc
    obtain ⟨j,event,_⟩ := (narrow.selection_color x c).mp color
    have usedRow : x ∈ narrow.chosenRows j.1 :=
      Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,event⟩
    have inUnmatched := narrowRows_unmatched blocks pairs width apart narrow j.1 usedRow
    have same : j.1=u.1 := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart ne) (Finset.mem_sdiff.mp inUnmatched).1 atBlock
    exact (Finset.mem_sdiff.mp inUnmatched).2 (same.symm ▸ paired)

theorem beforePairs_color_mem (omitted : B → Finset (Fin (D+1))) (b : B) (x : V) (c : Fin (D+1))
    (atBlock : x ∈ blocks b) (given : (beforePairs blocks pairs width apart narrow).colors.color x=some c) :
    c ∈ pairUnavailable blocks pairs width apart narrow omitted b := by
  cases oldColor : sparse.colors.color x with
  | some d => exact (narrow.early_outside x ⟨d,oldColor⟩ b atBlock).elim
  | none =>
    change (sparse.colors.color x).or (narrow.selection.colors.color x) = some c at given
    obtain ⟨j,row,color⟩ := (narrow.selection_color x c).mp (by simpa [oldColor] using given)
    have owner : j.1=b := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart ne)
        (row ▸ narrow.endpoints_in j (row_mem_endpoints old _)) atBlock
    have col : c ∈ narrow.chosenColors j.1 := Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,color⟩
    exact Finset.mem_union_right _ (owner ▸ col)

theorem beforePairs_head_mem (b : B) (z : V) (atBlock : z ∈ blocks b) (x : V)
    (arc : (beforePairs blocks pairs width apart narrow).HasArc x z) :
    z ∈ pairFixed blocks pairs width apart narrow b := by
  change (sparse.merge narrow.selection narrow.compatible_early).HasArc x z at arc
  rcases (Selection.merge_hasArc narrow.compatible_early x z).mp arc with oldArc | newArc
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨atBlock,x,oldArc⟩))
  · obtain ⟨j,_,isHead⟩ := (narrow.selection_head x z).mp newArc
    have endpoint := (mem_endpoints old (narrow.choice j) z).mpr (.inr isHead)
    have owner : j.1=b := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart ne) (narrow.endpoints_in j endpoint) atBlock
    have used : z ∈ narrow.usedVertices j.1 :=
      Finset.mem_biUnion.mpr ⟨j.2,Finset.mem_univ _,endpoint⟩
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (owner ▸ used))

theorem narrowUsedVertices_card_le (b : B) :
    (narrow.usedVertices b).card ≤ 2*(narrowFor (old := old) blocks pairs width apart).need b := by
    rw [Nat.mul_comm]
    unfold Layout.Result.usedVertices
    have count := Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (Fin ((narrowFor (old := old) blocks pairs width apart).need b)))
      (fun i => endpoints old (narrow.choice ⟨b,i⟩)) 2
      (fun i _ => endpoints_card_le_two old (narrow.choice ⟨b,i⟩))
    simpa only [Finset.card_univ,Fintype.card_fin] using count

include legal in
theorem pairFixed_card_le (b : B) :
    (pairFixed blocks pairs width apart narrow b).card ≤
      2*(pairs b).card+2*(narrowFor (old := old) blocks pairs width apart).need b+
        (sparseHeads blocks (sparse := sparse) b).card := by
  have bound := narrowUsedVertices_card_le blocks pairs width apart narrow b
  unfold pairFixed
  have union := Finset.card_union_le (ComplementMatching.used (pairs b))
    (narrow.usedVertices b ∪ sparseHeads blocks (sparse := sparse) b)
  have rest := Finset.card_union_le (narrow.usedVertices b) (sparseHeads blocks (sparse := sparse) b)
  rw [ComplementMatching.used_card (legal b)] at union
  omega

end
end WeakTotalColoring.DenseAssignments
