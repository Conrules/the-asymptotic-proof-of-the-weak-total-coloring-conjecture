import WeakTotalColoringMathlib.ModeratePinned
import WeakTotalColoringMathlib.DenseHeavySetup

namespace WeakTotalColoring.DenseAssignments

open PointChoices GraphFinsets NarrowCells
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
variable (valid : (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).Valid
  (beforePairs blocks pairs width apart narrow) s)
variable {t : ModerateUnit narrow legal omitted lightCap initialLoss valid → Option V}
variable (selected : ((moderateLayout narrow legal omitted lightCap initialLoss valid).plan old).Valid
  (beforeModerate narrow legal omitted lightCap initialLoss valid) t)

include selected in
theorem beforeNeutral_inside_clear (b : B) (x : V) (inside : x ∈ blocks b) (c : Fin (D+1))
    (remaining : c ∈ postModerateColors narrow legal omitted lightCap initialLoss valid b) :
    (beforeNeutral narrow legal omitted lightCap initialLoss valid selected).colors.color x ≠ some c := by
  intro used
  let m := moderateLayout narrow legal omitted lightCap initialLoss valid
  let earlier := beforeModerate narrow legal omitted lightCap initialLoss valid
  change ((m.plan old).merge earlier selected).colors.color x = some c at used
  have unused := (Finset.mem_sdiff.mp remaining).2
  rcases ((m.plan old).merge_color earlier selected x c).mp used with before | after
  · exact unused (Finset.mem_union_left _
      (beforeModerate_color_mem narrow legal omitted lightCap initialLoss valid b x c inside before))
  · obtain ⟨u,y,picked,labeled⟩ := after
    have good := (selected.allowed u y picked).1
    obtain ⟨rfl,equal⟩ := (m.part_color good x c).mp labeled
    have same : u.1=b := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart ne) (m.rowsInside _ good.1) inside
    have cEq : u.2.val=c := equal
    have listed : c ∈ unusedModerate narrow legal omitted lightCap initialLoss valid u.1 :=
      cEq ▸ u.2.property
    exact unused (Finset.mem_union_right _ (same ▸ listed))

theorem postModerateColor_not_moderate (b : B) (c : Fin (D+1))
    (remaining : c ∈ postModerateColors narrow legal omitted lightCap initialLoss valid b) :
    c ∉ moderateColors old (beforeModerate narrow legal omitted lightCap initialLoss valid) (blocks b) initialLoss lightCap := by
  intro ranked
  have unused := (Finset.mem_sdiff.mp remaining).2
  exact unused (Finset.mem_union_right _
    (Finset.mem_sdiff.mpr ⟨ranked,fun h => unused (Finset.mem_union_left _ h)⟩))

include selected in
theorem beforeNeutral_exterior_light (b : B) (c : Fin (D+1))
    (remaining : c ∈ postModerateColors narrow legal omitted lightCap initialLoss valid b)
    (columnRowsLight : ∀ b x, x ∈ singletonRows narrow b →
      ∀ d, exteriorWeight G (blocks d) x ≤ lightCap) (x : V)
    (labeled : (beforeNeutral narrow legal omitted lightCap initialLoss valid selected).colors.color x=some c) :
    exteriorWeight G (blocks b) x ≤ lightCap := by
  let m := moderateLayout narrow legal omitted lightCap initialLoss valid
  let earlier := beforeModerate narrow legal omitted lightCap initialLoss valid
  change ((m.plan old).merge earlier selected).colors.color x = some c at labeled
  rcases ((m.plan old).merge_color earlier selected x c).mp labeled with before | after
  · exact light_of_not_moderate old earlier (blocks b) initialLoss lightCap c
      (postModerateColor_not_moderate narrow legal omitted lightCap initialLoss valid b c remaining) before
  · obtain ⟨u,y,picked,hit⟩ := after
    have good := (selected.allowed u y picked).1
    obtain ⟨rfl,_⟩ := (m.part_color good x c).mp hit
    exact columnRowsLight u.1 x good.1 b

include selected in
theorem beforeNeutral_cover
    (completePair : ∀ u, ∃ c, s u=some c)
    (sparseCovers : ∀ x, (∀ b, x ∉ blocks b) → sparse.Domain x) (x : V) :
    (beforeNeutral narrow legal omitted lightCap initialLoss valid selected).Domain x ∨
      ∃ b, x ∈ postModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b := by
  let early := beforePairs blocks pairs width apart narrow
  let pairPlan := pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss
  let pair := pairLayout blocks pairs width apart narrow legal omitted
  let joined := beforeModerate narrow legal omitted lightCap initialLoss valid
  let m := moderateLayout narrow legal omitted lightCap initialLoss valid
  let columnPlan := m.plan old
  have oldDomain (h : early.Domain x) :
      (beforeNeutral narrow legal omitted lightCap initialLoss valid selected).Domain x :=
    (Selection.merge_domain (columnPlan.chosen_compatible joined selected) x).mpr
      (.inl ((Selection.merge_domain (pairPlan.chosen_compatible early valid) x).mpr (.inl h)))
  by_cases inside : ∃ b, x ∈ blocks b
  · obtain ⟨b,atBlock⟩ := inside
    by_cases paired : x ∈ ComplementMatching.used (pairs b)
    · rw [PairLayout.ofComplementMatching_sources blocks pairs legal apart (pairFixed blocks pairs width apart narrow)
        (pairUnavailable blocks pairs width apart narrow omitted)] at paired
      obtain ⟨e,_,source⟩ := Finset.mem_biUnion.mp paired
      let u : PairLayout.ComplementUnit pairs := ⟨b,e⟩
      obtain ⟨c,picked⟩ := completePair u
      have cAssigned := (pair.chosen_color_iff early lightCap initialLoss valid x c).mpr ⟨u,picked,source⟩
      exact .inl ((Selection.merge_domain (columnPlan.chosen_compatible joined selected) x).mpr
        (.inl ((Selection.merge_domain (pairPlan.chosen_compatible early valid) x).mpr (.inr ⟨c,cAssigned⟩))))
    · by_cases narrowed : x ∈ narrow.chosenRows b
      · obtain ⟨j,_,chosen⟩ := Finset.mem_image.mp narrowed
        have cAssigned := (narrow.selection_color x (narrow.choice ⟨b,j⟩).2).mpr ⟨⟨b,j⟩,chosen,rfl⟩
        exact .inl (oldDomain ((Selection.merge_domain narrow.compatible_early x).mpr (.inr ⟨_,cAssigned⟩)))
      · by_cases moderate : x ∈ chosenModerateRows narrow legal omitted lightCap initialLoss valid (t := t) b
        · obtain ⟨u,_,picked⟩ := (PairLayout.mem_valuesIn _ _ _).mp moderate
          have good := (selected.allowed u x picked).1
          have h := (columnPlan.chosen_color joined selected x (m.color u)).mpr
            ⟨u,x,picked,(m.part_color good x (m.color u)).mpr ⟨rfl,rfl⟩⟩
          exact .inl ((Selection.merge_domain (columnPlan.chosen_compatible joined selected) x).mpr (.inr ⟨_,h⟩))
        · exact .inr ⟨b,Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨atBlock,paired⟩,narrowed⟩,moderate⟩⟩
  · exact .inl (oldDomain ((Selection.merge_domain narrow.compatible_early x).mpr
      (.inl (sparseCovers x (fun b hx => inside ⟨b,hx⟩)))))

include selected in
theorem beforeNeutral_sparse_arc (x z : V)
    (arc : (beforeNeutral narrow legal omitted lightCap initialLoss valid selected).HasArc x z)
    (outside : ∀ b, x ∉ blocks b) : sparse.HasArc x z := by
  let early := beforePairs blocks pairs width apart narrow
  let pairPlan := pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss
  let pair := pairLayout blocks pairs width apart narrow legal omitted
  let joined := beforeModerate narrow legal omitted lightCap initialLoss valid
  let m := moderateLayout narrow legal omitted lightCap initialLoss valid
  change ((m.plan old).merge joined selected).HasArc x z at arc
  rcases ((m.plan old).merge_arc joined selected x z).mp arc with earlier | fromColumn
  · change (pairPlan.merge early valid).HasArc x z at earlier
    rcases (pairPlan.merge_arc early valid x z).mp earlier with first | fromPair
    · change (sparse.merge narrow.selection narrow.compatible_early).HasArc x z at first
      rcases (Selection.merge_hasArc narrow.compatible_early x z).mp first with fromSparse | fromNarrow
      · exact fromSparse
      · obtain ⟨j,row,_⟩ := (narrow.selection_head x z).mp fromNarrow
        exact False.elim (outside j.1 (row ▸ narrow.endpoints_in j (row_mem_endpoints old _)))
    · obtain ⟨u,c,picked,arc⟩ := fromPair
      obtain ⟨whereAt,_⟩ := (pair.part_arc old early lightCap initialLoss (valid.allowed u c picked).1 x z).mp arc
      exact False.elim (outside (pair.owner u) (pair.sources_inside u whereAt))
  · obtain ⟨u,y,picked,arc⟩ := fromColumn
    have good := (selected.allowed u y picked).1
    obtain ⟨rfl,_⟩ := (m.part_arc good x z).mp arc
    exact False.elim (outside (m.owner u) (m.rowsInside _ good.1))

end
end WeakTotalColoring.DenseAssignments
