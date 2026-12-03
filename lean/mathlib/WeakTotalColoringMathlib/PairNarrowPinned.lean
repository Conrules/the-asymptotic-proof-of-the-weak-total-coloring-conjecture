import WeakTotalColoringMathlib.PairModerateSetup
import WeakTotalColoringMathlib.DensePinnedCut

namespace WeakTotalColoring.DenseAssignments

open PointChoices NarrowCells GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] [Fintype B]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}

def localArcs (chosen : Selection old) (T : Finset V) : Finset (V×V) :=
  (T ×ˢ T).filter fun e => chosen.HasArc e.1 e.2

theorem mem_localArcs (chosen : Selection old) (T : Finset V) (x z : V) :
    (x,z) ∈ localArcs chosen T ↔ x ∈ T ∧ z ∈ T ∧ chosen.HasArc x z := by
  simp [localArcs,and_assoc]

theorem arc_ne (chosen : Selection old) {x z : V} (arc : chosen.HasArc x z) : x ≠ z := by
  obtain ⟨c,color⟩ := chosen.head_colored arc
  have edge := ((chosen.head_spec color).mp arc).1
  intro same
  subst z
  simp [Graph.Adj,G.loopless] at edge

theorem arc_head_eq (chosen : Selection old) {x y z : V}
    (left : chosen.HasArc x y) (right : chosen.HasArc x z) : y=z :=
  Option.some.inj (left.symm.trans right)

variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}
variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
variable (omitted : B → Finset (Fin (D+1))) (lightCap initialLoss : Nat)
variable {s : PairLayout.ComplementUnit pairs → Option (Fin (D+1))}

variable (valid : (pairPlanAfterNarrow blocks pairs width apart narrow legal omitted lightCap initialLoss).Valid (beforePairs blocks pairs width apart narrow) s)

include valid in
theorem pairHead_mem_and_avoids (b : B) (z : V) (hz : z ∈ (pairLayout blocks pairs width apart narrow legal omitted).usedHeads old s b) :
    z ∈ blocks b ∧ z ∉ pairFixed blocks pairs width apart narrow b := by
  obtain ⟨u,atBlock,appears⟩ := Finset.mem_biUnion.mp hz
  have own : (pairLayout blocks pairs width apart narrow legal omitted).owner u=b := (Finset.mem_filter.mp atBlock).2
  cases e : s u with
  | none => simp [e] at appears
  | some c =>
    have atHead : z ∈ (pairLayout blocks pairs width apart narrow legal omitted).localHeads old u c := by simpa [e] using appears
    obtain ⟨x,source,h⟩ := (PairLayout.mem_valuesIn _ _ _).mp atHead
    have cell := (head_eq_some old (x,c) z).mp h
    have good := (valid.allowed u c e).1
    obtain ⟨y,inside,clear,actual⟩ := good.2.1 x source
    obtain rfl := old.headCell_unique_head cell actual
    exact own ▸ ⟨inside,clear⟩

theorem localNarrow_endpoints (b : B) (e : V×V) (recorded : e ∈ localArcs narrow.selection (blocks b)) :
    e.1 ∉ ComplementMatching.used (pairs b) ∧
      ∀ x, DenseAssignments.IsEnd e x → x ∈ narrow.usedVertices b := by
  have ⟨atRow,_,arc⟩ := (mem_localArcs _ _ _ _).mp recorded
  obtain ⟨j,row,head⟩ := (narrow.selection_head e.1 e.2).mp arc
  have own : j.1=b := by
    by_contra ne
    exact Finset.disjoint_left.mp (apart ne)
      (row ▸ narrow.endpoints_in j (row_mem_endpoints old _)) atRow
  have picked : e.1 ∈ narrow.chosenRows j.1 := Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,row⟩
  have free := narrowRows_unmatched blocks pairs width apart narrow b (own ▸ picked)
  refine ⟨(Finset.mem_sdiff.mp free).2,?_⟩
  intro x endpoint
  have atEndpoint : x ∈ NarrowCells.endpoints old (narrow.choice j) := by
    exact (mem_endpoints old _ _).mpr
      (endpoint.elim (fun h => .inl (h.trans row.symm)) (fun h => .inr (head.trans (congrArg some h.symm))))
  have used : x ∈ narrow.usedVertices j.1 :=
    Finset.mem_biUnion.mpr ⟨j.2,Finset.mem_univ _,atEndpoint⟩
  exact own ▸ used

theorem localNarrow_disjointEnds (b : B) : DisjointEnds (localArcs narrow.selection (blocks b)) := by
  intro e he f hf x atE atF
  have first := (mem_localArcs _ _ _ _).mp he |>.2.2
  have other := (mem_localArcs _ _ _ _).mp hf |>.2.2
  obtain ⟨j,row,head⟩ := (narrow.selection_head e.1 e.2).mp first
  obtain ⟨k,row',head'⟩ := (narrow.selection_head f.1 f.2).mp other
  have endpoint {i : (narrowFor (old := old) blocks pairs width apart).Slot} {g : V×V}
      (a : (narrow.choice i).1=g.1) (d : NarrowCells.head old (narrow.choice i)=some g.2)
      (atG : DenseAssignments.IsEnd g x) : x ∈ NarrowCells.endpoints old (narrow.choice i) :=
    (mem_endpoints old _ _).mpr
      (atG.elim (fun h => .inl (h.trans a.symm)) (fun h => .inr (d.trans (congrArg some h.symm))))
  have same : j=k := by
    by_contra ne
    exact Finset.disjoint_left.mp (narrow.endpoints_disjoint ne) (endpoint row head atE) (endpoint row' head' atF)
  subst k
  exact Prod.ext (row.symm.trans row') (Option.some.inj (head.symm.trans head'))

include valid in
theorem exists_paired_narrow_bit (b : B) :
    ∃ bit : V → Bool,
      (∀ x ∈ ComplementMatching.used (pairs b), bit x = false) ∧
      (∀ z ∈ (pairLayout blocks pairs width apart narrow legal omitted).usedHeads old s b, bit z = true) ∧
      ∀ e ∈ localArcs narrow.selection (blocks b), bit e.1 ≠ bit e.2 := by
  apply exists_pair_narrow_cut
  · apply Finset.disjoint_left.mpr
    intro z source head
    exact (pairHead_mem_and_avoids narrow legal omitted lightCap initialLoss valid b z head).2
      (Finset.mem_union_left _ source)
  · intro e arc
    exact (localNarrow_endpoints narrow b e arc).1
  · intro e arc z endpoint head
    have used := (localNarrow_endpoints narrow b e arc).2 z endpoint
    exact (pairHead_mem_and_avoids narrow legal omitted lightCap initialLoss valid b z head).2
      (Finset.mem_union_right _ (Finset.mem_union_left _ used))
  · intro e h
    exact arc_ne narrow.selection ((mem_localArcs _ _ _ _).mp h).2.2
  · exact localNarrow_disjointEnds narrow b

end
end WeakTotalColoring.DenseAssignments
