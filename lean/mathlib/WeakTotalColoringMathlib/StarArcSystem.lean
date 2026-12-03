import WeakTotalColoringMathlib.ArcComponentPartition
import WeakTotalColoringMathlib.StarPieceArcs
import Mathlib.Data.Fintype.Sigma

namespace WeakTotalColoring.StarSegmentation

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}

abbrev StarNeighbor (G : Graph V) (v : V) := {x : V // G.Adj v x}

/-- At each center the retained arcs have at most one predecessor and
one successor at each leaf. The old color at a head supplies the missing
color of the ordinary tail. -/
structure StarArcSystem (old : EdgeColoring G C) (missing : V → C) (ordinary : C → Prop) where
  next (v : V) : StarNeighbor G v → Option (StarNeighbor G v)
  injective (v : V) : ∀ {a b z}, next v a = some z → next v b = some z → a = b
  legal (v : V) : ∀ {x y}, next v x = some y →
    old.color v y.val y.property = missing x.val ∧ ordinary (old.color v x.val x.property)

namespace StarArcSystem

noncomputable section
open scoped Classical BigOperators

variable [Fintype V] {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop}
variable (d : StarArcSystem old missing ordinary)

def componentSites (v : V) : Finset (Finset (StarNeighbor G v)) :=
  arcComponentSets (d.next v) (d.injective v)

abbrev Component (v : V) := {s // s ∈ d.componentSites v}

def component {v : V} (k : d.Component v) : ArcComponent (d.next v) :=
  (arcComponentSets_has_shape (d.next v) (d.injective v) k.property).choose

theorem component_set {v : V} (k : d.Component v) : (d.component k).vertexSet = k.val :=
  (arcComponentSets_has_shape (d.next v) (d.injective v) k.property).choose_spec

theorem component_unique (v : V) (x : StarNeighbor G v) :
    ∃! k : d.Component v, x ∈ k.val := by
  obtain ⟨s, ⟨named, atSite⟩, unique⟩ := arcComponentSets_one (d.next v) (d.injective v) x
  refine ⟨⟨s,named⟩, atSite, ?_⟩
  intro k hit
  exact Subtype.ext (unique k.val ⟨k.property, hit⟩)

def ordered {v : V} (k : d.Component v) : OrderedLeaves old missing ordinary (d.component k).length where
  center := v
  leaf i := ((d.component k).leaf i).val
  adjacent i := ((d.component k).leaf i).property
  distinct eq := (d.component k).distinct (Subtype.ext eq)

theorem ordered_valid {v : V} (k : d.Component v) :
    if (d.component k).cyclic then (d.ordered k).IsCycle else (d.ordered k).IsPath := by
  let comp := d.component k
  have allows (i j : Fin comp.length) (arc : componentSuccessor comp.cyclic i = some j) :
      (d.ordered k).AllowsArc i j := by
    have h := comp.outgoing i
    rw [arc, Option.map_some] at h
    exact d.legal v h
  change if comp.cyclic then (d.ordered k).IsCycle else (d.ordered k).IsPath
  by_cases cycle : comp.cyclic = true
  · rw [if_pos cycle]
    intro i
    exact allows i (cycleNext i) (by simp [componentSuccessor, cycle])
  · rw [if_neg cycle]
    intro i step
    have advance : i.val+1 < comp.length := step
    exact allows i ⟨i.val+1,advance⟩ (by simp [componentSuccessor, cycle, OrderedLeaves.pathSuccessor, advance])

def segmentLists {v : V} (k : d.Component v) (L : Nat) : Finset (List (Fin (d.component k).length)) :=
  pieceFamily (componentPieces (d.component k).length L (d.component k).cyclic)

abbrev Segment {v : V} (k : d.Component v) (L : Nat) := {xs // xs ∈ d.segmentLists k L}

def segmentOperation {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L) : StarOperation old missing :=
  (d.ordered k).pieceOperation (d.component k).cyclic (d.ordered_valid k) seg.val seg.property

theorem segmentOperation_center {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L) :
    (d.segmentOperation seg).center = v :=
  (d.ordered k).pieceOperation_center _ _ _ seg.property

theorem segmentOperation_size {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L) :
    0 < (d.segmentOperation seg).size ∧ (d.segmentOperation seg).size ≤ L :=
  (d.ordered k).pieceOperation_size_bounds _ _ _ seg.property

theorem segmentOperation_one_terminal {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L) :
    let op := d.segmentOperation seg
    ∀ i j, op.next i = none → op.next j = none → i = j :=
  (d.ordered k).pieceOperation_one_terminal _ _ _ seg.property

theorem segmentOperation_leaf {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L)
    (i : Fin (d.component k).length) :
    (∃ j, (d.segmentOperation seg).leaf j = ((d.component k).leaf i).val) ↔ i ∈ seg.val :=
  (d.ordered k).pieceOperation_has_leaf_iff _ _ _ seg.property i

theorem segmentOperation_target {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L) :
    let op := d.segmentOperation seg
    ∀ j, op.isTarget j ↔ ordinary (old.color op.center (op.leaf j) (op.leaf_adj j)) :=
  (d.ordered k).pieceOperation_target_iff_ordinary _ _ _ seg.property

def segmentWeight {v : V} {k : d.Component v} {L : Nat} (positive : 0 < L)
    (base : Rat) (xs : List (Fin (d.component k).length)) : Rat :=
  pieceWeight (componentLaw (d.component k).length L (d.component k).nonempty positive)
    (componentPieces (d.component k).length L (d.component k).cyclic) base xs

theorem segment_occupancy {v : V} {k : d.Component v} {L : Nat} (positive : 0 < L)
    (base : Rat) (i : Fin (d.component k).length) :
    (∑ xs ∈ (d.segmentLists k L).filter (fun xs => i ∈ xs), d.segmentWeight (k := k) positive base xs) = base :=
  component_occupancy (d.component k).nonempty positive (d.component k).cyclic i base

theorem segment_count_at_leaf {v : V} {k : d.Component v} (L : Nat) (i : Fin (d.component k).length) :
    ((d.segmentLists k L).filter (fun xs => i ∈ xs)).card ≤ L^2 :=
  component_piece_count (d.component k).cyclic i

end
end StarArcSystem
end WeakTotalColoring.StarSegmentation
