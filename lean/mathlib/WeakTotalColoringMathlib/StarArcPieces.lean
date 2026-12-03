import WeakTotalColoringMathlib.StarArcSystem
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.StarSegmentation.StarArcSystem

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}
variable [Fintype V] {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop}
variable (d : StarArcSystem old missing ordinary)

noncomputable section
open scoped Classical BigOperators

abbrev PieceKey (L : Nat) := Σ v : V, Σ k : d.Component v, d.Segment k L

def operationOfKey {L : Nat} (key : d.PieceKey L) : StarOperation old missing :=
  d.segmentOperation key.2.2

def weightOfKey {L : Nat} (positive : 0 < L) (base : Rat) (key : d.PieceKey L) : Rat :=
  d.segmentWeight (k := key.2.1) positive base key.2.2.val

def keyAtPosition {L : Nat} (v x : V) (key : d.PieceKey L) : Prop :=
  (d.operationOfKey key).center = v ∧ ∃ i, (d.operationOfKey key).leaf i = x

def keysAtPosition (L : Nat) (v x : V) : Finset (d.PieceKey L) :=
  Finset.univ.filter (d.keyAtPosition v x)

theorem keysAtPosition_mem {L : Nat} (v x : V) (key : d.PieceKey L) :
    key ∈ d.keysAtPosition L v x ↔ d.keyAtPosition v x key := by
  simp [keysAtPosition]

theorem key_center {L : Nat} (key : d.PieceKey L) :
    (d.operationOfKey key).center = key.1 :=
  d.segmentOperation_center key.2.2

theorem key_at_neighbor {L : Nat} {v x : V} (notAdjacent : ¬ G.Adj v x) :
    d.keysAtPosition L v x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro key hk
  obtain ⟨center, j, leaf⟩ := (d.keysAtPosition_mem v x key).mp hk
  exact notAdjacent (center ▸ leaf ▸ (d.operationOfKey key).leaf_adj j)

theorem segment_leaf_origin {v : V} {k : d.Component v} {L : Nat} (seg : d.Segment k L)
    (x : V) (member : ∃ j, (d.segmentOperation seg).leaf j = x) :
    ∃ i ∈ seg.val, ((d.component k).leaf i).val = x := by
  have h := (d.ordered k).pieceOperation_leafList (d.component k).cyclic (d.ordered_valid k) seg.val seg.property
  unfold OrderedLeaves.operationLeafList at h
  have atList := List.mem_ofFn.mpr member
  rw [show List.ofFn (d.segmentOperation seg).leaf = seg.val.map (d.ordered k).leaf from h] at atList
  exact List.mem_map.mp atList

private def segmentRow {v : V} (k : d.Component v) (L : Nat) (i : Fin (d.component k).length) :
    Finset (List (Fin (d.component k).length)) :=
  (d.segmentLists k L).filter (fun xs => i ∈ xs)

private def keyOfSegmentAt {v : V} (k : d.Component v) (L : Nat) (i : Fin (d.component k).length)
    (seg : d.segmentRow k L i) :
    d.keysAtPosition L v ((d.component k).leaf i).val :=
  let s : d.Segment k L := ⟨seg.val, (Finset.mem_filter.mp seg.property).1⟩
  let key : d.PieceKey L := ⟨v, k, s⟩
  ⟨key, (d.keysAtPosition_mem _ _ key).mpr ⟨d.segmentOperation_center s,
    (d.segmentOperation_leaf s i).mpr (Finset.mem_filter.mp seg.property).2⟩⟩

private theorem keyOfSegmentAt_bijective {v : V} (k : d.Component v) (L : Nat)
    (i : Fin (d.component k).length) : Function.Bijective (d.keyOfSegmentAt k L i) := by
  constructor
  · intro a b eq
    have h := congrArg Subtype.val eq
    have s := (Sigma.mk.inj_iff.mp h).2
    have t := eq_of_heq s
    have h' := (Sigma.mk.inj_iff.mp t).2
    exact Subtype.ext (congrArg (fun z : d.Segment k L => z.val) (eq_of_heq h'))
  · rintro ⟨⟨v', k', seg⟩, present⟩
    obtain ⟨center, has⟩ := (d.keysAtPosition_mem v _ ⟨v', k', seg⟩).mp present
    have veq : v' = v := (d.segmentOperation_center seg).symm.trans center
    subst v'
    obtain ⟨j, inList, same⟩ := d.segment_leaf_origin seg _ has
    let x := (d.component k).leaf i
    have includedK : x ∈ k.val := by
      rw [← d.component_set k]
      exact ((d.component k).mem_vertexSet x).mpr ⟨i, rfl⟩
    have includedK' : x ∈ k'.val := by
      rw [← d.component_set k']
      exact ((d.component k').mem_vertexSet x).mpr ⟨j, Subtype.ext same⟩
    obtain ⟨choice, _, one⟩ := d.component_unique v x
    have eq : k' = k := (one k' includedK').trans (one k includedK).symm
    subst k'
    have ij : j = i := (d.component k).distinct (Subtype.ext same)
    subst j
    let selected : d.segmentRow k L i :=
      ⟨seg.val, Finset.mem_filter.mpr ⟨seg.property, inList⟩⟩
    exact ⟨selected, rfl⟩

private def keyOfSegmentEquiv {v : V} (k : d.Component v) (L : Nat)
    (i : Fin (d.component k).length) :
    d.segmentRow k L i ≃ d.keysAtPosition L v ((d.component k).leaf i).val :=
  Equiv.ofBijective (d.keyOfSegmentAt k L i) (d.keyOfSegmentAt_bijective k L i)

theorem keysAtPosition_card_le (L : Nat) (v x : V) :
    (d.keysAtPosition L v x).card ≤ L^2 := by
  by_cases adjacent : G.Adj v x
  · let neighbor : StarNeighbor G v := ⟨x, adjacent⟩
    obtain ⟨k, inK, _⟩ := d.component_unique v neighbor
    rw [← d.component_set k] at inK
    obtain ⟨i, same⟩ := ((d.component k).mem_vertexSet neighbor).mp inK
    have count := Fintype.card_congr (d.keyOfSegmentEquiv k L i)
    rw [Fintype.card_coe, Fintype.card_coe] at count
    have atX : ((d.component k).leaf i).val = x := congrArg Subtype.val same
    rw [atX] at count
    rw [← count]
    exact d.segment_count_at_leaf L i
  · rw [d.key_at_neighbor adjacent, Finset.card_empty]
    exact Nat.zero_le _

theorem weightOfKey_nonneg {L : Nat} (positive : 0 < L) {base : Rat} (nonneg : 0 ≤ base)
    (key : d.PieceKey L) : 0 ≤ d.weightOfKey positive base key :=
  pieceWeight_nonneg _ _ nonneg _

theorem keysAtPosition_weight {L : Nat} (positive : 0 < L) (base : Rat) (v x : V)
    (adjacent : G.Adj v x) :
    (∑ key ∈ d.keysAtPosition L v x, d.weightOfKey positive base key) = base := by
  let neighbor : StarNeighbor G v := ⟨x, adjacent⟩
  obtain ⟨k, inK, _⟩ := d.component_unique v neighbor
  rw [← d.component_set k] at inK
  obtain ⟨i, same⟩ := ((d.component k).mem_vertexSet neighbor).mp inK
  have atX : ((d.component k).leaf i).val = x := congrArg Subtype.val same
  have weights := Fintype.sum_equiv (d.keyOfSegmentEquiv k L i)
    (fun seg => d.segmentWeight (k := k) positive base seg.val)
    (fun key => d.weightOfKey positive base key.val) (fun _ => rfl)
  simp only [Finset.sum_coe_sort] at weights
  rw [atX] at weights
  rw [← weights]
  exact d.segment_occupancy positive base i

/-- The position's internal weight comes from the segments in which its
leaf has a retained successor. -/
def internalAtPosition {L : Nat} (positive : 0 < L) (base : Rat) (v x : V) : Rat :=
  ∑ key ∈ (d.keysAtPosition L v x).filter (fun key =>
    ∃ p, (d.operationOfKey key).leaf p = x ∧ ((d.operationOfKey key).next p).isSome = true),
    d.weightOfKey positive base key

theorem internalAtPosition_le {L : Nat} (positive : 0 < L) {base : Rat} (nonneg : 0 ≤ base)
    (v x : V) (adjacent : G.Adj v x) :
    d.internalAtPosition positive base v x ≤ base := by
  calc
    _ ≤ ∑ key ∈ d.keysAtPosition L v x, d.weightOfKey positive base key := by
      unfold internalAtPosition
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun key _ _ => d.weightOfKey_nonneg positive nonneg key
    _ = _ := d.keysAtPosition_weight positive base v x adjacent

private theorem internalAtPosition_of_indexedArc {L : Nat} (positive : 0 < L) {base : Rat} (nonneg : 0 ≤ base)
    {v : V} (k : d.Component v) {i j : Fin (d.component k).length}
    (arc : componentSuccessor (d.component k).cyclic i = some j) :
    base*(1-2/(L : Rat)) ≤
      d.internalAtPosition positive base v ((d.component k).leaf i).val := by
  let comp := d.component k
  let x := (comp.leaf i).val
  let P := d.keyOfSegmentEquiv k L i
  let f : d.PieceKey L → Rat := fun key =>
    if ∃ p, (d.operationOfKey key).leaf p=x ∧ ((d.operationOfKey key).next p).isSome = true
    then d.weightOfKey positive base key else 0
  have transfer := Fintype.sum_equiv P (fun s => f (P s).val) (fun key => f key.val) (fun _ => rfl)
  simp only [Finset.sum_coe_sort] at transfer
  unfold internalAtPosition
  rw [Finset.sum_filter]
  change base*(1-2/(L : Rat)) ≤ ∑ key ∈ d.keysAtPosition L v x, f key
  rw [← transfer]
  have lower := (component_arc_weight_bounds comp.nonempty positive comp.cyclic arc nonneg).1
  change base*(1-2/(L : Rat)) ≤
    ∑ xs ∈ (d.segmentLists k L).filter (fun xs => i ∈ xs ∧ j ∈ xs),
      d.segmentWeight (k := k) positive base xs at lower
  rw [← Finset.filter_filter, Finset.sum_filter, ← Finset.sum_coe_sort] at lower
  apply lower.trans
  apply Finset.sum_le_sum
  intro seg _
  by_cases atHead : j ∈ seg.val
  · let listed : d.Segment k L := ⟨seg.val, (Finset.mem_filter.mp seg.property).1⟩
    have survives := (d.ordered k).pieceOperation_keepsArc comp.cyclic (d.ordered_valid k) listed.val listed.property
      (Finset.mem_filter.mp seg.property).2 atHead arc
    obtain ⟨p,q,source,_,shift⟩ := survives
    have shifted : (((d.ordered k).pieceOperation comp.cyclic (d.ordered_valid k)
        listed.val listed.property).next p).isSome = true := by simp [shift]
    have internal : ∃ p, (d.operationOfKey (P seg).val).leaf p = x ∧
        ((d.operationOfKey (P seg).val).next p).isSome = true := ⟨p, source, shifted⟩
    have value : f (P seg).val = d.segmentWeight (k := k) positive base seg.val := if_pos internal
    simp [atHead, value]
  · rw [if_neg atHead]
    unfold f
    split
    · exact d.weightOfKey_nonneg positive nonneg _
    · exact le_rfl

theorem internalAtPosition_ge_of_arc {L : Nat} (positive : 0 < L) {base : Rat} (nonneg : 0 ≤ base)
    (v : V) {x y : StarNeighbor G v} (arc : d.next v x = some y) :
    base*(1-2/(L : Rat)) ≤ d.internalAtPosition positive base v x.val := by
  obtain ⟨k, has, _⟩ := d.component_unique v x
  rw [← d.component_set k] at has
  obtain ⟨i, exactLeaf⟩ := ((d.component k).mem_vertexSet x).mp has
  have nextEq := (d.component k).outgoing i
  rw [exactLeaf, arc] at nextEq
  cases eq : componentSuccessor (d.component k).cyclic i with
  | none => simp [eq] at nextEq
  | some j =>
    rw [← exactLeaf]
    exact d.internalAtPosition_of_indexedArc positive nonneg k eq

end
end WeakTotalColoring.StarSegmentation.StarArcSystem
