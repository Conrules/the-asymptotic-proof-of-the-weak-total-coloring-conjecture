import WeakTotalColoringMathlib.DenseDecomposition
import WeakTotalColoringMathlib.Section5CutLayout

namespace WeakTotalColoring.DenseAssignments.DenseDecomposition

open GraphFinsets
open scoped Classical
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {D scale exponent : Nat}
variable (partition : DenseDecomposition G D scale exponent)

/-- The actual cells for the cut tests are the dense blocks and the
single remaining sparse set. -/
def cutTag (x : V) : Option partition.Index :=
  if h : ∃ b, x ∈ partition.blocks b then some h.choose else none

@[simp] theorem cutTag_some (x : V) (b : partition.Index) :
    partition.cutTag x = some b ↔ x ∈ partition.blocks b := by
  unfold cutTag
  split
  · rename_i present
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ present.choose_spec
    · intro belongs
      apply congrArg some
      by_contra different
      exact Finset.disjoint_left.mp (partition.blocks_disjoint different) present.choose_spec belongs
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · intro h
      exact False.elim (absent ⟨b,h⟩)

@[simp] theorem cutTag_none (x : V) :
    partition.cutTag x = none ↔ x ∈ partition.sparse := by
  by_cases h : ∃ b, x ∈ partition.blocks b
  · rw [cutTag, dif_pos h]
    constructor
    · intro impossible
      cases impossible
    · intro outside
      exact False.elim ((partition.mem_sparse x).mp outside _ h.choose_spec)
  · rw [cutTag, dif_neg h]
    exact ⟨fun _ => (partition.mem_sparse x).mpr (fun b belongs => h ⟨b,belongs⟩),fun _ => rfl⟩

/-- Dense vertices share one tag in each block. Each sparse vertex has
its own tag when treated as an individual unit. -/
def unitTag (x : V) : partition.Index ⊕ V :=
  (partition.cutTag x).elim (.inr x) Sum.inl

theorem unitTag_block (x : V) (b : partition.Index) (inside : x ∈ partition.blocks b) :
    partition.unitTag x = .inl b := by
  rw [unitTag, (partition.cutTag_some x b).mpr inside]
  rfl

theorem unitTag_sparse (x : V) (outside : x ∈ partition.sparse) :
    partition.unitTag x = .inr x := by
  rw [unitTag, (partition.cutTag_none x).mpr outside]
  rfl

theorem unitTag_eq_iff (x y : V) :
    partition.unitTag x = partition.unitTag y ↔
      (∃ b, x ∈ partition.blocks b ∧ y ∈ partition.blocks b) ∨ (x = y ∧ x ∈ partition.sparse) := by
  constructor
  · intro same
    unfold unitTag at same
    cases tx : partition.cutTag x with
    | none =>
      cases ty : partition.cutTag y with
      | none => exact .inr ⟨Sum.inr.inj (by simpa only [tx,ty,Option.elim_none] using same),
          (partition.cutTag_none x).mp tx⟩
      | some b => simp [tx,ty] at same
    | some b =>
      cases ty : partition.cutTag y with
      | none => simp [tx,ty] at same
      | some c =>
        have both : b = c := Sum.inl.inj (by simpa only [tx,ty,Option.elim_some] using same)
        exact .inl ⟨b,(partition.cutTag_some x b).mp tx,
          both.symm ▸ (partition.cutTag_some y c).mp ty⟩
  · rintro (⟨b, hx, hy⟩ | ⟨rfl,_⟩)
    · rw [partition.unitTag_block x b hx, partition.unitTag_block y b hy]
    · rfl

def owner (fallback : partition.Index) (x : V) : partition.Index :=
  (partition.cutTag x).getD fallback

theorem owner_eq (fallback : partition.Index) (b : partition.Index) (x : V) (inside : x ∈ partition.blocks b) :
    partition.owner fallback x = b := by
  rw [owner, (partition.cutTag_some x b).mpr inside]
  rfl

section Cut
variable {n : Nat} {K : Graph (Fin n)} (blocks : DenseDecomposition K D scale exponent)

theorem cutSubset_block (v x : Fin n) (b : blocks.Index) :
    x ∈ ColorCut.cutSubset K blocks.cutTag v (some (some b)) ↔ x ∈ neighbors K v ∩ blocks.blocks b := by
  simp only [ColorCut.cutSubset, List.mem_filter, ColorCut.mem_cutNeighbors, decide_eq_true_iff,
    cutTag_some, Finset.mem_inter, mem_neighbors]

theorem cutSubset_sparse (v x : Fin n) :
    x ∈ ColorCut.cutSubset K blocks.cutTag v (some none) ↔ x ∈ neighbors K v ∩ blocks.sparse := by
  simp only [ColorCut.cutSubset, List.mem_filter, ColorCut.mem_cutNeighbors, decide_eq_true_iff,
    cutTag_none, Finset.mem_inter, mem_neighbors]

theorem cutSubset_block_length (v : Fin n) (b : blocks.Index) :
    (ColorCut.cutSubset K blocks.cutTag v (some (some b))).length = (neighbors K v ∩ blocks.blocks b).card := by
  rw [← List.toFinset_card_of_nodup (ColorCut.cutSubset_nodup blocks.cutTag v (some (some b)))]
  congr 1
  ext x
  exact List.mem_toFinset.trans (blocks.cutSubset_block v x b)

theorem cutSubset_sparse_length (v : Fin n) :
    (ColorCut.cutSubset K blocks.cutTag v (some none)).length = (neighbors K v ∩ blocks.sparse).card := by
  rw [← List.toFinset_card_of_nodup (ColorCut.cutSubset_nodup blocks.cutTag v (some none))]
  congr 1
  ext x
  exact List.mem_toFinset.trans (blocks.cutSubset_sparse v x)

end Cut
end
end WeakTotalColoring.DenseAssignments.DenseDecomposition
