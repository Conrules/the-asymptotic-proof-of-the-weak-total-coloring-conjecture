import WeakTotalColoring.PointChoices
import WeakTotalColoringMathlib.GraphFinsets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring
namespace NarrowCells

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}

abbrev Cell (V : Type u) (C : Type v) := V × C

variable (old : EdgeColoring G C)

def head (cell : Cell V C) : Option V :=
  if h : ∃ y, old.HeadCell cell.1 cell.2 y then some (Classical.choose h) else none

@[simp] theorem head_eq_some (cell : Cell V C) (y : V) :
    head old cell = some y ↔ old.HeadCell cell.1 cell.2 y := by
  unfold head
  split
  · rename_i existsHead
    constructor
    · intro eq
      exact Option.some.inj eq ▸ Classical.choose_spec existsHead
    · intro hc
      exact congrArg some (old.headCell_unique_head (Classical.choose_spec existsHead) hc)
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · intro h
      exact (absent ⟨y,h⟩).elim

theorem head_eq_none_iff (cell : Cell V C) :
    head old cell = none ↔ old.IsMissing cell.1 cell.2 := by
  constructor
  · intro h y adj color
    have yes := (head_eq_some old cell y).mpr ⟨adj,color⟩
    rw [h] at yes
    contradiction
  · intro no
    cases he : head old cell with
    | none => rfl
    | some y =>
      obtain ⟨ha,hc⟩ := (head_eq_some old cell y).mp he
      exact (no y ha hc).elim

variable [DecidableEq V]

def endpoints (cell : Cell V C) : Finset V :=
  insert cell.1 ((head old cell).toList.toFinset)

@[simp] theorem row_mem_endpoints (cell : Cell V C) : cell.1 ∈ endpoints old cell := by
  simp [endpoints]

theorem mem_endpoints (cell : Cell V C) (x : V) :
    x ∈ endpoints old cell ↔ x = cell.1 ∨ head old cell = some x := by
  cases h : head old cell <;> simp [endpoints,h,eq_comm]

theorem endpoints_card_le_two (cell : Cell V C) : (endpoints old cell).card ≤ 2 := by
  cases h : head old cell with
  | none => simp [endpoints,h]
  | some y =>
    have hCard := Finset.card_insert_le cell.1 ({y} : Finset V)
    simpa [endpoints,h] using hCard

def Compatible (cell other : Cell V C) : Prop :=
  cell.2 ≠ other.2 ∧ Disjoint (endpoints old cell) (endpoints old other)

theorem compatible_symm {cell other : Cell V C} (h : Compatible old cell other) :
    Compatible old other cell := ⟨Ne.symm h.1,h.2.symm⟩

/-- The acceptable row sets and narrow columns have already been chosen
from the complement matching of each block. -/
structure Layout (B : Type w) (V : Type u) (C : Type v) where
  block : B → Finset V
  goodRows : B → Finset V
  narrowColors : B → Finset C
  omissionCount : B → ℕ
  rows_in_block : ∀ b, goodRows b ⊆ block b
  blocks_disjoint : ∀ ⦃b d⦄, b ≠ d → Disjoint (block b) (block d)

namespace Layout

variable (L : Layout B V C)

def need (b : B) : ℕ := (L.narrowColors b).card - L.omissionCount b

abbrev Slot := Σ b : B, Fin (L.need b)

def raw (b : B) : Finset (Cell V C) :=
  (L.goodRows b ×ˢ L.narrowColors b).filter (fun a => ∀ y, head old a = some y → y ∈ L.block b)

theorem mem_raw (b : B) (cell : Cell V C) :
    cell ∈ L.raw old b ↔ cell.1 ∈ L.goodRows b ∧ cell.2 ∈ L.narrowColors b ∧
      ∀ y, head old cell = some y → y ∈ L.block b := by
  simp only [raw,Finset.mem_filter,Finset.mem_product,and_assoc]

theorem endpoints_subset_block {b : B} {cell : Cell V C} (listed : cell ∈ L.raw old b) :
    endpoints old cell ⊆ L.block b := by
  intro x hx
  obtain ⟨hRow,_,hHead⟩ := (L.mem_raw old b cell).mp listed
  rcases (mem_endpoints old cell x).mp hx with row | h
  · exact row.symm ▸ L.rows_in_block b hRow
  · exact hHead x h

def eligible (early : Selection old) (b : B) : Finset (Cell V C) :=
  (L.raw old b).filter (fun cell =>
    (∀ x, G.Adj x cell.1 → early.colors.color x ≠ some cell.2) ∧
    (∀ x y, head old cell = some y → early.head x ≠ some y))

theorem mem_eligible (early : Selection old) (b : B) (cell : Cell V C) :
    cell ∈ L.eligible old early b ↔ cell ∈ L.raw old b ∧
      (∀ x, G.Adj x cell.1 → early.colors.color x ≠ some cell.2) ∧
      (∀ x y, head old cell = some y → early.head x ≠ some y) := by
  rw [eligible,Finset.mem_filter]

theorem eligible_endpoints {early : Selection old} {b : B} {cell : Cell V C}
    (listed : cell ∈ L.eligible old early b) : endpoints old cell ⊆ L.block b :=
  L.endpoints_subset_block old ((L.mem_eligible old early b cell).mp listed).1

end Layout
end
end NarrowCells
end WeakTotalColoring
