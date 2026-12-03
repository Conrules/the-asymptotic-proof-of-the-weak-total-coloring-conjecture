import WeakTotalColoringMathlib.DenseColumnFootprints
import WeakTotalColoringMathlib.DensePartialSelection
import WeakTotalColoringMathlib.DenseSelectionHeads
import WeakTotalColoringMathlib.NarrowCells

namespace WeakTotalColoring.DenseAssignments

open PointChoices
open scoped Classical BigOperators
noncomputable section

universe u v w a
variable {V : Type u} {C : Type v} {B : Type w} {U : Type a} [DecidableEq V]
variable {G : Graph V} {old : EdgeColoring G C}

/-- A moderate column has unused singleton rows and excludes the
endpoints already fixed during the narrow and pair stages. -/
structure ModerateLayout (U : Type a) (B : Type w) (V : Type u) (C : Type v) where
  columns : ColumnLayout U B C
  blocks : B → Finset V
  rows : B → Finset V
  fixed : B → Finset V
  occupied : B → Finset V
  rowsInside : ∀ b, rows b ⊆ blocks b
  apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)

namespace ModerateLayout

variable (m : ModerateLayout U B V C)

abbrev owner := m.columns.owner
abbrev color := m.columns.label

def permitted (old : EdgeColoring G C) (u : U) (x : V) : Prop :=
  x ∈ m.rows (m.owner u) ∧ x ∉ m.fixed (m.owner u) ∧
    ∃ z ∈ m.blocks (m.owner u), z ∉ m.fixed (m.owner u) ∧ z ∉ m.occupied (m.owner u) ∧
      old.HeadCell x (m.color u) z

def pickedCell (u : U) (x : V) : NarrowCells.Cell V C := (x, m.color u)

def part (old : EdgeColoring G C) (u : U) (x : V) : Selection old :=
  withOldHeads old {x} (m.color u) (singleton_independent (G := G) x)

def plan (old : EdgeColoring G C) : SelectionPlan old U V where
  part := m.part old
  admissible := m.permitted old
  separate u x v y := Disjoint (NarrowCells.endpoints old (m.pickedCell u x))
    (NarrowCells.endpoints old (m.pickedCell v y))
  separate_symm h := h.symm

omit [DecidableEq V] in
theorem permitted_heads {u : U} {x : V} (legal : m.permitted old u x) :
    hasHeads old {x} (m.color u) := by
  intro y member
  obtain rfl := Finset.mem_singleton.mp member
  obtain ⟨z,_,_,_,cell⟩ := legal.2.2
  exact ⟨z,cell⟩

theorem part_color {u : U} {x : V} (legal : m.permitted old u x) (y : V) (c : C) :
    (m.part old u x).colors.color y = some c ↔ y=x ∧ m.color u = c := by
  simpa only [part,Finset.mem_singleton] using withOldHeads_color old {x} (m.color u)
    (singleton_independent (G := G) x) (m.permitted_heads legal) y c

theorem part_arc {u : U} {x : V} (legal : m.permitted old u x) (y z : V) :
    (m.part old u x).HasArc y z ↔ y=x ∧ old.HeadCell y (m.color u) z := by
  simpa only [part,Finset.mem_singleton] using withOldHeads_arc old {x} (m.color u)
    (singleton_independent (G := G) x) (m.permitted_heads legal) y z

theorem endpoints_eq {u : U} {x z : V} (cell : old.HeadCell x (m.color u) z) :
    NarrowCells.endpoints old (m.pickedCell u x) = {x,z} := by
  have head := (NarrowCells.head_eq_some old (m.pickedCell u x) z).mpr cell
  ext y
  rw [NarrowCells.mem_endpoints,head]
  simp [pickedCell,eq_comm]

theorem endpoints_subset {u : U} {x : V} (legal : m.permitted old u x) :
    NarrowCells.endpoints old (m.pickedCell u x) ⊆ m.blocks (m.owner u) := by
  obtain ⟨row,_,z,atZ,_,_,cell⟩ := legal
  rw [m.endpoints_eq cell]
  intro y hy
  have pair : y=x ∨ y=z := by simpa using hy
  rcases pair with rfl | rfl
  · exact m.rowsInside _ row
  · exact atZ

variable [Fintype U]

def blockColumns (b : B) : Finset U := Finset.univ.filter (fun u => m.owner u=b)

def usedEndpoints (old : EdgeColoring G C) (s : U → Option V) (b : B) : Finset V :=
  (m.blockColumns b).biUnion (fun u =>
    (s u).elim ∅ (fun x => NarrowCells.endpoints old (m.pickedCell u x)))

theorem usedEndpoints_card (s : U → Option V) (b : B) :
    (m.usedEndpoints old s b).card ≤ 2*(m.blockColumns b).card := by
  unfold usedEndpoints
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro u _
  cases assign : s u with
  | none => simp
  | some x => exact NarrowCells.endpoints_card_le_two old (m.pickedCell u x)

theorem subset_usedEndpoints {s : U → Option V} {u : U} {x : V} (picked : s u=some x) :
    NarrowCells.endpoints old (m.pickedCell u x) ⊆ m.usedEndpoints old s (m.owner u) := by
  intro z hz
  exact Finset.mem_biUnion.mpr
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,by simpa [picked] using hz⟩

end ModerateLayout
end
end WeakTotalColoring.DenseAssignments
