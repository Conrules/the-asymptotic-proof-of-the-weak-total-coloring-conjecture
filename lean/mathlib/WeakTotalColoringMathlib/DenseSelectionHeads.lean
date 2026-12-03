import WeakTotalColoringMathlib.DenseUnitSelection

namespace WeakTotalColoring.DenseAssignments

open PointChoices
open scoped Classical
noncomputable section

universe u v
variable {V : Type u} {C : Type v} {G : Graph V} [DecidableEq V]
variable (old : EdgeColoring G C) (sources : Finset V) (color : C)
variable (independent : ∀ x ∈ sources, ∀ y ∈ sources, ¬G.Adj x y)

def hasHeads : Prop := ∀ x ∈ sources, ∃ z, old.HeadCell x color z

private def chosenHead (present : hasHeads old sources color) (x : V) : V :=
  if h : x ∈ sources then (present x h).choose else x

private theorem chosenHead_cell (present : hasHeads old sources color) (x : V) (member : x ∈ sources) :
    old.HeadCell x color (chosenHead old sources color present x) := by
  rw [chosenHead,dif_pos member]
  exact (present x member).choose_spec

private theorem chosenHead_inj (present : hasHeads old sources color) :
    Set.InjOn (chosenHead old sources color present) (sources:Set V) := by
  intro x hx y hy eq
  exact old.headCell_unique_row (chosenHead_cell old sources color present x hx)
    (eq.symm ▸ chosenHead_cell old sources color present y hy)

/-- Build the selection carried by a unit and its old color. The
admissibility proofs supply a head for every source of a chosen unit. -/
def withOldHeads : Selection old :=
  if present : hasHeads old sources color then
    atColor old sources color (chosenHead old sources color present) independent
      (chosenHead_cell old sources color present) (chosenHead_inj old sources color present)
  else Selection.empty old

theorem withOldHeads_color (present : hasHeads old sources color) (x : V) (c : C) :
    (withOldHeads old sources color independent).colors.color x = some c ↔
      x ∈ sources ∧ color=c := by
  unfold withOldHeads
  rw [dif_pos present, atColor_present]

theorem withOldHeads_arc (present : hasHeads old sources color) (x z : V) :
    (withOldHeads old sources color independent).HasArc x z ↔ x ∈ sources ∧ old.HeadCell x color z := by
  unfold withOldHeads
  rw [dif_pos present, atColor_hasArc]
  constructor
  · rintro ⟨member,eq⟩
    exact ⟨member,eq ▸ chosenHead_cell old sources color present x member⟩
  · rintro ⟨member,cell⟩
    exact ⟨member,old.headCell_unique_head (chosenHead_cell old sources color present x member) cell⟩

omit [DecidableEq V] in
theorem singleton_independent (x : V) : ∀ a ∈ ({x} : Finset V), ∀ b ∈ ({x} : Finset V), ¬G.Adj a b := by
  intro a ha b hb
  obtain rfl := Finset.mem_singleton.mp ha
  obtain rfl := Finset.mem_singleton.mp hb
  exact fun h => G.adj_ne h rfl

end
end WeakTotalColoring.DenseAssignments
