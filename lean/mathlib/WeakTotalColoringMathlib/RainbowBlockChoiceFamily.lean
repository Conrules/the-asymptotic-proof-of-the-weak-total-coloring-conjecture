import WeakTotalColoringMathlib.RainbowAssignmentSelection
import WeakTotalColoringMathlib.RainbowBlockReplay

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection
open scoped Classical
noncomputable section

universe u v
variable {V : Type u} {C : Type v} {data : BlockData V C}
variable {present : data.Row → data.Column → V → Prop} {bit : V → Bool} {Q : Nat}
variable (choice : Fin Q → Assignment present (fun r => bit r.val) bit)
variable (separate : ∀ i j, i ≠ j → ∀ r, (choice i).color r ≠ (choice j).color r)

/-- An actual rainbow assignment can be stored by its vertex colors:
the old edge coloring determines the head of every selected cell. -/
def familyOfAssignments (nonempty : data.rows.Nonempty) : Family V C Q where
  choice := {
    toFun := fun i => data.assignmentColor (choice i)
    inj' := by
      intro i j eq
      by_contra distinct
      obtain ⟨x,xRow⟩ := nonempty
      let r : data.Row := ⟨x,xRow⟩
      apply separate i j distinct r
      apply Subtype.ext
      have colored := congrFun eq x
      simpa [BlockData.assignmentColor,xRow,r] using colored }
  cellDisjoint := by
    intro i j different x c first other
    obtain ⟨xRow, left⟩ := (data.assignmentColor_iff (choice i) x c).mp first
    obtain ⟨_,right⟩ := (data.assignmentColor_iff (choice j) x c).mp other
    exact separate i j different ⟨x,xRow⟩ (Subtype.ext (left.trans right.symm))

theorem familyOfAssignments_choice (nonempty : data.rows.Nonempty) (i : Fin Q) :
    (familyOfAssignments choice separate nonempty).choice i = data.assignmentColor (choice i) :=
  rfl

variable {full : data.Row → data.Column → V → Prop}

/-- Restoring deleted positions leaves the chosen cells and all of their
head and cut constraints unchanged. -/
def liftAssignment (a : Assignment present (fun r => bit r.val) bit)
    (sub : ∀ r c z, present r c z → full r c z) : Assignment full (fun r => bit r.val) bit where
  color := a.color
  head := a.head
  selected r := sub _ _ _ (a.selected r)
  crosses := a.crosses
  covers_colors := a.covers_colors
  color_unique := a.color_unique
  head_unique := a.head_unique

theorem liftAssignment_colors (a : Assignment present (fun r => bit r.val) bit)
    (sub : ∀ r c z, present r c z → full r c z) :
    data.assignmentColor (liftAssignment a sub) = data.assignmentColor a := rfl

end
end WeakTotalColoring.Rainbow.BlockReplay
