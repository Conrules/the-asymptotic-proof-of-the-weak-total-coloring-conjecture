import WeakTotalColoringMathlib.NarrowResult

namespace WeakTotalColoring.NarrowCells.Layout.Result

open PointChoices
open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
variable [DecidableEq V] [DecidableEq C] [Fintype B]
variable {old : EdgeColoring G C} {L : Layout B V C} {early : Selection old}
variable (result : L.Result old early) (sparse : Selection old)
variable (together : sparse.Compatibility result.selection)
variable (outside : ∀ x, sparse.Domain x → ∀ b, x ∉ L.block b)

/-- Reuse exactly the selected narrow cells after the sparse lists have
been completed. -/
def withCompletedSparse : L.Result old sparse where
  choice := result.choice
  local_valid := by
    constructor
    · intro j _
      obtain ⟨raw,_,_⟩ := (L.mem_eligible old early j.1 _).mp (result.eligible j)
      refine (L.mem_eligible old sparse j.1 _).mpr ⟨raw,?_,?_⟩
      · intro x edge oldColor
        have narrow := (result.selection_color (result.choice j).1 (result.choice j).2).mpr ⟨j,rfl,rfl⟩
        exact together.adjacent edge oldColor narrow
      · intro x z head oldArc
        have narrow := (result.selection_head (result.choice j).1 z).mpr ⟨j,rfl,head⟩
        exact together.heads oldArc narrow
    · exact result.local_valid.2
  cross_proper := result.cross_proper
  early_outside := outside

theorem withCompletedSparse_selection :
    (result.withCompletedSparse sparse together outside).selection = result.selection := rfl

end
end WeakTotalColoring.NarrowCells.Layout.Result
