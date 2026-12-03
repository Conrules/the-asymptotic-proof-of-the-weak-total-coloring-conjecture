import WeakTotalColoringMathlib.NeutralMissingCounts
import WeakTotalColoringMathlib.NeutralLightScores
import WeakTotalColoringMathlib.NarrowFootprintProjection
import WeakTotalColoringMathlib.SparseScoreTotals

open scoped Classical BigOperators
noncomputable section

private theorem same_filter_card {X : Type*} {s : Finset X} {p : X → Prop}
    {dec₁ dec₂ : DecidablePred p} :
    (@Finset.filter X p dec₁ s).card = (@Finset.filter X p dec₂ s).card :=
  congrArg Finset.card (@Finset.filter_congr_decidable X s p dec₁ dec₂)

namespace WeakTotalColoring.NarrowCells.Layout.Result

open NeutralSelection DenseAssignments PointChoices

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
variable [DecidableEq V] [DecidableEq C] [Fintype B]
variable {old : EdgeColoring G C} {L : Layout B V C} {early : Selection old}

theorem priorMissingScore_eq (result : L.Result old early) (missing : V → C) (b : B) :
    priorExteriorMissingScore missing result.selection (L.block b) = result.missingFootprint missing b := by
  unfold priorExteriorMissingScore missingFootprint
  apply Finset.sum_congr rfl
  intro x _
  by_cases outside : x ∉ L.block b <;> cases result.selection.colors.color x <;>
    simp [outside, insideMissingRow]
  exact same_filter_card

end WeakTotalColoring.NarrowCells.Layout.Result

namespace WeakTotalColoring.OptionTable

open NeutralSelection DenseAssignments PointChoices

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}

/-- In a block, the score counts exactly the sparse missing-color
incidences if the vertex choices are all exterior to that block. -/
theorem sparseSelectionScore_missing_eq (selection : Selection old) (block : Finset (Fin n))
    (light : Fin n → Prop) (missing : Fin n → Fin q)
    (outside : ∀ x, selection.Domain x → x ∉ block) :
    priorExteriorMissingScore missing selection block =
      sparseSelectionScore selection block light missing .missingColor := by
  have full : G.vertices.toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun x => List.mem_toFinset.mpr (G.mem_vertices x))
  unfold priorExteriorMissingScore sparseSelectionScore
  rw [full]
  apply Finset.sum_congr rfl
  intro x _
  cases label : selection.colors.color x with
  | none => split <;> simp
  | some c =>
    have exterior := outside x ⟨c,label⟩
    simp [exterior, sparseCellIncidences, insideMissingRow]
    exact same_filter_card

theorem sparseSelectionScore_light_eq (selection : Selection old) (block : Finset (Fin n))
    (light : Fin n → Prop) (missing : Fin n → Fin q) (c : Fin q)
    (outside : ∀ x, selection.Domain x → x ∉ block) :
    selectionLightScore selection block light c =
      sparseSelectionScore selection block light missing (.lightColor c) := by
  have full : G.vertices.toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun x => List.mem_toFinset.mpr (G.mem_vertices x))
  unfold selectionLightScore sparseSelectionScore
  rw [full]
  apply Finset.sum_congr rfl
  intro x _
  cases label : selection.colors.color x with
  | none => rfl
  | some d =>
    have exterior := outside x ⟨d,label⟩
    by_cases hit : d = c ∧ light x <;> simp [hit, exterior, sparseCellIncidences, exteriorWeight]

end WeakTotalColoring.OptionTable
