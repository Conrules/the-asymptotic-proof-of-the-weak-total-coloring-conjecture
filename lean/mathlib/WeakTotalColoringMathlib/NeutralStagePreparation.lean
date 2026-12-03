import WeakTotalColoringMathlib.DenseStageCoverage
import WeakTotalColoringMathlib.NeutralMissingCounts

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection GraphFinsets Rainbow ComplementMatching
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : Graph V} {old : EdgeColoring G C}
variable (earlier : Selection old) (T rows fixed : Finset V) (colors : Finset C)
variable (balance : colors.card = rows.card)

local notation "stage" => stageBlockData earlier T rows fixed colors balance

/-- The wide support estimate yields a bound on missing positions
relative to the current row count. The already removed rows cancel
from the absolute degree estimate. -/
theorem stageColumn_loss_of_wide (c : (stage).Column) {wideLoss headLoss missingLoss priorLoss : Nat}
    (rowsInside : rows ⊆ T)
    (earlyInside : ∀ y ∈ T, earlier.colors.color y ≠ some c.val)
    (wide : T.card ≤ (columnRows old T T c.val).card+wideLoss)
    (heads : (T \ (stage).heads).card ≤ headLoss)
    (missing : (T.filter (fun x => old.IsMissing x c.val)).card ≤ missingLoss)
    (exterior : (∑ y ∈ G.vertices.toFinset.filter (fun y => y ∉ T ∧ earlier.colors.color y = some c.val),
        (neighbors G y ∩ T).card) ≤ priorLoss) :
    ((stage).rows.filter (fun x => ¬ (stage).supported old x c)).card ≤
      wideLoss+headLoss+missingLoss+priorLoss := by
  have support := stageColumn_degree_loss earlier T rows fixed colors balance c earlyInside
  have rowPart := Finset.card_sdiff_add_card_eq_card rowsInside
  have absent := (stage).matrix_column_loss old c
  rw [(stage).shape_rows] at absent
  change (Matrix.columnDegree (stage).shape ((stage).matrix old) c) +
    ((stage).rows.filter (fun x => ¬ (stage).supported old x c)).card = rows.card at absent
  omega

variable {D : Nat} (oldD : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

omit [DecidableEq C] in
/-- On regular graphs, the missing positions of a column have exactly
the old missing-color multiplicity tested by the coloring stage. -/
theorem column_missing_count_eq (c : Fin (D+1)) :
    (T.filter (fun x => oldD.IsMissing x c)).card =
      CoordinateKempeMixing.missingCount oldD regular (fun x => decide (x ∈ T)) c := by
  rw [missingCount_eq_card_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  exact ⟨fun h => (oldD.eq_missingColor_of_isMissing regular h).symm,
    fun h => h ▸ oldD.missingColor_isMissing regular x⟩

end
end WeakTotalColoring.DenseAssignments
