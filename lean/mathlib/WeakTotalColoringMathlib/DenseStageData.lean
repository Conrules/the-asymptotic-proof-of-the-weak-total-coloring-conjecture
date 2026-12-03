import WeakTotalColoringMathlib.DenseBlockMatrix
import WeakTotalColoringMathlib.DenseModerationRules

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection GraphFinsets Rainbow
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : Graph V} {old : EdgeColoring G C}

/-- Counting after the pair stage uses two rows and one color per
pair. The narrow and moderate choices then delete equal counts. -/
theorem residual_rows_colors_card (rows removedRows : Finset V) (colors removedColors : Finset C)
    (pairs omissions : Nat) (rowsInside : removedRows ⊆ rows) (colorsInside : removedColors ⊆ colors)
    (omissionCount : colors.card+pairs = rows.card+omissions)
    (removedCount : removedColors.card+pairs = removedRows.card+omissions) :
    (colors \ removedColors).card = (rows \ removedRows).card := by
  have rowPart := Finset.card_sdiff_add_card_eq_card rowsInside
  have colPart := Finset.card_sdiff_add_card_eq_card colorsInside
  omega

def remainingHeads (earlier : Selection old) (T fixed : Finset V) : Finset V :=
  T.filter fun z => z ∉ fixed ∧ ∀ x, ¬earlier.HasArc x z

theorem remainingHeads_subset (earlier : Selection old) (T fixed : Finset V) :
    remainingHeads earlier T fixed ⊆ T := Finset.filter_subset _ _

theorem remainingHeads_clear (earlier : Selection old) (T fixed : Finset V) {z : V}
    (head : z ∈ remainingHeads earlier T fixed) (x : V) :
    ¬earlier.HasArc x z := (Finset.mem_filter.mp head).2.2 x

def allowedBy (earlier : Selection old) (x : V) (c : C) : Prop :=
  ∀ y, G.Adj y x → earlier.colors.color y ≠ some c

/-- The matrix is formed from the current rows, remaining colors,
unoccupied heads, and actual earlier colors on neighboring vertices. -/
def stageBlockData (earlier : Selection old) (T rows fixed : Finset V) (colors : Finset C)
    (balance : colors.card = rows.card) : BlockData V C where
  rows := rows
  colors := colors
  heads := remainingHeads earlier T fixed
  allowed := allowedBy earlier
  balanced := balance

theorem stageBlockData_cell_clear (earlier : Selection old) (T rows fixed : Finset V) (colors : Finset C)
    (balance : colors.card = rows.card) :
    let data := stageBlockData earlier T rows fixed colors balance
    ∀ r c z, (data.matrix old).Cell r c z → ∀ y, G.Adj y r.val → earlier.colors.color y ≠ some c.val := by
  intro data r c z cell
  exact (data.matrix_cell_iff old r c z).mp cell |>.1

theorem remainingHeads_loss_le (earlier : Selection old) (T fixed : Finset V)
    (heads : Finset V) (covered : ∀ x z, earlier.HasArc x z → z ∈ T → z ∈ heads) :
    (T \ remainingHeads earlier T fixed).card ≤ fixed.card+heads.card := by
  have incl : T \ remainingHeads earlier T fixed ⊆ fixed ∪ heads := by
    intro z hz
    obtain ⟨inside,gone⟩ := Finset.mem_sdiff.mp hz
    by_cases pinned : z ∈ fixed
    · exact Finset.mem_union_left _ pinned
    · have occupied : ∃ x, earlier.HasArc x z := by
        by_contra no
        exact gone (Finset.mem_filter.mpr ⟨inside,pinned,fun x h => no ⟨x,h⟩⟩)
      obtain ⟨x,h⟩ := occupied
      exact Finset.mem_union_right _ (covered x z h inside)
  exact (Finset.card_le_card incl).trans (Finset.card_union_le _ _)

end
end WeakTotalColoring.DenseAssignments
