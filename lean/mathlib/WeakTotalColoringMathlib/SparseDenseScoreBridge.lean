import WeakTotalColoringMathlib.NarrowPairSetup
import WeakTotalColoringMathlib.NeutralStartupScores

namespace WeakTotalColoring.DenseAssignments

open PointChoices OptionTable
open scoped Classical BigOperators
noncomputable section

variable {n D : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin (D+1))}

theorem sparseHeads_card_le_score (sparse : Selection old) (block : Finset (Fin n))
    (light : Fin n → Prop) (missing : Fin n → Fin (D+1)) :
    (block.filter (fun z => ∃ x, sparse.HasArc x z)).card ≤
      sparseSelectionScore sparse block light missing .incomingHead := by
  let bucket (x : Fin n) := (sparse.colors.color x).elim ∅
    (fun c => sparseCellIncidences block light missing G .incomingHead x c (sparse.head x))
  have covered : block.filter (fun z => ∃ x, sparse.HasArc x z) ⊆ Finset.univ.biUnion bucket := by
    intro z atHead
    obtain ⟨inside,x,arc⟩ := Finset.mem_filter.mp atHead
    obtain ⟨c,color⟩ := sparse.head_colored arc
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,by
      simp [bucket,color,sparseCellIncidences,show sparse.head x=some z from arc,inside]⟩
  refine (Finset.card_le_card covered).trans (Finset.card_biUnion_le.trans_eq ?_)
  unfold sparseSelectionScore
  apply Finset.sum_congr rfl
  intro x _
  cases e : sparse.colors.color x <;> simp [bucket,e]

end
end WeakTotalColoring.DenseAssignments
