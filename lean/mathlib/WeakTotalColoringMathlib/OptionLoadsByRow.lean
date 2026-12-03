import WeakTotalColoringMathlib.SparseTrimmedLists
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}

/-- Fixed-weight contribution from a single row. -/
def rowQuotaLoad (row : List (Fin q × Fin n)) (quota : ℕ) (accept : Fin q × Fin n → Prop) : ℚ :=
  ∑ i : Fin row.length, if accept (row.get i) then 1/(quota : ℚ) else 0

variable (A : OptionTable old) (quota : Fin n → ℕ)

theorem quotaHeadLoad_eq_sum_rows (head : Fin n) :
    A.quotaHeadLoad quota head =
      ∑ x ∈ neighbors G head, rowQuotaLoad (A.row x) (quota x) (fun p => p.2 = head) := by
  unfold quotaHeadLoad headOptions
  rw [Finset.sum_filter,← Finset.univ_sigma_univ,Finset.sum_sigma]
  trans (∑ x, rowQuotaLoad (A.row x) (quota x) (fun p => p.2 = head))
  · unfold rowQuotaLoad
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    have eq : (A.head ⟨x,i⟩ = head) = (((A.row x).get i).2 = head) := rfl
    by_cases pass : ((A.row x).get i).2 = head
    · exact (if_pos (eq.symm ▸ pass)).trans (if_pos pass).symm
    · exact (if_neg (fun h => pass (eq ▸ h))).trans (if_neg pass).symm
  apply Eq.symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ outside
  unfold rowQuotaLoad
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro h
  have edge : G.Adj x head := h ▸ (A.headCell ⟨x,i⟩).1
  exact outside ((mem_neighbors G head x).mpr (G.adj_symm edge))

theorem quotaConflictLoad_eq_sum_rows (J : Graph (Fin n)) (root : Fin n) (color : Fin q) :
    A.quotaConflictLoad quota J root color =
      ∑ x ∈ neighbors J root, rowQuotaLoad (A.row x) (quota x) (fun p => p.1 = color) := by
  unfold quotaConflictLoad colorNeighbors
  rw [Finset.sum_filter,← Finset.univ_sigma_univ,Finset.sum_sigma]
  trans (∑ x, rowQuotaLoad (A.row x) (quota x) (fun p => J.Adj root x ∧ p.1 = color))
  · unfold rowQuotaLoad
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    have eq : (J.Adj root (A.source ⟨x,i⟩) ∧ A.color ⟨x,i⟩ = color) =
        (J.Adj root x ∧ ((A.row x).get i).1 = color) := rfl
    by_cases pass : J.Adj root x ∧ ((A.row x).get i).1 = color
    · exact (if_pos (eq.symm ▸ pass)).trans (if_pos pass).symm
    · exact (if_neg (fun h => pass (eq ▸ h))).trans (if_neg pass).symm
  have base : (∑ x ∈ neighbors J root, rowQuotaLoad (A.row x) (quota x) (fun p => J.Adj root x ∧ p.1 = color)) =
      ∑ x, rowQuotaLoad (A.row x) (quota x) (fun p => J.Adj root x ∧ p.1 = color) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ outside
    have no : ¬ J.Adj root x := fun adj => outside ((mem_neighbors J root x).mpr adj)
    simp [rowQuotaLoad,no]
  rw [← base]
  apply Finset.sum_congr rfl
  intro x hx
  have adj := (mem_neighbors J root x).mp hx
  simp [rowQuotaLoad,adj]

end
end WeakTotalColoring.OptionTable
