import WeakTotalColoringMathlib.SparseTrimmedLists
import WeakTotalColoringMathlib.SparseOptionScores
import WeakTotalColoringMathlib.OptionScoreThresholds
import Mathlib.Data.Fintype.BigOperators

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical BigOperators
open PointChoices

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}

def sparseSelectionScore (selection : Selection old) (block : Finset (Fin n))
    (light : Fin n → Prop) (missing : Fin n → Fin q) (score : SparseScore q) : ℕ :=
  ∑ x : Fin n, match selection.colors.color x with
    | none => 0
    | some c => (sparseCellIncidences block light missing G score x c (selection.head x)).card

private theorem head_none_of_color_none (selection : Selection old) (x : Fin n)
    (empty : selection.colors.color x = none) : selection.head x = none := by
  cases h : selection.head x with
  | none => rfl
  | some y =>
    obtain ⟨c,hc⟩ := selection.head_colored h
    rw [empty] at hc
    contradiction

private theorem sparseSelectionScore_union (combined early late : Selection old)
    (disjoint : ∀ x, early.Domain x → late.Domain x → False)
    (colors : ∀ x, combined.colors.color x = (early.colors.color x).or (late.colors.color x))
    (heads : ∀ x, combined.head x = (early.head x).or (late.head x))
    (block : Finset (Fin n)) (light : Fin n → Prop) (missing : Fin n → Fin q) (score : SparseScore q) :
    sparseSelectionScore combined block light missing score =
      sparseSelectionScore early block light missing score + sparseSelectionScore late block light missing score := by
  unfold sparseSelectionScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : early.Domain x
  · obtain ⟨c,hc⟩ := h
    have lateNone : late.colors.color x = none := by
      cases hl : late.colors.color x with
      | none => rfl
      | some d => exact (disjoint x ⟨c,hc⟩ ⟨d,hl⟩).elim
    rw [colors,heads,hc,lateNone,head_none_of_color_none late x lateNone]
    simp
  · have earlyNone : early.colors.color x = none := by
      cases he : early.colors.color x with
      | none => rfl
      | some c => exact (h ⟨c,he⟩).elim
    rw [colors,heads,earlyNone,head_none_of_color_none early x earlyNone]
    simp

variable (A : OptionTable old) {J : Graph (Fin n)} {choice : A.Outcome}

theorem sparseSelectionScore_toPointChoices (valid : A.CompatibleSelection J choice)
    (containsAdjacency : ∀ e f : A.Id, G.Adj (A.source e) (A.source f) →
      J.Adj (A.source e) (A.source f))
    (block : Finset (Fin n)) (light : Fin n → Prop) (missing : Fin n → Fin q) (score : SparseScore q) :
    sparseSelectionScore (A.toPointChoices valid containsAdjacency) block light missing score =
      A.selectedScore choice (A.sparseScore block light missing score) := by
  unfold sparseSelectionScore selectedScore selectedFrom
  rw [Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  change (match (choice x).map (fun i => A.color ⟨x,i⟩) with
      | none => 0
      | some c => (sparseCellIncidences block light missing G score x c
        ((choice x).map (fun i => A.head ⟨x,i⟩))).card) =
    ∑ i : Fin (A.row x).length, if A.Selects choice ⟨x,i⟩ then A.sparseScore block light missing score ⟨x,i⟩ else 0
  cases h : choice x with
  | none => simp [Selects,h]
  | some j =>
    simp only [Option.map_some]
    rw [Finset.sum_eq_single j]
    · simp [sparseScore,scoreIncidences,Selects,h]
    · intro i _ different
      simp [Selects,h,Ne.symm different]
    · intro impossible
      exact (impossible (Finset.mem_univ _)).elim

namespace SparseLists

variable {A} {sparse : Finset (Fin n)} {early narrow : Selection old} {bit : Fin n → Bool}
    (data : A.SparseLists J sparse early narrow bit)

/-- The sparse score after completing the lists is the old score plus
the score of the additional options. This includes neutral initial
assignments in the light and missing-color totals. -/
theorem finish_score_eq {choice : data.prepared.Outcome} (valid : data.prepared.CompatibleSelection J choice)
    (block : Finset (Fin n)) (light : Fin n → Prop) (missing : Fin n → Fin q) (score : SparseScore q) :
    sparseSelectionScore (data.finish valid).selection block light missing score =
      sparseSelectionScore early block light missing score +
      data.prepared.selectedScore choice (data.prepared.sparseScore block light missing score) := by
  let originalAdj (e f : data.prepared.Id)
      (adj : G.Adj (data.prepared.source e) (data.prepared.source f)) :=
    data.contains _ _ adj (data.prepared_source e) (data.prepared_source f)
  let added := data.prepared.toPointChoices valid originalAdj
  have hDisjoint (x : Fin n) (he : early.Domain x) (ha : added.Domain x) : False := by
    have h := (data.prepared.toPointChoices_domain valid originalAdj x).mp ha
    rw [data.prepared_length] at h
    exact ((data.quota_pos x).mp h).2 he
  have hUnion := sparseSelectionScore_union (data.finish valid).selection early added hDisjoint
    (fun _ => rfl) (fun _ => rfl) block light missing score
  rw [hUnion]
  exact congrArg (sparseSelectionScore early block light missing score + ·)
    (data.prepared.sparseSelectionScore_toPointChoices valid originalAdj block light missing score)

end SparseLists
end
end WeakTotalColoring.OptionTable
