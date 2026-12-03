import WeakTotalColoringMathlib.NeutralExterior

namespace WeakTotalColoring.NeutralSelection

open GraphFinsets CoordinateKempeMixing PointChoices
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} [DecidableEq V] {G : Graph V} {D : Nat}
variable (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

theorem missingCount_eq_card_filter (S : Finset V) (color : Fin (D+1)) :
    missingCount old regular (fun x => decide (x ∈ S)) color =
      (S.filter (fun x => old.missingColor regular x = color)).card := by
  unfold missingCount
  rw [← List.toFinset_card_of_nodup (G.vertices_nodup.filter _), List.toFinset_filter]
  congr 1
  ext x
  simp [List.mem_toFinset, G.mem_vertices]

theorem missingCount_neighbors_eq_card_filter (x : V) (color : Fin (D+1)) :
    missingCount old regular (G.adj x) color =
      ((neighbors G x).filter (fun y => old.missingColor regular y = color)).card := by
  have tested : G.adj x = fun y => decide (y ∈ neighbors G x) := by
    funext y
    apply Bool.eq_iff_iff.mpr
    exact (mem_neighbors G x y).symm.trans decide_eq_true_iff.symm
  rw [tested, missingCount_eq_card_filter]

variable {C : Type v} {e : EdgeColoring G C}

theorem priorExteriorMissingScore_merge (missing : V → C) {first next : Selection e}
    (ok : first.Compatibility next) (T : Finset V) :
    priorExteriorMissingScore missing (first.merge next ok) T =
      priorExteriorMissingScore missing first T + priorExteriorMissingScore missing next T := by
  unfold priorExteriorMissingScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases outside : x ∉ T
  · simp only [if_pos outside]
    change ((first.colors.color x).or (next.colors.color x)).elim _ _ = _
    cases p : first.colors.color x with
    | none => simp only [Option.none_or, Option.elim_none, zero_add]
    | some c =>
      have noNext : next.colors.color x = none := by
        cases q : next.colors.color x with
        | none => rfl
        | some d => exact False.elim (ok.disjoint ⟨c,p⟩ ⟨d,q⟩)
      simp only [noNext, Option.some_or, Option.elim_some, Option.elim_none, add_zero]
  · simp only [if_neg outside, Nat.zero_add]

end
end WeakTotalColoring.NeutralSelection
