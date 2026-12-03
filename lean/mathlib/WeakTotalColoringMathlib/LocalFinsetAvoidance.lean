import WeakTotalColoring.FiniteTrials
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Basic

namespace WeakTotalColoring.FiniteProbability

open scoped Classical BigOperators
noncomputable section

universe u v

/-- Local avoidance on an arbitrary finite family of read sets, from
the maximum number of inputs per test and tests per input. -/
theorem exists_avoiding_finset_scopes {n : Nat} {A : Fin n → Type u} {T : Type v} [DecidableEq T]
    (trials : ∀ i, FiniteProbability (A i)) (tests : Finset T) (scopes : T → Finset (Fin n))
    (rows : Nat) (columns : Nat)
    (readBound : ∀ t ∈ tests, (scopes t).card ≤ rows)
    (columnBound : ∀ i, (tests.filter (fun t => i ∈ scopes t)).card ≤ columns)
    (bad : T → ((i : Fin n) → A i) → Bool) (mass : Rat)
    (read : ∀ t ∈ tests, DependsOn (bad t) (fun i => i ∈ scopes t))
    (failure : ∀ t ∈ tests, (independentTrials trials).mass (bad t) ≤ mass)
    (small : 4*mass*(((rows*columns : Nat):Rat)+1) ≤ 1) :
    ∃ bits, ∀ t ∈ tests, bad t bits = false := by
  let possible (t : T) := (scopes t).biUnion (fun i => tests.filter (fun s => i ∈ scopes s))
  let adjacent (t s : T) := decide (s ∈ possible t)
  have degree (t : T) (ht : t ∈ tests) : (tests.toList.filter (adjacent t)).length ≤ rows*columns := by
    have included : tests.toList.filter (adjacent t) ⊆ (possible t).toList := by
      intro s h
      exact Finset.mem_toList.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
    calc
      _ ≤ (possible t).toList.length := List.Nodup.length_le_of_subset
        ((Finset.nodup_toList _).filter _) included
      _ = (possible t).card := Finset.length_toList _
      _ ≤ ∑ i ∈ scopes t, (tests.filter (fun s => i ∈ scopes s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ scopes t, columns := Finset.sum_le_sum (fun i _ => columnBound i)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right columns (readBound t ht)
  have independent : ∀ t ∈ tests.toList, ∀ s ∈ tests.toList, s ≠ t → adjacent t s = false →
      ∀ i, i ∈ scopes t → i ∉ scopes s := by
    intro t _ s hs _ nonadj i hi hsRead
    have overlap : s ∈ possible t := Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hs,hsRead⟩⟩
    have yes : adjacent t s = true := decide_eq_true overlap
    exact Bool.false_ne_true (nonadj.symm.trans yes)
  obtain ⟨bits, ok⟩ := exists_avoiding_of_bounded_local_dependencies trials bad tests.toList adjacent
    (fun t i => i ∈ scopes t) mass (rows*columns) (Finset.nodup_toList _) small
    (fun t ht => degree t (Finset.mem_toList.mp ht))
    (fun t ht => read t (Finset.mem_toList.mp ht)) independent
    (fun t ht => failure t (Finset.mem_toList.mp ht))
  exact ⟨bits, fun t ht => ok t (Finset.mem_toList.mpr ht)⟩

end
end WeakTotalColoring.FiniteProbability
