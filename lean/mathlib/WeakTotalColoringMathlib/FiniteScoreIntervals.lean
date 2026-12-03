import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators

universe u v
variable {A : Type u} {B : Type v} [DecidableEq A]

/-- Bounds on the number of selected elements in finite score intervals
give a bound on the sum of the scores. -/
theorem sum_scores_le_interval_caps (selected : Finset A) (coefficient : A → ℕ)
    (bins : Finset B) (bucket : B → Finset A) (count cap : B → ℕ)
    (cover : ∀ e ∈ selected, 0 < coefficient e → ∃ b ∈ bins, e ∈ bucket b ∧ coefficient e ≤ cap b)
    (limits : ∀ b ∈ bins, (selected.filter (fun e => e ∈ bucket b)).card < count b) :
    (∑ e ∈ selected, coefficient e) ≤ ∑ b ∈ bins, (count b-1)*cap b := by
  calc
    _ ≤ ∑ e ∈ selected, ∑ b ∈ bins, if e ∈ bucket b then cap b else 0 := by
      apply Finset.sum_le_sum
      intro e he
      by_cases h : 0 < coefficient e
      · obtain ⟨b,hb,listed,hCap⟩ := cover e he h
        refine hCap.trans ?_
        have hit := Finset.single_le_sum
          (f := fun b => if e ∈ bucket b then cap b else 0) (fun _ _ => Nat.zero_le _) hb
        simpa only [if_pos listed] using hit
      · have zero : coefficient e = 0 := by omega
        rw [zero]
        exact Nat.zero_le _
    _ = ∑ b ∈ bins, (selected.filter (fun e => e ∈ bucket b)).card * cap b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := Finset.sum_le_sum (fun b hb => Nat.mul_le_mul_right (cap b) (by
      have h := limits b hb
      omega))

end
end WeakTotalColoring
