import WeakTotalColoring.NibbleLocality
import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring
namespace Nibble

open FiniteProbability

universe u v

/-- A local-lemma application for bad events whose input sets are fixed-radius
neighborhoods of test roots. The dependency bound uses only the neighborhood
size, root-list size, and test multiplicity, independently of the host order. -/
theorem exists_avoiding_neighborhood_tests {n : Nat} {domain : Fin n → Type u}
    (trial : (i : Fin n) → FiniteProbability (domain i)) {Test : Type v} [DecidableEq Test]
    (R : Relations (Fin n)) (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (indices : List Test) (nodup : indices.Nodup) (roots : Test → List (Fin n))
    (testsAt : Fin n → List Test) (lookup : ∀ t i, i ∈ roots t → t ∈ testsAt i)
    (r cap rootBound multiplicity : Nat) (p : Rat)
    (degree : ∀ i, (neighbors i).length ≤ cap)
    (size : ∀ t ∈ indices, (roots t).length ≤ rootBound)
    (times : ∀ i, (testsAt i).length ≤ multiplicity)
    (bad : Test → ((i : Fin n) → domain i) → Bool)
    (localInputs : ∀ t ∈ indices,
      DependsOn (bad t) (fun i => ∃ k ∈ roots t, R.Within r k i))
    (massBound : ∀ t ∈ indices, (independentTrials trial).mass (bad t) ≤ p)
    (small : 4 * p * ((rootBound * (cap ^ (r + r) * multiplicity) : Nat) + 1 : Rat) ≤ 1) :
    ∃ ω, ∀ t ∈ indices, bad t ω = false := by
  let adj := fun t t' => decide (t' ∈ possibleDependentTests neighbors testsAt r (roots t))
  apply exists_avoiding_of_bounded_local_dependencies trial bad indices adj
    (fun t i => ∃ k ∈ roots t, R.Within r k i) p (rootBound * (cap ^ (r + r) * multiplicity))
    nodup small _ localInputs _ massBound
  · intro t ht
    have covered : indices.filter (adj t) ⊆ possibleDependentTests neighbors testsAt r (roots t) := by
      intro t' h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    have first := List.Nodup.length_le_of_subset (nodup.filter (adj t)) covered
    have second := dependent_tests_length_le neighbors testsAt cap multiplicity degree times r (roots t)
    exact Nat.le_trans first (Nat.le_trans second (Nat.mul_le_mul_right _ (size t ht)))
  · rintro t _ t' _ _ unrelated i ⟨x, hx, reaches⟩ ⟨y, hy, reaches'⟩
    have linked := dependent_test_mem R neighbors adjacent roots testsAt lookup hx hy reaches reaches'
    have identified : adj t t' = true := decide_eq_true linked
    exact Bool.noConfusion (unrelated.symm.trans identified)

end Nibble
end WeakTotalColoring
