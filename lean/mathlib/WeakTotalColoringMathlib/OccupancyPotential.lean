import Mathlib.Algebra.BigOperators.Ring.Finset
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.OccupancyPotential

open scoped Classical BigOperators

noncomputable section

universe u v

variable {A : Type u} [Fintype A] {K : Type v} [Field K]

/-- The multilinear weight of selecting exactly the leaves in `s`. -/
def selectionWeight (p : A → K) (s : Finset A) : K :=
  (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)

/-- Integration of the occupancy polynomial in the shifted monomial
basis: the monomial `(1-z)^j` contributes `1/(j+1)`. This formula
applies to exact rational probabilities as well as to reals. -/
def potential (p : A → K) : K :=
  ∑ s : Finset A, selectionWeight p s / (s.card + 1)

/-- The product in the manuscript and the exact finite integration
formula use the same shifted monomial coefficients. -/
theorem integrand_expansion (p : A → K) (z : K) :
    (∏ i, (1 - z * p i)) = ∑ s : Finset A, selectionWeight p s * (1 - z) ^ s.card := by
  calc
    _ = ∏ i, (p i * (1 - z) + (1 - p i)) := by
      apply Finset.prod_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Fintype.prod_add]
      apply Finset.sum_congr rfl
      intro s _
      simp only [selectionWeight, Finset.prod_mul_distrib, Finset.prod_const]
      ring

theorem sum_selectionWeight (p : A → K) : ∑ s : Finset A, selectionWeight p s = 1 := by
  simpa using (integrand_expansion p 0).symm

theorem selectionWeight_piecewise (p : A → K) (s : Finset A) :
    selectionWeight p s = ∏ i, if i ∈ s then p i else 1 - p i := by
  rw [Finset.prod_ite, selectionWeight]
  have complement : (Finset.univ.filter fun i => i ∉ s) = sᶜ := by
    ext i
    simp
  rw [Finset.filter_univ_mem, complement]

/-- At the end of the last round the center shares unit weight equally
among the active leaves with the assigned missing color. -/
theorem potential_indicator (s : Finset A) :
    potential (K := K) (fun i => if i ∈ s then 1 else 0) = 1 / (s.card + 1) := by
  classical
  unfold potential
  rw [Finset.sum_eq_single s]
  · rw [selectionWeight_piecewise]
    congr 1
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ s <;> simp [hi]
  · intro t _ distinct
    obtain ⟨i, unequal⟩ : ∃ i, ¬ (i ∈ t ↔ i ∈ s) := by
      by_contra! all
      exact distinct (Finset.ext all)
    rw [selectionWeight_piecewise]
    have zero : (if i ∈ t then (if i ∈ s then (1 : K) else 0) else 1 - (if i ∈ s then 1 else 0)) = 0 := by
      by_cases ht : i ∈ t <;> by_cases hs : i ∈ s <;> simp_all
    exact (congrArg (fun a : K => a / (t.card + 1))
      (Finset.prod_eq_zero (Finset.mem_univ i) zero)).trans (zero_div _)
  · simp

section Ordered

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem selectionWeight_nonneg (p : A → R) (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1)
    (s : Finset A) : 0 ≤ selectionWeight p s := by
  rw [selectionWeight_piecewise]
  apply Finset.prod_nonneg
  intro i _
  split
  · exact nonneg i
  · exact sub_nonneg.mpr (leOne i)

theorem potential_nonneg (p : A → R) (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1) :
    0 ≤ potential p := by
  apply Finset.sum_nonneg
  intro s _
  exact div_nonneg (selectionWeight_nonneg p nonneg leOne s) (by positivity)

theorem potential_le_one (p : A → R) (nonneg : ∀ i, 0 ≤ p i) (leOne : ∀ i, p i ≤ 1) :
    potential p ≤ 1 := by
  rw [← sum_selectionWeight p]
  apply Finset.sum_le_sum
  intro s _
  apply div_le_self (selectionWeight_nonneg p nonneg leOne s)
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

end Ordered

open RealFiniteProbability

/-- A finite row sum can be moved outside finite expectation. -/
theorem expectation_sum {Ω : Type u} {B : Type v} (P : RealFiniteProbability Ω)
    (row : Finset B) (f : B → Ω → ℝ) :
    P.expectation (fun w => ∑ i ∈ row, f i w) = ∑ i ∈ row, P.expectation (f i) := by
  induction row using Finset.induction_on with
  | empty => simp
  | @insert i row notIn ih => simp only [Finset.sum_insert notIn, expectation_add, ih]

/-- The conditional expectation of the occupancy potential is its
preceding value once the remaining leaves read distinct trials. -/
theorem expectation_potential {n : Nat} {X : Fin n → Type u}
    (trials : ∀ i, RealFiniteProbability (X i)) (p : ∀ i, X i → ℝ) :
    (independentTrials trials).expectation (fun x => potential (fun i => p i (x i))) =
      potential (fun i => (trials i).expectation (p i)) := by
  simp only [potential, expectation_sum, div_eq_inv_mul, expectation_mul]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  simp only [selectionWeight_piecewise]
  let factor (i : Fin n) (x : X i) := if i ∈ s then p i x else 1 - p i x
  calc
    _ = (independentTrials trials).expectation (fun ω => ∏ i, factor i (ω i)) := by
      apply congrArg ((independentTrials trials).expectation)
      funext ω
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [factor, hi]
    _ = _ := by
      rw [expectation_product_independentTrials]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [factor, hi]
      · simp only [factor, hi, if_false]
        rw [show (fun x : X i => 1 - p i x) = (fun x => 1 + (-1) * p i x) by
          funext x; ring, expectation_add, expectation_const, expectation_mul,
          neg_one_mul, ← sub_eq_add_neg]

end

end WeakTotalColoring.OccupancyPotential
