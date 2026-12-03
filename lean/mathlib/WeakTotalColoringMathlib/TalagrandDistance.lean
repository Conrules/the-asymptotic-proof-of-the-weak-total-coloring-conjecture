import Mathlib.Algebra.BigOperators.Fin
import WeakTotalColoringMathlib.TalagrandProduct

namespace WeakTotalColoring.Talagrand

noncomputable section
open scoped Classical BigOperators

universe u

open RealFiniteProbability

/-- For a law on the lower event, the squared norm of its mean mismatch vector. -/
def squaredMismatch {n : Nat} {domain : Fin n → Type u} (x : (i : Fin n) → domain i)
    (near : RealFiniteProbability ((i : Fin n) → domain i)) : ℝ :=
  ∑ i : Fin n, (near.mass (fun y => y i ≠ x i)) ^ 2

variable {n : Nat} {domain : Fin (n + 1) → Type u}

private abbrev Tail (domain : Fin (n + 1) → Type u) := (i : Fin n) → domain i.succ

def liftFiber (head : domain 0) (law : RealFiniteProbability (Tail domain)) :
    RealFiniteProbability ((i : Fin (n + 1)) → domain i) :=
  law.map (fun tail => Fin.cases head tail)

theorem squaredMismatch_liftFiber (head base : domain 0) (tail : Tail domain)
    (law : RealFiniteProbability (Tail domain)) :
    squaredMismatch (Fin.cases head tail) (liftFiber base law) =
      (if base ≠ head then (1 : ℝ) else 0) ^ 2 + squaredMismatch tail law := by
  unfold squaredMismatch liftFiber
  rw [Fin.sum_univ_succ]
  simp only [mass_map, Fin.cases_zero, Fin.cases_succ, mass_const]
  by_cases h : base ≠ head <;> simp [h]

theorem squaredMismatch_liftFiber_le (head base : domain 0) (tail : Tail domain)
    (law : RealFiniteProbability (Tail domain)) :
    squaredMismatch (Fin.cases head tail) (liftFiber base law) ≤ 1 + squaredMismatch tail law := by
  rw [squaredMismatch_liftFiber]
  split <;> norm_num

private theorem square_mixture_le (x y p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    ((1 - p) * x + p * y) ^ 2 ≤ (1 - p) * x ^ 2 + p * y ^ 2 := by
  have penalty := mul_nonneg (mul_nonneg nonneg (sub_nonneg.mpr leOne)) (sq_nonneg (x - y))
  calc
    _ = (1 - p) * x ^ 2 + p * y ^ 2 - p * (1 - p) * (x - y) ^ 2 := by ring
    _ ≤ _ := sub_le_self _ penalty

/-- Mixing the current and a different fiber incurs a squared penalty at most
`p²` at the new coordinate. The remaining cost is bounded by convexity. -/
theorem squaredMismatch_mixedFiber_le (head base : domain 0) (tail : Tail domain)
    (first second : RealFiniteProbability (Tail domain)) (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    squaredMismatch (Fin.cases head tail)
        (mixture p nonneg leOne (liftFiber head first) (liftFiber base second)) ≤
      p ^ 2 + ((1 - p) * squaredMismatch tail first + p * squaredMismatch tail second) := by
  unfold squaredMismatch
  rw [Fin.sum_univ_succ]
  have selfFalse : (head ≠ head) = False := propext ⟨fun h => h rfl, False.elim⟩
  simp only [mass_mixture, liftFiber, mass_map, Fin.cases_zero, Fin.cases_succ, mass_const, selfFalse,
    if_false, mul_zero, zero_add]
  apply add_le_add
  · by_cases h : base ≠ head <;> simp [h, sq_nonneg]
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => square_mixture_le _ _ p nonneg leOne

theorem exp_mixedFiber_le (head base : domain 0) (tail : Tail domain)
    (first second : RealFiniteProbability (Tail domain)) (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    Real.exp (squaredMismatch (Fin.cases head tail)
        (mixture p nonneg leOne (liftFiber head first) (liftFiber base second)) / 4) ≤
      Real.exp (p ^ 2 / 4) *
        ((1 - p) * Real.exp (squaredMismatch tail first / 4) + p * Real.exp (squaredMismatch tail second / 4)) := by
  calc
    _ ≤ Real.exp ((p ^ 2 + ((1 - p) * squaredMismatch tail first + p * squaredMismatch tail second)) / 4) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (squaredMismatch_mixedFiber_le head base tail first second p nonneg leOne) (by norm_num))
    _ = Real.exp (p ^ 2 / 4) * Real.exp ((1 - p) * (squaredMismatch tail first / 4) +
        p * (squaredMismatch tail second / 4)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mixture_le _ _ p nonneg leOne) (Real.exp_pos _).le

theorem exp_liftFiber_le (head base : domain 0) (tail : Tail domain)
    (law : RealFiniteProbability (Tail domain)) :
    Real.exp (squaredMismatch (Fin.cases head tail) (liftFiber base law) / 4) ≤
      Real.exp (1 / 4) * Real.exp (squaredMismatch tail law / 4) := by
  rw [← Real.exp_add, ← add_div]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (squaredMismatch_liftFiber_le head base tail law) (by norm_num))

theorem expectation_exp_liftFiber_le (head base : domain 0) (tails : RealFiniteProbability (Tail domain))
    (near : Tail domain → RealFiniteProbability (Tail domain)) (bound : ℝ)
    (inside : tails.expectation (fun x => Real.exp (squaredMismatch x (near x) / 4)) ≤ bound) :
    tails.expectation (fun x => Real.exp (squaredMismatch (Fin.cases head x) (liftFiber base (near x)) / 4)) ≤
      Real.exp (1 / 4) * bound := by
  calc
    _ ≤ tails.expectation (fun x => Real.exp (1 / 4) * Real.exp (squaredMismatch x (near x) / 4)) :=
      tails.expectation_mono_of_almostSure fun row _ _ => exp_liftFiber_le head base row.1 (near row.1)
    _ = Real.exp (1 / 4) * tails.expectation (fun x => Real.exp (squaredMismatch x (near x) / 4)) :=
      tails.expectation_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left inside (Real.exp_pos _).le

theorem expectation_exp_mixedFiber_le (head base : domain 0) (tails : RealFiniteProbability (Tail domain))
    (first second : Tail domain → RealFiniteProbability (Tail domain))
    (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b₁ b₂ : ℝ)
    (inside₁ : tails.expectation (fun x => Real.exp (squaredMismatch x (first x) / 4)) ≤ b₁)
    (inside₂ : tails.expectation (fun x => Real.exp (squaredMismatch x (second x) / 4)) ≤ b₂) :
    tails.expectation (fun x => Real.exp (squaredMismatch (Fin.cases head x)
        (mixture p nonneg leOne (liftFiber head (first x)) (liftFiber base (second x))) / 4)) ≤
      Real.exp (p ^ 2 / 4) * ((1 - p) * b₁ + p * b₂) := by
  calc
    _ ≤ tails.expectation (fun x => Real.exp (p ^ 2 / 4) *
        ((1 - p) * Real.exp (squaredMismatch x (first x) / 4) +
          p * Real.exp (squaredMismatch x (second x) / 4))) :=
      tails.expectation_mono_of_almostSure fun row _ _ =>
        exp_mixedFiber_le head base row.1 (first row.1) (second row.1) p nonneg leOne
    _ = Real.exp (p ^ 2 / 4) *
        ((1 - p) * tails.expectation (fun x => Real.exp (squaredMismatch x (first x) / 4)) +
          p * tails.expectation (fun x => Real.exp (squaredMismatch x (second x) / 4))) := by
      rw [tails.expectation_mul, tails.expectation_add, tails.expectation_mul, tails.expectation_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left inside₁ (sub_nonneg.mpr leOne))
        (mul_le_mul_of_nonneg_left inside₂ nonneg)) (Real.exp_pos _).le

end
end WeakTotalColoring.Talagrand
