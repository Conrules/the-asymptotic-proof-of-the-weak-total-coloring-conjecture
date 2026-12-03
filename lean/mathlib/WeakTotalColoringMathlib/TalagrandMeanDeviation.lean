import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WeakTotalColoringMathlib.RealFiniteProbability

namespace WeakTotalColoring.Talagrand

noncomputable section
open scoped BigOperators
universe u

private theorem exists_layer_count (B u : ℝ) (hB : 0 ≤ B) (hu : 0 < u) :
    ∃ N : ℕ, (N : ℝ) * u ≤ B ∧ B ≤ ((N : ℝ) + 1) * u := by
  classical
  have hex : ∃ N : ℕ, B ≤ ((N : ℝ) + 1) * u := by
    obtain ⟨n, hn⟩ := exists_nat_gt (B / u)
    have hb : B < (n : ℝ) * u := (div_lt_iff₀ hu).mp hn
    exact ⟨n, hb.le.trans (mul_le_mul_of_nonneg_right (by linarith) hu.le)⟩
  have chosen := Nat.find_spec hex
  cases hN : Nat.find hex with
  | zero => exact ⟨0, by simpa using hB, by simpa only [hN] using chosen⟩
  | succ n =>
    have earlier : n < Nat.find hex := by rw [hN]; exact Nat.lt_succ_self n
    have lower := lt_of_not_ge (Nat.find_min hex earlier)
    exact ⟨n + 1, by simpa only [Nat.cast_add, Nat.cast_one] using lower.le,
      by simpa only [hN] using chosen⟩

private theorem le_layer_sum (z u : ℝ) (hu : 0 < u) (N : ℕ) (cap : z ≤ ((N : ℝ) + 1) * u) :
    z ≤ u + u * (∑ i ∈ Finset.range N, if ((i : ℝ) + 1) * u < z then (1 : ℝ) else 0) := by
  classical
  induction N with
  | zero => simpa using cap
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases top : ((N : ℝ) + 1) * u < z
    · have allEarly : ∀ i ∈ Finset.range N, ((i : ℝ) + 1) * u < z := by
        intro i hi
        have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
        have hle : (i : ℝ) + 1 ≤ (N : ℝ) + 1 := by linarith
        exact (mul_le_mul_of_nonneg_right hle hu.le).trans_lt top
      rw [if_pos top, Finset.sum_congr rfl (fun i hi => if_pos (allEarly i hi))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      convert cap using 1
      push_cast
      ring
    · rw [if_neg top, add_zero]
      exact ih (le_of_not_gt top)

private theorem expectation_sum_range {Ω : Type u} (P : RealFiniteProbability Ω) (f : ℕ → Ω → ℝ) (N : ℕ) :
    P.expectation (fun x => ∑ i ∈ Finset.range N, f i x) = ∑ i ∈ Finset.range N, P.expectation (f i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [P.expectation_add, ih]

private theorem half_geometric_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem exponential_layer_sum_le_one (N : ℕ) :
    (∑ i ∈ Finset.range N, Real.exp (-((i : ℝ) + 1))) ≤ 1 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have eq : -((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) * (-1) := by push_cast; ring
      rw [eq, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hinv _
    _ = 1 - (1 / 2 : ℝ) ^ N := half_geometric_sum N
    _ ≤ 1 := sub_le_self _ (pow_nonneg (by norm_num) _)

/-- A nonnegative bounded variable's expected value is controlled by its discrete layer tails. -/
theorem expectation_le_of_discrete_exp_tail {Ω : Type u} (P : RealFiniteProbability Ω) (Z : Ω → ℝ)
    (B u θ : ℝ) (hu : 0 < u) (hθ : 0 ≤ θ)
    (nonneg : P.AlmostSure (fun x => 0 ≤ Z x)) (upper : P.AlmostSure (fun x => Z x ≤ B))
    (tail : ∀ i : ℕ, P.mass (fun x => ((i : ℝ) + 1) * u < Z x) ≤
      4 * Real.exp (-((i : ℝ) + 1)) + 3 * θ) : P.expectation Z ≤ 5 * u + 3 * θ * B := by
  have upperMean := P.expectation_mono_of_almostSure (f := Z) (g := fun _ => B) upper
  rw [P.expectation_const] at upperMean
  have Bnonneg := (P.expectation_nonneg Z nonneg).trans upperMean
  obtain ⟨N, hNLower, hNUpper⟩ := exists_layer_count B u Bnonneg hu
  have hMean := P.expectation_mono_of_almostSure
    (f := Z) (g := fun x => u + u * (∑ i ∈ Finset.range N, if ((i : ℝ) + 1) * u < Z x then (1 : ℝ) else 0))
    (upper.mono fun x hx => le_layer_sum (Z x) u hu N (hx.trans hNUpper))
  rw [P.expectation_add, P.expectation_const, P.expectation_mul, expectation_sum_range] at hMean
  change P.expectation Z ≤ u + u * (∑ i ∈ Finset.range N, P.mass (fun x => ((i : ℝ) + 1) * u < Z x)) at hMean
  have hsum : (∑ i ∈ Finset.range N, P.mass (fun x => ((i : ℝ) + 1) * u < Z x)) ≤ 4 + 3 * θ * (N : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (4 * Real.exp (-((i : ℝ) + 1)) + 3 * θ) :=
        Finset.sum_le_sum (fun i _ => tail i)
      _ = 4 * (∑ i ∈ Finset.range N, Real.exp (-((i : ℝ) + 1))) + 3 * θ * (N : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := by linarith [exponential_layer_sum_le_one N]
  calc
    _ ≤ u + u * (∑ i ∈ Finset.range N, P.mass (fun x => ((i : ℝ) + 1) * u < Z x)) := hMean
    _ ≤ u + u * (4 + 3 * θ * (N : ℝ)) := add_le_add (le_refl u) (mul_le_mul_of_nonneg_left hsum hu.le)
    _ = 5 * u + 3 * θ * ((N : ℝ) * u) := by ring
    _ ≤ _ := by
      have hcoef : 0 ≤ 3 * θ := mul_nonneg (by norm_num) hθ
      exact add_le_add (le_refl (5 * u)) (mul_le_mul_of_nonneg_left hNLower hcoef)

private theorem exponent_at_layer_ge (b m u j : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hu : 0 < u) (hj : 1 ≤ j)
    (scale_linear : 8 * b ≤ u) (scale_quadratic : 8 * b * m ≤ u ^ 2) :
    j ≤ (j * u) ^ 2 / (4 * b * (m + j * u)) := by
  have hjPos : 0 < j := by linarith
  have hproduct : 0 < j * u := mul_pos hjPos hu
  have hden : 0 < 4 * b * (m + j * u) := mul_pos (by positivity) (add_pos_of_nonneg_of_pos hm hproduct)
  have bm : 8 * b * m ≤ j * u ^ 2 := by
    apply scale_quadratic.trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj (sq_nonneg u)
  have bj : 8 * b * (j * u) ≤ u * (j * u) := mul_le_mul_of_nonneg_right scale_linear hproduct.le
  have oneFactor : 4 * b * (m + j * u) ≤ j * u ^ 2 := by nlinarith only [bm, bj]
  apply (le_div_iff₀ hden).mpr
  calc
    j * (4 * b * (m + j * u)) ≤ j * (j * u ^ 2) := mul_le_mul_of_nonneg_left oneFactor hjPos.le
    _ = (j * u) ^ 2 := by ring

/-- Sum a Talagrand median-deviation tail on a finite grid. The cap keeps the total contribution
of exceptional outcomes at `3 θ B`, without any integration argument. -/
theorem expectation_le_of_talagrand_deviation_tail {Ω : Type u} (P : RealFiniteProbability Ω) (Z : Ω → ℝ)
    (B b m u θ : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hu : 0 < u) (hθ : 0 ≤ θ)
    (scale_linear : 8 * b ≤ u) (scale_quadratic : 8 * b * m ≤ u ^ 2)
    (nonneg : P.AlmostSure (fun x => 0 ≤ Z x)) (upper : P.AlmostSure (fun x => Z x ≤ B))
    (tail : ∀ t : ℝ, 0 < t → P.mass (fun x => t < Z x) ≤
      4 * Real.exp (-(t ^ 2 / (4 * b * (m + t)))) + 3 * θ) : P.expectation Z ≤ 5 * u + 3 * θ * B := by
  apply expectation_le_of_discrete_exp_tail P Z B u θ hu hθ nonneg upper
  intro i
  have hj : 1 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have ht : 0 < ((i : ℝ) + 1) * u := by positivity
  have hExp := exponent_at_layer_ge b m u ((i : ℝ) + 1) hb hm hu hj scale_linear scale_quadratic
  have hExp' : Real.exp (-((((i : ℝ) + 1) * u) ^ 2 / (4 * b * (m + ((i : ℝ) + 1) * u)))) ≤
      Real.exp (-((i : ℝ) + 1)) := by
    exact Real.exp_le_exp.mpr (neg_le_neg hExp)
  linarith only [tail _ ht, mul_le_mul_of_nonneg_left hExp' (show 0 ≤ (4 : ℝ) by norm_num)]

end
end WeakTotalColoring.Talagrand
