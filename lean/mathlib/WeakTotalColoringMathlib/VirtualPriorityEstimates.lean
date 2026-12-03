import WeakTotalColoringMathlib.DegreeScales
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators
noncomputable section

/-- The limiting retention probability in the virtual proposal experiment. -/
def retentionLimit : ℝ := (1 - Real.exp (-2)) / 2

private theorem exp_neg_linear_error {a : ℝ} (positive : 0 ≤ a) :
    0 ≤ Real.exp (-a) - (1 - a) ∧ Real.exp (-a) - (1 - a) ≤ a ^ 2 := by
  have basic := Real.add_one_le_exp (-a)
  refine ⟨by linarith, ?_⟩
  have inverse : Real.exp (-a) ≤ (1 + a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp a])
  have rational : (1 + a)⁻¹ ≤ 1 - a + a ^ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have cube : 0 ≤ a ^ 3 := pow_nonneg positive 3
    nlinarith
  linarith

/-- Binomial no-hit probabilities differ from their Poisson approximation by
at most the sum of the squared individual hit probabilities. -/
theorem product_no_hit_error {I : Type*} (sites : Finset I) (p : I → ℝ)
    (nonneg : ∀ i ∈ sites, 0 ≤ p i) (atMostOne : ∀ i ∈ sites, p i ≤ 1) :
    0 ≤ Real.exp (-(∑ i ∈ sites, p i)) - ∏ i ∈ sites, (1 - p i) ∧
    Real.exp (-(∑ i ∈ sites, p i)) - ∏ i ∈ sites, (1 - p i) ≤ ∑ i ∈ sites, p i ^ 2 := by
  classical
  induction sites using Finset.induction_on with
  | empty => simp
  | @insert i sites away ih =>
    have ip := nonneg i (Finset.mem_insert_self _ _)
    have i1 := atMostOne i (Finset.mem_insert_self _ _)
    have remains : ∀ j ∈ sites, 0 ≤ p j := fun j h => nonneg j (Finset.mem_insert_of_mem h)
    have remainOne : ∀ j ∈ sites, p j ≤ 1 := fun j h => atMostOne j (Finset.mem_insert_of_mem h)
    obtain ⟨first, second⟩ := ih remains remainOne
    rw [Finset.sum_insert away, Finset.prod_insert away, Finset.sum_insert away, neg_add, Real.exp_add]
    let E := Real.exp (-(∑ j ∈ sites, p j))
    let P := ∏ j ∈ sites, (1 - p j)
    let e := Real.exp (-(p i)) - (1 - p i)
    have E0 : 0 ≤ E := (Real.exp_pos _).le
    have E1 : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg remains))
    obtain ⟨e0, e2⟩ := exp_neg_linear_error ip
    have eq : Real.exp (-(p i)) * E - (1 - p i) * P = e * E + (1 - p i) * (E - P) := by
      unfold e
      ring
    change 0 ≤ Real.exp (-(p i)) * E - (1 - p i) * P ∧
      Real.exp (-(p i)) * E - (1 - p i) * P ≤ p i ^ 2 + ∑ j ∈ sites, p j ^ 2
    rw [eq]
    constructor
    · exact add_nonneg (mul_nonneg e0 E0) (mul_nonneg (sub_nonneg.mpr i1) first)
    · apply add_le_add
      · calc
          _ ≤ e * 1 := mul_le_mul_of_nonneg_left E1 e0
          _ ≤ _ := by rw [mul_one]; exact e2
      · calc
          _ ≤ 1 * (E - P) := mul_le_mul_of_nonneg_right (by linarith) first
          _ ≤ _ := by simpa using second

private theorem exp_neg_lipschitz {a b : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  suffices first : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| by
    rcases le_total a b with ab | ba
    · exact first a b an ab
    · simpa only [abs_sub_comm] using first b a bn ba
  intro x y xn xy
  have order := Real.exp_le_exp.mpr (neg_le_neg xy)
  rw [abs_of_nonneg (sub_nonneg.mpr order), abs_of_nonpos (sub_nonpos.mpr xy)]
  have base : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr xn)
  have linear : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
    linarith [Real.add_one_le_exp (-(y - x))]
  have split : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [split]
  have bound := mul_le_mul_of_nonneg_left linear (Real.exp_pos (-x)).le
  have scale := mul_le_mul_of_nonneg_right base (sub_nonneg.mpr xy)
  nlinarith

/-- A perturbed Poisson rate adds at most the absolute rate error to the
product approximation. -/
theorem product_no_hit_error_rate {I : Type*} (sites : Finset I) (p : I → ℝ)
    (nonneg : ∀ i ∈ sites, 0 ≤ p i) (atMostOne : ∀ i ∈ sites, p i ≤ 1)
    (target : ℝ) (targetNonneg : 0 ≤ target) :
    |(∏ i ∈ sites, (1 - p i)) - Real.exp (-target)| ≤
      (∑ i ∈ sites, p i ^ 2) + |(∑ i ∈ sites, p i) - target| := by
  obtain ⟨lo, hi⟩ := product_no_hit_error sites p nonneg atMostOne
  have e := exp_neg_lipschitz (Finset.sum_nonneg nonneg) targetNonneg
  refine (abs_sub_le _ (Real.exp (-(∑ i ∈ sites, p i))) _).trans (add_le_add ?_ e)
  rwa [abs_sub_comm, abs_of_nonneg lo]

private theorem geometric_sum_mul_sub (k : ℕ) (r : ℝ) :
    (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- Rounding the independent uniform priorities to a grid changes the
average two-family Poisson retention factor by at most (2/M). -/
theorem priority_average_error {M : ℕ} (large : 4 ≤ M) :
    |(∑ j ∈ Finset.range M, Real.exp (-2 * (j : ℝ) / M)) / (M : ℝ) - retentionLimit| ≤ 2 / M := by
  have ml : (4 : ℝ) ≤ M := by exact_mod_cast large
  have mp : (0 : ℝ) < M := by linarith
  let s : ℝ := 2 / M
  let r := Real.exp (-s)
  let den := (M : ℝ) * (1 - r)
  let average := (∑ j ∈ Finset.range M, Real.exp (-2 * (j : ℝ) / M)) / (M : ℝ)
  have spos : 0 ≤ s := by positivity
  obtain ⟨lo, hi⟩ := exp_neg_linear_error spos
  have sM : (M : ℝ) * s = 2 := by dsimp [s]; field_simp
  have sSqM : (M : ℝ) * s ^ 2 = 4 / M := by dsimp [s]; field_simp; ring
  have denLower : 2 - 4 / (M : ℝ) ≤ den := by
    have h := mul_le_mul_of_nonneg_left hi mp.le
    change (M : ℝ) * (r - (1 - s)) ≤ (M : ℝ) * s ^ 2 at h
    rw [sSqM] at h
    dsimp [den]
    linarith only [h, sM]
  have denUpper : den ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left lo mp.le
    change (M : ℝ) * 0 ≤ (M : ℝ) * (r - (1 - s)) at h
    dsimp [den]
    linarith only [h, sM]
  have one : 1 ≤ den :=
    (show (1 : ℝ) ≤ 2 - 4 / (M : ℝ) by
      have hh := (div_le_iff₀ mp).mpr (show (4 : ℝ) ≤ 1 * (M : ℝ) by simpa using ml)
      linarith).trans denLower
  have geom (j : ℕ) : Real.exp (-2 * (j : ℝ) / M) = r ^ j := by
    unfold r
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [s]
    ring
  have endGeom : r ^ M = Real.exp (-2) := by
    rw [← geom M]
    congr 1
    field_simp
  have times : average * den = 2 * retentionLimit := by
    dsimp [average, den, retentionLimit]
    simp_rw [geom]
    calc
      _ = (∑ j ∈ Finset.range M, r ^ j) * (1 - r) := by field_simp
      _ = _ := by rw [geometric_sum_mul_sub, endGeom]; ring
  have ρ : 0 ≤ retentionLimit ∧ retentionLimit ≤ 1 / 2 := by
    unfold retentionLimit
    exact ⟨by linarith [Real.exp_le_one_iff.mpr (show (-2 : ℝ) ≤ 0 by norm_num)],
      by linarith [Real.exp_pos (-2)]⟩
  have diff : (average - retentionLimit) * den = retentionLimit * (2 - den) := by linarith only [times]
  have positive := zero_lt_one.trans_le one
  change |average - retentionLimit| ≤ _
  have nonnegative : 0 ≤ average - retentionLimit := by
    exact (nonneg_of_mul_nonneg_left (by rw [diff]; exact mul_nonneg ρ.1 (sub_nonneg.mpr denUpper)) positive)
  rw [abs_of_nonneg nonnegative]
  have small : retentionLimit * (2 - den) ≤ 2 / (M : ℝ) := by
    have denDiff : 0 ≤ 2 - den := sub_nonneg.mpr denUpper
    have bound : 2 - den ≤ 4 / (M : ℝ) := by linarith
    have b := mul_le_mul ρ.2 bound denDiff (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact b.trans_eq (by ring)
  calc
    _ ≤ (average - retentionLimit) * den := by
      have h := mul_le_mul_of_nonneg_left one nonnegative
      simpa using h
    _ ≤ _ := by rw [diff]; exact small

end

end WeakTotalColoring.VirtualColoring

