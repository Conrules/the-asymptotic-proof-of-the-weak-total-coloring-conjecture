import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import WeakTotalColoringMathlib.RainbowReserveFinish
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring.Rainbow.PartialMatching

open scoped BigOperators Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Color]
variable (reserve : Matrix Row Color Head)

def rowCodegree (r s : Row) : Nat :=
  (Finset.univ.filter fun c => (reserve r c).isSome && (reserve s c).isSome).card

private def indicator (r : Row) (c : Color) : ℝ := if (reserve r c).isSome then 1 else 0

private theorem indicator_sum (r : Row) :
    ∑ c : Color, indicator reserve r c = (rowDegree reserve r : ℝ) := by
  simp [indicator, rowDegree]

private theorem indicator_product_sum (r s : Row) :
    ∑ c : Color, indicator reserve r c * indicator reserve s c = (rowCodegree reserve r s : ℝ) := by
  have perColor (c : Color) : indicator reserve r c * indicator reserve s c =
      if (reserve r c).isSome && (reserve s c).isSome then 1 else 0 := by
    unfold indicator
    cases (reserve r c).isSome <;> cases (reserve s c).isSome <;> simp
  simp only [perColor, rowCodegree, Finset.sum_boole]

private def cross (d : ℝ) (r s : Row) : ℝ :=
  ∑ c : Color, (indicator reserve r c - d) * (indicator reserve s c - d)

private theorem cross_diag_bound (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (r : Row) :
    cross reserve d r r ≤ (Fintype.card Color : ℝ) := by
  calc
    _ ≤ ∑ _ : Color, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      have window : |indicator reserve r c - d| ≤ 1 := by
        unfold indicator
        cases (reserve r c).isSome <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
          constructor <;> linarith
      have win : |indicator reserve r c - d| ≤ |(1 : ℝ)| := by simpa using window
      simpa [pow_two] using sq_le_sq.mpr win
    _ = _ := by simp

private theorem cross_formula (d : ℝ) (r s : Row) :
    cross reserve d r s = (rowCodegree reserve r s : ℝ) - d * (rowDegree reserve r : ℝ) -
      d * (rowDegree reserve s : ℝ) + d ^ 2 * (Fintype.card Color : ℝ) := by
  have term (c : Color) : (indicator reserve r c - d) * (indicator reserve s c - d) =
      indicator reserve r c * indicator reserve s c - d * indicator reserve r c -
        d * indicator reserve s c + d ^ 2 := by ring
  unfold cross
  simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    indicator_product_sum, indicator_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem cross_offdiag_bound (d e : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (e0 : 0 ≤ e) {r s : Row}
    (dr : d * (Fintype.card Color : ℝ) - e ≤ (rowDegree reserve r : ℝ))
    (ds : d * (Fintype.card Color : ℝ) - e ≤ (rowDegree reserve s : ℝ))
    (codeg : (rowCodegree reserve r s : ℝ) ≤ d ^ 2 * (Fintype.card Color : ℝ) + e) :
    cross reserve d r s ≤ 3 * e := by
  have scaledR := mul_le_mul_of_nonneg_left dr d0
  have scaledS := mul_le_mul_of_nonneg_left ds d0
  have ed := mul_le_mul_of_nonneg_right d1 e0
  rw [cross_formula]
  linarith only [codeg, scaledR, scaledS, ed]

private def load (A : Finset Row) (c : Color) : ℝ := ∑ r ∈ A, indicator reserve r c

private theorem variance_eq_cross (A : Finset Row) (d : ℝ) :
    ∑ c : Color, (load reserve A c - d * (A.card : ℝ)) ^ 2 =
      ∑ r ∈ A, ∑ s ∈ A, cross reserve d r s := by
  have centered (c : Color) : load reserve A c - d * (A.card : ℝ) =
      ∑ r ∈ A, (indicator reserve r c - d) := by
    simp only [load, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  simp only [centered, pow_two, Finset.sum_mul_sum, cross]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]

/-- The summed squared discrepancy of column loads, obtained directly
from the row degree lower bound and the row codegree upper bound. -/
theorem row_load_variance (A : Finset Row) (d e : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (e0 : 0 ≤ e)
    (degrees : ∀ r, d * (Fintype.card Color : ℝ) - e ≤ (rowDegree reserve r : ℝ))
    (codegrees : ∀ r s, r ≠ s → (rowCodegree reserve r s : ℝ) ≤ d ^ 2 * (Fintype.card Color : ℝ) + e) :
    ∑ c : Color, (load reserve A c - d * (A.card : ℝ)) ^ 2 ≤
      (Fintype.card Color : ℝ) * (A.card : ℝ) + 3 * e * (A.card : ℝ) ^ 2 := by
  rw [variance_eq_cross]
  have inner (r : Row) (hr : r ∈ A) :
      ∑ s ∈ A, cross reserve d r s ≤ (Fintype.card Color : ℝ) + 3 * e * (A.card : ℝ) := by
    calc
      _ ≤ ∑ s ∈ A, ((if s = r then (Fintype.card Color : ℝ) else 0) + 3 * e) := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : s = r
        · subst s
          simpa using (cross_diag_bound reserve d d0 d1 r).trans
            (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) e0))
        · simpa [hs] using cross_offdiag_bound reserve d e d0 d1 e0
            (degrees r) (degrees s) (codegrees r s (Ne.symm hs))
      _ = _ := by
        simp [Finset.sum_add_distrib, hr, nsmul_eq_mul]
        ring
  calc
    _ ≤ ∑ _r ∈ A, ((Fintype.card Color : ℝ) + 3 * e * (A.card : ℝ)) :=
      Finset.sum_le_sum inner
    _ = _ := by simp [nsmul_eq_mul]; ring

omit [Fintype Color] in
private theorem rectangleCount_eq_sum_load (A : Finset Row) (B : Finset Color) :
    (rectangleCount reserve A B : ℝ) = ∑ c ∈ B, load reserve A c := by
  unfold rectangleCount load
  rw [← Finset.sum_boole]
  rw [Finset.sum_product]
  exact Finset.sum_comm

/-- A matrix with near-typical row degrees and codegrees has many
cells in every sufficiently large rectangle. -/
theorem rectangleCount_gt_half_density (d e : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ e)
    (degrees : ∀ r, d * (Fintype.card Color : ℝ) - e ≤ (rowDegree reserve r : ℝ))
    (codegrees : ∀ r s, r ≠ s → (rowCodegree reserve r s : ℝ) ≤ d ^ 2 * (Fintype.card Color : ℝ) + e)
    {K : Nat} (Kpos : 0 < K)
    (scale : (Fintype.card Color : ℝ) / (K : ℝ) + 3 * e < d ^ 2 * (K : ℝ) / 4)
    (A : Finset Row) (B : Finset Color) (hA : K ≤ A.card) (hB : K ≤ B.card) :
    d * (A.card : ℝ) * (B.card : ℝ) / 2 < (rectangleCount reserve A B : ℝ) := by
  by_contra! sparse
  let a : ℝ := A.card
  let b : ℝ := B.card
  have apos : 0 < a := by dsimp [a]; exact_mod_cast Kpos.trans_le hA
  have bpos : 0 < b := by dsimp [b]; exact_mod_cast Kpos.trans_le hB
  have KposReal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Kpos
  let f (c : Color) := d * a - load reserve A c
  have half : d * a * b / 2 ≤ ∑ c ∈ B, f c := by
    rw [rectangleCount_eq_sum_load] at sparse
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change _ ≤ b * (d * a) - _
    change _ ≤ d * a * b / 2 at sparse
    linarith only [sparse]
  have squared := pow_le_pow_left₀ (by positivity : 0 ≤ d * a * b / 2) half 2
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cauchy
  have variance : ∑ c ∈ B, (f c) ^ 2 ≤ (Fintype.card Color : ℝ) * a + 3 * e * a ^ 2 := by
    have leAll : ∑ c ∈ B, (f c) ^ 2 ≤ ∑ c : Color, (f c) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    refine leAll.trans ?_
    have same (c : Color) : (f c) ^ 2 = (load reserve A c - d * a) ^ 2 := by dsimp [f]; ring
    simp only [same]
    exact row_load_variance reserve A d e d0.le d1 e0 degrees codegrees
  have a_ge : (K : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hA
  have b_ge : (K : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hB
  have divide := div_le_div_of_nonneg_left (Nat.cast_nonneg (Fintype.card Color)) KposReal a_ge
  have right := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b_ge (sq_nonneg d)) (by norm_num : (0 : ℝ) ≤ 4)
  have left : (Fintype.card Color : ℝ) / a + 3 * e ≤ (Fintype.card Color : ℝ) / (K : ℝ) + 3 * e :=
    add_le_add divide (le_refl _)
  have output : (Fintype.card Color : ℝ) / a + 3 * e < d ^ 2 * b / 4 :=
    (left.trans_lt scale).trans_le right
  have expanded : (Fintype.card Color : ℝ) * a + 3 * e * a ^ 2 < (d ^ 2 * b / 4) * a ^ 2 := by
    have scaled := mul_lt_mul_of_pos_right output (by positivity : 0 < a ^ 2)
    have form : ((Fintype.card Color : ℝ) / a + 3 * e) * a ^ 2 =
        (Fintype.card Color : ℝ) * a + 3 * e * a ^ 2 := by field_simp
    rwa [form] at scaled
  have impossible : (d * a * b / 2) ^ 2 < (d * a * b / 2) ^ 2 := by
    calc
      _ ≤ (∑ c ∈ B, f c) ^ 2 := squared
      _ ≤ b * ∑ c ∈ B, (f c) ^ 2 := cauchy
      _ ≤ b * ((Fintype.card Color : ℝ) * a + 3 * e * a ^ 2) := mul_le_mul_of_nonneg_left variance bpos.le
      _ < b * ((d ^ 2 * b / 4) * a ^ 2) := mul_lt_mul_of_pos_left expanded bpos
      _ = _ := by ring
  exact (lt_irrefl _ impossible)

variable [Fintype Row] {M : Matrix Row Color Head}

/-- Typicality of the reserve alone suffices for the finishing step
when the deficit and the explicit scalar margins allow length-5 paths. -/
theorem exists_perfect_of_typical_reserve (initial : PartialMatching M)
    (restricts : reserve.Restricts M) (proper : reserve.Proper) (palette : Finset Head)
    (reservePalette : ∀ r c h, reserve.Cell r c h → h ∈ palette)
    (initialDisjoint : Disjoint initial.heads palette)
    {N t K : Nat} (rowCard : Fintype.card Row = N) (columnCard : Fintype.card Color = N)
    (initialSize : initial.entries.card + t = N)
    (d e : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ e)
    (degreesR : ∀ r, d * (N : ℝ) - e ≤ (rowDegree reserve r : ℝ))
    (degreesC : ∀ c, d * (N : ℝ) - e ≤ (columnDegree reserve c : ℝ))
    (codegrees : ∀ r s, r ≠ s → (rowCodegree reserve r s : ℝ) ≤ d ^ 2 * (N : ℝ) + e)
    (Kpos : 0 < K)
    (degreeMargin : ((K + 4 * t : Nat) : ℝ) ≤ d * (N : ℝ) - e)
    (scale : (N : ℝ) / (K : ℝ) + 3 * e < d ^ 2 * (K : ℝ) / 4)
    (surplus : (((4 + 3 * t) * N : Nat) : ℝ) ≤ d * (K : ℝ) ^ 2 / 2) :
    ∃ completed : Matrix.PerfectMatching M, ∀ r,
      (r, completed.color r, completed.head r) ∈ initial.entries ∨ reserve.Cell r (completed.color r) (completed.head r) := by
  apply exists_perfect_of_reserve_supported initial restricts proper palette reservePalette initialDisjoint rowCard columnCard
    initialSize (fun r => by exact_mod_cast degreeMargin.trans (degreesR r))
    (fun c => by exact_mod_cast degreeMargin.trans (degreesC c))
  intro A B hA hB
  have edges := rectangleCount_gt_half_density reserve d e d0 d1 e0
    (columnCard.symm ▸ degreesR) (columnCard.symm ▸ codegrees) Kpos (columnCard.symm ▸ scale) A B hA hB
  have a_ge : (K : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
  have b_ge : (K : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB
  have area : (K : ℝ) ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) := by
    rw [pow_two]
    exact mul_le_mul a_ge b_ge (by positivity) (by positivity)
  have threshold : d * (K : ℝ) ^ 2 / 2 ≤ d * (A.card : ℝ) * (B.card : ℝ) / 2 := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left area d0.le) (by norm_num)
  exact_mod_cast (surplus.trans threshold).trans_lt edges

end
end WeakTotalColoring.Rainbow.PartialMatching
