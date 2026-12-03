import WeakTotalColoringMathlib.TalagrandCertificates

namespace WeakTotalColoring
namespace DyadicLayers

noncomputable section
open scoped BigOperators

def dyadic (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

@[simp] theorem dyadic_succ (k : ℕ) : dyadic (k + 1) = dyadic k / 2 := by
  simp only [dyadic, pow_succ, div_eq_mul_inv, one_mul]

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := pow_pos (by norm_num) _

theorem sum_dyadic_le (k N : ℕ) : (∑ j ∈ Finset.range N, dyadic (k + j)) ≤ 2 * dyadic k := by
  have hExact : ∑ j ∈ Finset.range N, dyadic (k + j) = 2 * (dyadic k - dyadic (k + N)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_succ, dyadic_succ]
      ring
  rw [hExact]
  linarith only [(dyadic_pos (k + N)).le]

theorem sum_index_mul_dyadic_le (k N : ℕ) :
    (∑ j ∈ Finset.range N, ((k + j : ℕ) : ℝ) * dyadic (k + j)) ≤ 2 * ((k : ℝ) + 1) * dyadic k := by
  have hExact : ∑ j ∈ Finset.range N, ((k + j : ℕ) : ℝ) * dyadic (k + j) =
      2 * (((k : ℝ) + 1) * dyadic k - (((k + N : ℕ) : ℝ) + 1) * dyadic (k + N)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_succ, dyadic_succ, Nat.cast_succ]
      ring
  rw [hExact]
  have hTerm : 0 ≤ (((k + N : ℕ) : ℝ) + 1) * dyadic (k + N) :=
    mul_nonneg (by positivity) (dyadic_pos _).le
  linarith only [hTerm]

def prefixCount (count : ℕ → ℝ) (N : ℕ) : ℝ := ∑ j ∈ Finset.range N, count j

theorem prefixCount_succ (count : ℕ → ℝ) (N : ℕ) :
    prefixCount count (N + 1) = prefixCount count N + count N := Finset.sum_range_succ _ _

/-- Summing cumulative layer sizes against the dyadic weights charges each new item at most twice. -/
theorem sum_prefix_mul_dyadic_le (k N : ℕ) (count : ℕ → ℝ) (hCount : ∀ j, 0 ≤ count j) :
    (∑ j ∈ Finset.range N, dyadic (k + j) * prefixCount count (j + 1)) ≤
      2 * ∑ j ∈ Finset.range N, dyadic (k + j) * count j := by
  have hExact : ∑ j ∈ Finset.range N, dyadic (k + j) * prefixCount count (j + 1) =
      2 * ((∑ j ∈ Finset.range N, dyadic (k + j) * count j) - dyadic (k + N) * prefixCount count N) := by
    induction N with
    | zero => simp [prefixCount]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show k + (N + 1) = (k + N) + 1 by omega, dyadic_succ, prefixCount_succ]
      ring
  rw [hExact]
  have hTerm : 0 ≤ dyadic (k + N) * prefixCount count N :=
    mul_nonneg (dyadic_pos _).le (Finset.sum_nonneg (fun j _ => hCount j))
  linarith only [hTerm]

/-- Cauchy–Schwarz for layer widths, sizes, and exponential thresholds. -/
theorem sum_layer_thresholds_sq_le (layers : Finset ℕ) (width count exponent : ℕ → ℝ)
    (hWidth : ∀ j, 0 ≤ width j) (hCount : ∀ j, 0 ≤ count j) (hExp : ∀ j, 0 ≤ exponent j) :
    (∑ j ∈ layers, width j * Real.sqrt (count j * exponent j / 2)) ^ 2 ≤
      ((∑ j ∈ layers, count j * width j) * (∑ j ∈ layers, width j * exponent j)) / 2 := by
  let x (j : ℕ) := Real.sqrt (count j * width j)
  let y (j : ℕ) := Real.sqrt (width j * exponent j / 2)
  have hProd (j : ℕ) : x j * y j = width j * Real.sqrt (count j * exponent j / 2) := by
    dsimp only [x, y]
    rw [← Real.sqrt_mul (mul_nonneg (hCount j) (hWidth j)),
      show (count j * width j) * (width j * exponent j / 2) =
        width j ^ 2 * (count j * exponent j / 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (hWidth j)]
  have hX (j : ℕ) : (x j) ^ 2 = count j * width j := Real.sq_sqrt (mul_nonneg (hCount j) (hWidth j))
  have hY (j : ℕ) : (y j) ^ 2 = width j * exponent j / 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (hWidth j) (hExp j)) (by norm_num))
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq layers x y
  simp only [hProd, hX, hY] at hCauchy
  simp only [div_eq_mul_inv] at hCauchy ⊢
  rw [← Finset.sum_mul] at hCauchy
  simpa only [mul_assoc] using hCauchy

/-- The sum of the dyadic layer tolerances in Lemma 3.8, for the finite sequence of
levels starting at k. Empty intermediate levels have zero size. -/
theorem sum_dyadic_layer_thresholds_le (k N : ℕ) (count : ℕ → ℝ)
    (C beta betaRow B parameters offset : ℝ)
    (hCount : ∀ j, 0 ≤ count j) (hC : 0 ≤ C) (hBetaRow : 0 < betaRow)
    (hB : 0 ≤ B) (hParameters : 0 ≤ parameters) (hOffset : 0 ≤ offset)
    (hWidth : dyadic k ≤ 2 * betaRow)
    (hSum : (∑ j ∈ Finset.range N, count j * dyadic (k + j)) ≤ 2 * C) :
    let height (j : ℕ) := B * ((k + j : ℕ) : ℝ) + 5 * beta ^ 2 * prefixCount count (j + 1) +
      (5 * beta ^ 2 * parameters + offset)
    (∑ j ∈ Finset.range N, dyadic (k + j) * Real.sqrt (count j * height j / 2)) ≤
      2 * Real.sqrt (C * betaRow *
        (B * ((k : ℝ) + 1) + offset + 5 * C * beta ^ 2 / betaRow + 5 * parameters * beta ^ 2)) := by
  let w (j : ℕ) := dyadic (k + j)
  let height (j : ℕ) := B * ((k + j : ℕ) : ℝ) + 5 * beta ^ 2 * prefixCount count (j + 1) +
    (5 * beta ^ 2 * parameters + offset)
  let terms := B * ((k : ℝ) + 1) + offset + 5 * C * beta ^ 2 / betaRow + 5 * parameters * beta ^ 2
  have hW (j : ℕ) : 0 ≤ w j := (dyadic_pos _).le
  have hHeight (j : ℕ) : 0 ≤ height j := by
    have hPrefix : 0 ≤ prefixCount count (j + 1) := Finset.sum_nonneg (fun i _ => hCount i)
    dsimp only [height]
    positivity
  have hTerms : 0 ≤ terms := by dsimp only [terms]; positivity
  have hExpSum : ∑ j ∈ Finset.range N, w j * height j =
      B * (∑ j ∈ Finset.range N, ((k + j : ℕ) : ℝ) * w j) +
      (5 * beta ^ 2) * (∑ j ∈ Finset.range N, w j * prefixCount count (j + 1)) +
      (5 * beta ^ 2 * parameters + offset) * (∑ j ∈ Finset.range N, w j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [height]
    ring
  have hFirst : (∑ j ∈ Finset.range N, ((k + j : ℕ) : ℝ) * w j) ≤ 4 * betaRow * ((k : ℝ) + 1) := by
    refine (sum_index_mul_dyadic_le k N).trans ?_
    have h := mul_le_mul_of_nonneg_left hWidth (show 0 ≤ 2 * ((k : ℝ) + 1) by positivity)
    linarith only [h]
  have hSecond : (∑ j ∈ Finset.range N, w j * prefixCount count (j + 1)) ≤ 4 * C := by
    refine (sum_prefix_mul_dyadic_le k N count hCount).trans ?_
    have h : (∑ j ∈ Finset.range N, w j * count j) ≤ 2 * C := by simpa only [w, mul_comm] using hSum
    linarith only [h]
  have hThird : (∑ j ∈ Finset.range N, w j) ≤ 4 * betaRow := (sum_dyadic_le k N).trans (by linarith)
  have hCombined : (∑ j ∈ Finset.range N, w j * height j) ≤ 4 * betaRow * terms := by
    rw [hExpSum]
    have a := mul_le_mul_of_nonneg_left hFirst hB
    have b := mul_le_mul_of_nonneg_left hSecond (show 0 ≤ 5 * beta ^ 2 by positivity)
    have c := mul_le_mul_of_nonneg_left hThird
      (show 0 ≤ 5 * beta ^ 2 * parameters + offset by positivity)
    have hIdentity : B * (4 * betaRow * ((k : ℝ) + 1)) + (5 * beta ^ 2) * (4 * C) +
        (5 * beta ^ 2 * parameters + offset) * (4 * betaRow) = 4 * betaRow * terms := by
      dsimp only [terms]
      field_simp [hBetaRow.ne']
      ring
    linarith only [a, b, c, hIdentity]
  have hExpNonneg : 0 ≤ ∑ j ∈ Finset.range N, w j * height j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hW j) (hHeight j))
  have hCauchy := sum_layer_thresholds_sq_le (Finset.range N) w count height hW hCount hHeight
  have hSquare : (∑ j ∈ Finset.range N, w j * Real.sqrt (count j * height j / 2)) ^ 2 ≤
      4 * (C * betaRow * terms) := by
    calc
      _ ≤ ((∑ j ∈ Finset.range N, count j * w j) * (∑ j ∈ Finset.range N, w j * height j)) / 2 := hCauchy
      _ ≤ (2 * C * (∑ j ∈ Finset.range N, w j * height j)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSum hExpNonneg) (by norm_num)
      _ ≤ (2 * C * (4 * betaRow * terms)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCombined (by positivity)) (by norm_num)
      _ = _ := by ring
  have hRad : 0 ≤ C * betaRow * terms := by positivity
  have hRhs : (2 * Real.sqrt (C * betaRow * terms)) ^ 2 = 4 * (C * betaRow * terms) := by
    rw [mul_pow, Real.sq_sqrt hRad]
    norm_num
  rw [← hRhs] at hSquare
  have hLeft : 0 ≤ ∑ j ∈ Finset.range N, w j * Real.sqrt (count j * height j / 2) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hW j) (Real.sqrt_nonneg _))
  have hRight : 0 ≤ 2 * Real.sqrt (C * betaRow * terms) := by positivity
  have h := sq_le_sq.mp hSquare
  rw [abs_of_nonneg hLeft, abs_of_nonneg hRight] at h
  exact h

end
end DyadicLayers
end WeakTotalColoring
