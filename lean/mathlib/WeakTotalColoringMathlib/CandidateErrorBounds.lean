import WeakTotalColoringMathlib.CandidatePaperBounds

namespace WeakTotalColoring.CandidateGeometry

noncomputable section
open DyadicLayers

def decimalSmall (exponent : ℕ) : ℝ := ((10 : ℝ) ^ exponent)⁻¹

theorem decimalSmall_pos (exponent : ℕ) : 0 < decimalSmall exponent :=
  inv_pos.mpr (pow_pos (by norm_num) _)

theorem decimalSmall_antitone : Antitone decimalSmall := by
  intro i j h
  have hPow : (10 : ℝ) ^ i ≤ (10 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) h
  have hInverse := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (pow_pos (by norm_num) i) hPow
  simpa only [decimalSmall, one_div] using hInverse

theorem decimalSmall_le_one (exponent : ℕ) : decimalSmall exponent ≤ 1 := by
  simpa [decimalSmall] using (decimalSmall_antitone (Nat.zero_le exponent))

private theorem decimal_shift (r s : ℕ) :
    (10 : ℝ) ^ s * decimalSmall (r + s) = decimalSmall r := by
  simp only [decimalSmall, pow_add]
  field_simp [pow_ne_zero r (by norm_num : (10 : ℝ) ≠ 0), pow_ne_zero s (by norm_num : (10 : ℝ) ≠ 0)]

private theorem decimal_power (r s : ℕ) :
    decimalSmall (r * s) = decimalSmall r ^ s := by
  simp only [decimalSmall, pow_mul, inv_pow]

/-- The codegree proportion and the normalized error in the candidate-input lemma. -/
def paperMu : ℝ := decimalSmall ((10 : ℕ) ^ 2000000000)

def paperError : ℝ := decimalSmall 100007002

private def comparisonExponent : ℕ := 100007050

private theorem entryCap_le_small_power {D : ℝ} (hD : 0 < D) (large : paperMu⁻¹ ≤ D) :
    entryCap paperMu D ≤ decimalSmall comparisonExponent ^ 4 := by
  have hm : 0 < paperMu := decimalSmall_pos _
  have hOneDiv : 1 / D ≤ paperMu := by
    apply (div_le_iff₀ hD).mpr
    have h := mul_le_mul_of_nonneg_left large hm.le
    rw [mul_inv_cancel₀ hm.ne'] at h
    exact h
  have hExponent : comparisonExponent * 4 + 26 ≤ (10 : ℕ) ^ 2000000000 := by
    calc
      _ ≤ (10 : ℕ) ^ 10 := by norm_num [comparisonExponent]
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by decide)
  have hMuBound : paperMu ≤ decimalSmall (comparisonExponent * 4 + 26) :=
    decimalSmall_antitone hExponent
  calc
    entryCap paperMu D ≤ (10 : ℝ) ^ 25 * (2 * paperMu) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [hOneDiv]) (by positivity)
    _ ≤ (10 : ℝ) ^ 26 * paperMu := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hm.le
    _ ≤ (10 : ℝ) ^ 26 * decimalSmall (comparisonExponent * 4 + 26) :=
      mul_le_mul_of_nonneg_left hMuBound (by positivity)
    _ = _ := by rw [decimal_shift, decimal_power]

theorem paperEntry_positive {D : ℝ} (hD : 0 < D) : 0 < entryCap paperMu D := by
  change 0 < (10 : ℝ) ^ 25 * (paperMu + 1 / D)
  exact mul_pos (pow_pos (by norm_num) _) (add_pos (decimalSmall_pos _) (div_pos (by norm_num) hD))

theorem paperEntry_le_quarter {D : ℝ} (hD : 0 < D) (large : paperMu⁻¹ ≤ D) :
    entryCap paperMu D ≤ 1 / 4 := by
  have hSmall : decimalSmall comparisonExponent ≤ (1 : ℝ) / 2 := by
    refine (decimalSmall_antitone (show 1 ≤ comparisonExponent by decide)).trans ?_
    norm_num [decimalSmall]
  calc
    _ ≤ decimalSmall comparisonExponent ^ 4 := entryCap_le_small_power hD large
    _ ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (decimalSmall_pos _).le hSmall _
    _ ≤ _ := by norm_num

theorem decimalSmall_add (r s : ℕ) : decimalSmall (r + s) = decimalSmall r * decimalSmall s := by
  simp only [decimalSmall, pow_add]
  field_simp [pow_ne_zero r (by norm_num : (10 : ℝ) ≠ 0), pow_ne_zero s (by norm_num : (10 : ℝ) ≠ 0)]

theorem paperError_eq : paperError = decimalSmall 7000 * decimalSmall 100000000 / 100 := by
  change decimalSmall ((7000 + 100000000) + 2) = _
  have hTwo : decimalSmall 2 = (1 : ℝ) / 100 := by norm_num [decimalSmall]
  rw [decimalSmall_add, decimalSmall_add, hTwo]
  ring

theorem paperError_le_reserve_margin : paperError ≤ (4 : ℝ) / 10000000000000000 := by
  refine (decimalSmall_antitone (show 17 ≤ 100007002 by decide)).trans ?_
  norm_num [decimalSmall]

private theorem nat_index_sq_le_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases large : 2 ≤ k
    · have h₂ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast large
      have hprod := mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ (k : ℝ) + 2 by positivity)
      rw [Nat.cast_succ, pow_succ]
      calc
        _ ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith only [hprod]
        _ ≤ 2 * (4 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
    · have hSmall : k = 0 ∨ k = 1 := by omega
      rcases hSmall with h | h <;> subst k <;> norm_num

private theorem bandIndex_mul_le_sqrt {beta : ℝ} (positive : 0 < beta) (atMostOne : beta ≤ 1) :
    (((bandIndex beta : ℕ) : ℝ) + 1) * beta ≤ 2 * Real.sqrt beta := by
  let k := bandIndex beta
  have hBeta : beta ≤ 1 / (2 : ℝ) ^ k := by
    simpa only [one_div, dyadic_eq_inv_pow] using bandIndex_upper positive atMostOne
  have hProd := (le_div_iff₀ (pow_pos (show 0 < (2 : ℝ) by norm_num) k)).mp hBeta
  have hSquare : ((k : ℝ) + 1) ^ 2 * beta ≤ 4 := by
    calc
      _ ≤ (4 * (2 : ℝ) ^ k) * beta := mul_le_mul_of_nonneg_right (nat_index_sq_le_pow k) positive.le
      _ = 4 * (beta * (2 : ℝ) ^ k) := by ring
      _ ≤ 4 := by simpa using mul_le_mul_of_nonneg_left hProd (show 0 ≤ (4 : ℝ) by norm_num)
  have hh := mul_le_mul_of_nonneg_right hSquare positive.le
  have hFinal : ((((k : ℝ) + 1) * beta) ^ 2) ≤ (2 * Real.sqrt beta) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt positive.le]
    nlinarith only [hh]
  simpa only [abs_of_nonneg (show 0 ≤ ((k : ℝ) + 1) * beta by positivity),
    abs_of_nonneg (show 0 ≤ 2 * Real.sqrt beta by positivity)] using sq_le_sq.mp hFinal

/-- A fourth-power upper bound on the entry cap controls the dyadic error
linearly in the fourth-root parameter. -/
theorem dyadic_error_le_of_fourth_power {beta δ B offset p : ℝ}
    (hBeta : 0 < beta) (hDelta : 0 < δ) (hDeltaOne : δ ≤ 1) (hTiny : beta ≤ δ ^ 4)
    (hB : 0 ≤ B) (hBUpper : B ≤ 200) (hOffsetUpper : offset ≤ 1)
    (hP : 0 ≤ p) (hPUpper : p ≤ 2) :
    2 * Real.sqrt (rowColumnCap * beta *
      (B * ((bandIndex beta : ℝ) + 1) + offset + 5 * rowColumnCap * beta ^ 2 / beta + 5 * p * beta ^ 2)) ≤
        (10 : ℝ) ^ 38 * δ := by
  let k := bandIndex beta
  let C := rowColumnCap
  have hC : 0 ≤ C := by dsimp only [C, rowColumnCap]; positivity
  have hBetaOne : beta ≤ 1 := hTiny.trans (pow_le_one₀ hDelta.le hDeltaOne)
  have hSqrt : Real.sqrt beta ≤ δ ^ 2 := by
    have h := Real.sqrt_le_sqrt hTiny
    rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    exact h
  have hBetaSq : beta ^ 2 ≤ beta := by nlinarith only [mul_nonneg hBeta.le (sub_nonneg.mpr hBetaOne)]
  have hBetaCube : beta ^ 3 ≤ beta := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) hBetaOne).trans hBetaSq
  have hBetaSqrt : beta ≤ Real.sqrt beta := by
    have h : beta ^ 2 ≤ (Real.sqrt beta) ^ 2 := by rwa [Real.sq_sqrt hBeta.le]
    simpa only [abs_of_nonneg hBeta.le, abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp h
  have hIndex := bandIndex_mul_le_sqrt hBeta hBetaOne
  have hIndexTerm : B * (((k : ℝ) + 1) * beta) ≤ 400 * Real.sqrt beta := by
    refine (mul_le_mul_of_nonneg_left hIndex hB).trans ?_
    have hh := mul_le_mul_of_nonneg_right hBUpper (show 0 ≤ 2 * Real.sqrt beta by positivity)
    linarith only [hh]
  have hOffsetTerm : offset * beta ≤ Real.sqrt beta := by
    have h : offset * beta ≤ beta := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOffsetUpper hBeta.le
    exact h.trans hBetaSqrt
  have hVarianceTerm : 5 * C * beta ^ 2 ≤ 5 * C * Real.sqrt beta :=
    mul_le_mul_of_nonneg_left (hBetaSq.trans hBetaSqrt) (by positivity)
  have hParameterTerm : 5 * p * beta ^ 3 ≤ 10 * Real.sqrt beta := by
    refine (mul_le_mul_of_nonneg_left (hBetaCube.trans hBetaSqrt) (show 0 ≤ 5 * p by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hPUpper (Real.sqrt_nonneg beta)
    linarith only [hh]
  let height := B * ((k : ℝ) + 1) + offset + 5 * C * beta ^ 2 / beta + 5 * p * beta ^ 2
  have hHeight : beta * height ≤ (411 + 5 * C) * Real.sqrt beta := by
    have hExpand : beta * height = B * (((k : ℝ) + 1) * beta) + offset * beta +
        5 * C * beta ^ 2 + 5 * p * beta ^ 3 := by
      dsimp only [height]
      field_simp [hBeta.ne']
    rw [hExpand]
    linarith only [hIndexTerm, hOffsetTerm, hVarianceTerm, hParameterTerm]
  let multiplier : ℝ := (10 : ℝ) ^ 38 / 2
  have hMult : 0 ≤ multiplier := by dsimp only [multiplier]; positivity
  have hConstant : C * (411 + 5 * C) ≤ multiplier ^ 2 := by
    norm_num [C, rowColumnCap, multiplier]
  have hRadicand : C * beta * height ≤ (multiplier * δ) ^ 2 := by
    calc
      _ = C * (beta * height) := by ring
      _ ≤ C * ((411 + 5 * C) * Real.sqrt beta) := mul_le_mul_of_nonneg_left hHeight hC
      _ = (C * (411 + 5 * C)) * Real.sqrt beta := by ring
      _ ≤ (C * (411 + 5 * C)) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hSqrt (by positivity)
      _ ≤ multiplier ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hConstant (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  change 2 * Real.sqrt (C * beta * height) ≤ _
  calc
    _ ≤ 2 * Real.sqrt ((multiplier * δ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRadicand) (by norm_num)
    _ = (10 : ℝ) ^ 38 * δ := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hMult hDelta.le)]
      dsimp only [multiplier]
      ring

/-- At the manuscript's degree and codegree scales, the finite dyadic error
is at most its stated e₀. -/
theorem dyadic_error_le_paperError {D B offset p : ℝ} (hD : 0 < D) (large : paperMu⁻¹ ≤ D)
    (hB : 0 ≤ B) (hBUpper : B ≤ 200) (hOffsetUpper : offset ≤ 1)
    (hP : 0 ≤ p) (hPUpper : p ≤ 2) :
    let beta := entryCap paperMu D
    2 * Real.sqrt (rowColumnCap * beta *
      (B * ((bandIndex beta : ℝ) + 1) + offset + 5 * rowColumnCap * beta ^ 2 / beta + 5 * p * beta ^ 2)) ≤
        paperError := by
  refine (dyadic_error_le_of_fourth_power (paperEntry_positive hD) (decimalSmall_pos _)
    (decimalSmall_le_one _) (entryCap_le_small_power hD large) hB hBUpper hOffsetUpper hP hPUpper).trans ?_
  change (10 : ℝ) ^ 38 * decimalSmall (100007012 + 38) ≤ decimalSmall 100007002
  rw [decimal_shift]
  exact decimalSmall_antitone (by decide)

/-- Any positive target-degree tolerance is attained by decreasing the
allowed graph codegree fraction and increasing the degree threshold. -/
theorem exists_concentration_scales (error muMax : ℝ) (hError : 0 < error) (hMuMax : 0 < muMax) :
    ∃ mu D₀ : ℝ, 0 < mu ∧ mu ≤ muMax ∧ 1 ≤ D₀ ∧
      ∀ D ≥ D₀, let beta := entryCap mu D
        0 < beta ∧ beta ≤ 1 / 4 ∧
        ∀ p : ℝ, 0 ≤ p → p ≤ 2 →
          2 * Real.sqrt (rowColumnCap * beta *
            (200 * ((bandIndex beta : ℝ) + 1) + 1 + 5 * rowColumnCap * beta ^ 2 / beta + 5 * p * beta ^ 2)) ≤
            error := by
  let C : ℝ := (10 : ℝ) ^ 25
  let δ := min (1 / 2 : ℝ) (error / (10 : ℝ) ^ 38)
  let mu := min muMax (δ ^ 4 / (2 * C))
  let D₀ := max 1 (mu⁻¹)
  have hC : 0 < C := by unfold C; positivity
  have hDelta : 0 < δ := lt_min (by norm_num) (div_pos hError (by positivity))
  have hDeltaHalf : δ ≤ 1 / 2 := min_le_left _ _
  have hMu : 0 < mu := lt_min hMuMax (div_pos (pow_pos hDelta _) (by positivity))
  refine ⟨mu, D₀, hMu, min_le_left _ _, le_max_left _ _, ?_⟩
  intro D hD₀
  let beta := entryCap mu D
  have hD : 0 < D := (show (0 : ℝ) < 1 by norm_num).trans_le ((le_max_left _ _).trans hD₀)
  have hInv : 1 / D ≤ mu := by
    apply (div_le_iff₀ hD).mpr
    have hu : mu⁻¹ ≤ D := (le_max_right _ _).trans hD₀
    have he : mu * mu⁻¹ = 1 := mul_inv_cancel₀ hMu.ne'
    rw [← he]
    exact mul_le_mul_of_nonneg_left hu hMu.le
  have hBeta : 0 < beta := by
    change 0 < C * (mu + 1 / D)
    positivity
  have hTiny : beta ≤ δ ^ 4 := by
    have hMuBound : mu ≤ δ ^ 4 / (2 * C) := min_le_right _ _
    have hMul := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hMuBound
    change C * (mu + 1 / D) ≤ _
    have hSum : mu + 1 / D ≤ mu + mu := by linarith only [hInv]
    calc
      _ ≤ C * (mu + mu) := mul_le_mul_of_nonneg_left hSum hC.le
      _ = mu * (2 * C) := by ring
      _ ≤ _ := hMul
  have hSmall : beta ≤ 1 / 4 := hTiny.trans ((pow_le_pow_left₀ hDelta.le hDeltaHalf 4).trans (by norm_num))
  refine ⟨hBeta, hSmall, ?_⟩
  intro p hp hp₂
  refine (dyadic_error_le_of_fourth_power hBeta hDelta (hDeltaHalf.trans (by norm_num)) hTiny
    (by norm_num) le_rfl le_rfl hp hp₂).trans ?_
  have hδ : δ ≤ error / (10 : ℝ) ^ 38 := min_le_right _ _
  simpa only [mul_comm ((10 : ℝ) ^ 38) δ] using
    (le_div_iff₀ (show 0 < (10 : ℝ) ^ 38 by positivity)).mp hδ

/-- A rate of 200 verifies the dyadic normalization using only the real exponential. -/
theorem paper_rate_certificate {beta : ℝ} (hBeta : 0 < beta) (hSmall : beta ≤ 1 / 4) :
    16 * (2 * rowColumnCap + 3) ≤ Real.exp ((bandIndex beta : ℝ) * (200 - 4)) := by
  have hk : (2 : ℝ) ≤ (bandIndex beta : ℝ) := by exact_mod_cast two_le_bandIndex hBeta hSmall
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ 150 := by norm_num [rowColumnCap]
    _ ≤ Real.exp 1 ^ 150 := pow_le_pow_left₀ (by norm_num) hTwo _
    _ = Real.exp 150 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hk])

theorem paper_offset_certificate : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]

end
end WeakTotalColoring.CandidateGeometry
