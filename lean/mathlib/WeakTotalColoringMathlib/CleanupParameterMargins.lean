import WeakTotalColoringMathlib.CleanupMeanRates
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.CleanupSampling

noncomputable section

/-- One may choose the fixed sampled degree as large as needed and then
choose a positive common-neighbor cutoff. The choice controls the scalar
parts of both row means before the term that vanishes as D grows. -/
theorem exists_cleanup_parameter_margins {A F b baseRate γ δ : ℝ}
    (A0 : 0 ≤ A) (F0 : 0 ≤ F) (b0 : 0 ≤ b)
    (baseRate0 : 0 < baseRate) (γ0 : 0 < γ) (δ0 : 0 < δ)
    (k dMin : Nat) :
    ∃ d : Nat, 0 < d ∧ dMin ≤ d ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      let U : ℝ := (d : ℝ) / baseRate
      A * Real.exp (-(γ ^ 2 * (d : ℝ) / 100)) ≤ δ / 4 ∧
      F * U * ((k : ℝ) * Real.exp (-(γ ^ 2 * (d : ℝ) / 100)) + Real.exp (-(d : ℝ)) +
        (k : ℝ) * (θ * U) * (b * U) + (θ * U) * (b * U) + (θ * U) * (b * U) ^ 2 +
        ((k * (k - 1) / 2 : Nat) : ℝ) * ((θ * U) ^ 2 / 2)) ≤ δ / 2 := by
  let α := min (γ ^ 2 / 100) (1 : ℝ)
  have α0 : 0 < α := lt_min (by positivity) (by norm_num)
  obtain ⟨cutoff, cutoff0, rate⟩ := eventually_log2_succ_pow_le_degree (2 / α) (by positivity) 1
  let B := A + F * ((k : ℝ) + 1) / baseRate
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨Z, Zlarge⟩ := exists_nat_gt (4 * B / δ)
  let d := max cutoff (max dMin Z)
  have d0 : 0 < d := Nat.lt_of_lt_of_le cutoff0 (Nat.le_max_left _ _)
  have d0R : 0 < (d : ℝ) := by exact_mod_cast d0
  have d1R : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d0
  have enough : dMin ≤ d := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  let U := (d : ℝ) / baseRate
  have U0 : 0 < U := div_pos d0R baseRate0
  have enoughRate : (2 : ℝ) * ((Nat.log2 d : ℝ) + 1) ≤ α * (d : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (rate d (Nat.le_max_left _ _)) α0.le
    rwa [pow_one, ← mul_assoc, mul_comm α (2 / α), div_mul_cancel₀ _ α0.ne'] at h
  have eSmall := exp_neg_le_inverse_power_of_degree d0 2 enoughRate
  have upper1 : Real.exp (-(γ ^ 2 * (d : ℝ) / 100)) ≤ Real.exp (-(α * (d : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (min_le_left (γ ^ 2 / 100) (1 : ℝ)) d0R.le
    linarith only [this]
  have upper2 : Real.exp (-(d : ℝ)) ≤ Real.exp (-(α * (d : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right (γ ^ 2 / 100) (1 : ℝ)) d0R.le
    linarith only [h]
  have belowBudget : (B * (d : ℝ)) * Real.exp (-(α * (d : ℝ))) ≤ δ / 4 := by
    have big : 4 * B / δ ≤ (d : ℝ) :=
      Zlarge.le.trans (by exact_mod_cast ((Nat.le_max_right dMin Z).trans (Nat.le_max_right cutoff _)))
    calc
      _ ≤ (B * (d : ℝ)) * (1 / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left eSmall (by positivity)
      _ = B / (d : ℝ) := by field_simp
      _ ≤ _ := (div_le_iff₀ d0R).mpr (by linarith [(div_le_iff₀ δ0).mp big])
  have low : A * Real.exp (-(γ ^ 2 * (d : ℝ) / 100)) ≤ δ / 4 := by
    have hBA : A ≤ B := by
      dsimp [B]
      linarith [show 0 ≤ F * ((k : ℝ) + 1) / baseRate by positivity]
    calc
      _ ≤ A * Real.exp (-(α * (d : ℝ))) := mul_le_mul_of_nonneg_left upper1 A0
      _ ≤ (B * (d : ℝ)) * Real.exp (-(α * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right (hBA.trans (le_mul_of_one_le_right B0 d1R)) (Real.exp_pos _).le
      _ ≤ _ := belowBudget
  have highTail : F * U * ((k : ℝ) * Real.exp (-(γ ^ 2 * (d : ℝ) / 100)) +
      Real.exp (-(d : ℝ))) ≤ δ / 4 := by
    have coefficient : F * U * ((k : ℝ) + 1) ≤ B * (d : ℝ) := by
      have eq : F * U * ((k : ℝ) + 1) = (F * ((k : ℝ) + 1) / baseRate) * (d : ℝ) := by
        dsimp [U]
        ring
      rw [eq]
      exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) d0R.le
    calc
      _ ≤ F * U * ((k : ℝ) * Real.exp (-(α * (d : ℝ))) +
          Real.exp (-(α * (d : ℝ)))) := by gcongr
      _ = (F * U * ((k : ℝ) + 1)) * Real.exp (-(α * (d : ℝ))) := by ring
      _ ≤ (B * (d : ℝ)) * Real.exp (-(α * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right coefficient (Real.exp_pos _).le
      _ ≤ _ := belowBudget
  let pairs : ℝ := ((k * (k - 1) / 2 : Nat) : ℝ)
  let P := ((k : ℝ) + 1) * U * (b * U) + U * (b * U) ^ 2 + pairs * U ^ 2 / 2
  have P0 : 0 ≤ P := by dsimp [P, pairs]; positivity
  let θ := min (1 : ℝ) ((δ / 4) / (F * U * P + 1))
  have positiveDenom : 0 < F * U * P + 1 := by positivity
  have θ0 : 0 < θ := lt_min zero_lt_one (div_pos (by positivity) positiveDenom)
  have θ1 : θ ≤ 1 := min_le_left _ _
  have rate2 : θ ^ 2 ≤ θ := by
    nlinarith only [mul_nonneg θ0.le (sub_nonneg.mpr θ1)]
  have polynomial :
      (k : ℝ) * (θ * U) * (b * U) + (θ * U) * (b * U) + (θ * U) * (b * U) ^ 2 +
        pairs * ((θ * U) ^ 2 / 2) ≤ θ * P := by
    have h := mul_le_mul_of_nonneg_right rate2 (show 0 ≤ pairs * U ^ 2 / 2 by dsimp [pairs]; positivity)
    dsimp [P]
    linarith only [h]
  have highCodegree :
      F * U * ((k : ℝ) * (θ * U) * (b * U) + (θ * U) * (b * U) + (θ * U) * (b * U) ^ 2 +
        pairs * ((θ * U) ^ 2 / 2)) ≤ δ / 4 := by
    calc
      _ ≤ F * U * (θ * P) := mul_le_mul_of_nonneg_left polynomial (by positivity)
      _ = (F * U * P) * θ := by ring
      _ ≤ (F * U * P + 1) * θ := mul_le_mul_of_nonneg_right (by linarith) θ0.le
      _ ≤ (F * U * P + 1) * ((δ / 4) / (F * U * P + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) positiveDenom.le
      _ = δ / 4 := by field_simp
  refine ⟨d, d0, enough, θ, θ0, θ1, low, ?_⟩
  change F * U * ((k : ℝ) * Real.exp (-(γ ^ 2 * (d : ℝ) / 100)) + Real.exp (-(d : ℝ)) +
    (k : ℝ) * (θ * U) * (b * U) + (θ * U) * (b * U) + (θ * U) * (b * U) ^ 2 +
    pairs * ((θ * U) ^ 2 / 2)) ≤ δ / 2
  linarith only [highTail, highCodegree]

end
end WeakTotalColoring.CleanupSampling
