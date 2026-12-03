import WeakTotalColoringMathlib.DegreeScales
import WeakTotalColoringMathlib.RainbowCutTests

namespace WeakTotalColoring.Rainbow.CutSampling

noncomputable section

/-- A dyadic approximation from below to the cube root of the degree. -/
def rootScale (D : Nat) : Nat := 2 ^ (Nat.log2 D / 3)

/-- An integral realization of the cut's order-D^(2/3) deviation scale. -/
def cutDeviation (D : Nat) : ℝ := (rootScale D : ℝ) ^ 2

theorem rootScale_positive (D : Nat) : 0 < rootScale D := by
  unfold rootScale
  positivity

theorem rootScale_cube_band {D : Nat} (hD : 0 < D) :
    rootScale D ^ 3 ≤ D ∧ D < 8 * rootScale D ^ 3 := by
  let m := Nat.log2 D
  let j := m / 3
  have lo : 2 ^ m ≤ D := Nat.le_of_not_gt (fun contradict =>
    Nat.lt_irrefl _ ((Nat.log2_lt hD.ne').mpr contradict))
  have hi : D < 2 ^ (m + 1) := (Nat.log2_lt hD.ne').mp (Nat.lt_succ_self _)
  change (2 ^ j) ^ 3 ≤ D ∧ D < 8 * (2 ^ j) ^ 3
  rw [← pow_mul]
  refine ⟨(Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : j * 3 ≤ m)).trans lo, ?_⟩
  have upper : 2 ^ (m + 1) ≤ 2 ^ (j * 3 + 3) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : m + 1 ≤ j * 3 + 3)
  exact hi.trans_le (upper.trans_eq (by rw [pow_add, Nat.mul_comm]; rfl))

theorem cutDeviation_positive (D : Nat) : 0 < cutDeviation D := by
  have h : (0 : ℝ) < (rootScale D : ℝ) := by exact_mod_cast rootScale_positive D
  unfold cutDeviation
  positivity

theorem cutDeviation_le_degree {D : Nat} (positive : 0 < D) : cutDeviation D ≤ (D : ℝ) := by
  have h : (1 : ℝ) ≤ (rootScale D : ℝ) := by exact_mod_cast rootScale_positive D
  have cube : (rootScale D : ℝ) ^ 3 ≤ (D : ℝ) := by exact_mod_cast (rootScale_cube_band positive).1
  exact (pow_le_pow_right₀ h (by decide : (2 : Nat) ≤ 3)).trans cube

/-- The dyadic deviation is smaller than any fixed inverse-polylog
fraction of the degree, with an arbitrary prescribed multiplier. -/
theorem eventually_cutDeviation_small (C : ℝ) (nonneg : 0 ≤ C) (r : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      C * ((Nat.log2 D : ℝ) + 1) ^ r * cutDeviation D ≤ (D : ℝ) := by
  obtain ⟨D₀, positive, eventual⟩ := eventually_log2_succ_pow_le_degree (8 * C ^ 3) (by positivity) (r * 3)
  refine ⟨D₀, positive, fun D hD => ?_⟩
  have posD := positive.trans_le hD
  have upper : (D : ℝ) ≤ 8 * (rootScale D : ℝ) ^ 3 := by exact_mod_cast (rootScale_cube_band posD).2.le
  have lower : (rootScale D : ℝ) ^ 3 ≤ (D : ℝ) := by exact_mod_cast (rootScale_cube_band posD).1
  have cube : (C * ((Nat.log2 D : ℝ) + 1) ^ r) ^ 3 ≤ (rootScale D : ℝ) ^ 3 := by
    have h := (eventual D hD).trans upper
    rw [pow_mul] at h
    rw [mul_pow]
    linarith only [h]
  have multiplier := le_of_pow_le_pow_left₀ (by decide : (3 : Nat) ≠ 0)
    (Nat.cast_nonneg (rootScale D)) cube
  calc
    _ ≤ (rootScale D : ℝ) * (rootScale D : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right multiplier (sq_nonneg _)
    _ = (rootScale D : ℝ) ^ 3 := by ring
    _ ≤ _ := lower

private theorem exponent_lower {D : Nat} (hD : 0 < D) :
    (rootScale D : ℝ) / 336 ≤ (cutDeviation D) ^ 2 / (2 * (9 * ((D + 1 : Nat) : ℝ) + 3 * cutDeviation D)) := by
  have degree : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have rootNonneg : (0 : ℝ) ≤ (rootScale D : ℝ) := by positivity
  have upper : (D : ℝ) ≤ 8 * (rootScale D : ℝ) ^ 3 := by exact_mod_cast (rootScale_cube_band hD).2.le
  have devLe := cutDeviation_le_degree hD
  have devPos := cutDeviation_positive D
  let den := 2 * (9 * ((D + 1 : Nat) : ℝ) + 3 * cutDeviation D)
  have denPos : 0 < den := by dsimp [den]; positivity
  have denLe : den ≤ 42 * (D : ℝ) := by
    dsimp [den]
    push_cast
    linarith only [degree, devLe]
  change (rootScale D : ℝ) / 336 ≤ (cutDeviation D) ^ 2 / den
  apply (le_div_iff₀ denPos).mpr
  calc
    _ ≤ (rootScale D : ℝ) / 336 * (42 * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left denLe (by positivity)
    _ ≤ (rootScale D : ℝ) / 336 * (42 * (8 * (rootScale D : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper (by norm_num)) (by positivity)
    _ = _ := by unfold cutDeviation; ring

theorem eventually_cut_rate (power : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, rate (D + 1) (cutDeviation D) ≤ 1 / (D : ℝ) ^ power := by
  let C := (336 : ℝ) * (power : ℝ)
  obtain ⟨D₀, positive, eventual⟩ := eventually_log2_succ_pow_le_degree (8 * C ^ 3) (by
    dsimp [C]
    positivity) 3
  refine ⟨D₀, positive, fun D hD => ?_⟩
  have posD := positive.trans_le hD
  have upper : (D : ℝ) ≤ 8 * (rootScale D : ℝ) ^ 3 := by exact_mod_cast (rootScale_cube_band posD).2.le
  have compare : (C * ((Nat.log2 D : ℝ) + 1)) ^ 3 ≤ (rootScale D : ℝ) ^ 3 := by
    rw [mul_pow]
    linarith only [(eventual D hD).trans upper]
  have step := le_of_pow_le_pow_left₀ (by decide : (3 : Nat) ≠ 0) (Nat.cast_nonneg (rootScale D)) compare
  have lower : (power : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ (rootScale D : ℝ) / 336 := by
    dsimp [C] at step
    linarith only [step]
  have bound := exp_neg_le_inverse_power_of_degree posD power (lower.trans (exponent_lower posD))
  simpa [rate, neg_div] using bound

universe u v w

/-- A single union bound covers the tests on at most D+1 rows and
columns, even if the original block has up to 2D possible head symbols. -/
theorem eventually_cut_union_bound_wide_heads :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {Row : Type u} {Color : Type v} {V : Type w} (shape : Shape Row Color) (heads : List V),
        shape.rows.length ≤ D + 1 → shape.colors.length ≤ D + 1 → heads.length ≤ 2 * D →
        ((tests shape heads).length : ℝ) * (2 * rate (D + 1) (cutDeviation D)) < 1 := by
  obtain ⟨D₁, positive, bound⟩ := eventually_cut_rate 5
  refine ⟨max D₁ 8, positive.trans_le (Nat.le_max_left ..), ?_⟩
  intro D hD Row Color V shape heads rows colors headLength
  have hsmall : 8 ≤ D := (Nat.le_max_right ..).trans hD
  have hD₁ : D₁ ≤ D := (Nat.le_max_left ..).trans hD
  have hReal : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsmall
  have hpos : (0 : ℝ) < (D : ℝ) := by linarith
  have cap (n : Nat) (hn : n ≤ D + 1) : (n : ℝ) ≤ 2 * (D : ℝ) := by
    have h₂ : (n : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hn
    linarith only [h₂, hReal]
  have r := cap _ rows
  have c := cap _ colors
  have h : (heads.length : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast headLength
  have count : ((tests shape heads).length : ℝ) ≤ 32 * (D : ℝ) ^ 2 := by
    have rSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) shape.rows.length) r 2
    have cSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) shape.colors.length) c 2
    have dSq : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    rw [tests_length]
    push_cast
    nlinarith only [r, c, h, rSq, cSq, hReal, dSq]
  have ratePos : 0 ≤ rate (D + 1) (cutDeviation D) := Real.exp_nonneg _
  have quo : 64 / (D : ℝ) ^ 3 < 1 := by
    have hc : (8 : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hReal _
    exact (div_lt_iff₀ (by positivity)).mpr (by norm_num at hc ⊢; linarith)
  calc
    _ ≤ (32 * (D : ℝ) ^ 2) * (2 * (1 / (D : ℝ) ^ 5)) := by
      apply mul_le_mul count _ (mul_nonneg (by norm_num) ratePos) (by positivity)
      exact mul_le_mul_of_nonneg_left (bound D hD₁) (by norm_num)
    _ = 64 / (D : ℝ) ^ 3 := by field_simp; norm_num
    _ < _ := quo

theorem eventually_cut_union_bound :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {Row : Type u} {Color : Type v} {V : Type w} (shape : Shape Row Color) (heads : List V),
        shape.rows.length ≤ D + 1 → shape.colors.length ≤ D + 1 → heads.length ≤ D + 1 →
        ((tests shape heads).length : ℝ) * (2 * rate (D + 1) (cutDeviation D)) < 1 := by
  obtain ⟨cutoff,positive,tested⟩ := eventually_cut_union_bound_wide_heads
  refine ⟨cutoff,positive,?_⟩
  intro D large Row Color V shape heads rows colors headCount
  exact tested D large shape heads rows colors (headCount.trans (by omega))

end
end WeakTotalColoring.Rainbow.CutSampling
