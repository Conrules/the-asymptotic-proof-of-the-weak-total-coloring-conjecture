import WeakTotalColoringMathlib.NibbleBinaryPlan

namespace WeakTotalColoring.Rainbow.Layered

open Talagrand.NibbleConcentration
noncomputable section

private theorem thinningRate {d γ P L : ℝ} (d0 : 0 < d) (g0 : 0 < γ) (g1 : γ ≤ 1)
    (P0 : 0 < P) (L0 : 0 < L) (gamma : γ = 1/(400*P))
    (large : 6000000000*P^2*L ≤ d) :
    80*L ≤ (γ*d/4)^2/(2*(12*d+3*(γ*d/4))) := by
  have enough : 80*L ≤ γ^2*d/416 := by
    rw [gamma, div_pow, one_pow, div_mul_eq_mul_div, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have pos : 0 ≤ P^2*L := by positivity
    nlinarith only [large, pos]
  have zPos : 0 < γ*d/4 := by positivity
  have zMax : γ*d/4 ≤ d/4 := by
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right g1 d0.le).trans_eq (one_mul _)) (by norm_num)
  have denom : 2*(12*d+3*(γ*d/4)) ≤ 26*d := by linarith only [zMax, d0]
  calc
    _ ≤ γ^2*d/416 := enough
    _ = (γ*d/4)^2/(26*d) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) denom

/-- Independent thinning tests for a cubic number of slots at the
original scale have vanishing total failure at the sampled scale. -/
theorem eventually_working_sparsification (r : Nat) :
    ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ D : Nat, D ≤ 2^16*d^16 →
      let γ := (binaryGamma r d : ℝ)
      let V := 12*(d : ℝ)
      let z := γ*(d : ℝ)/4
      (4*(D : ℝ)^3)*(2*Real.exp (-(z^2)/(2*(V+3*z)))) < 1 := by
  obtain ⟨d₀, d₀Pos, threshold⟩ := eventually_binary_precision_power r 2 1 6000000000 (by norm_num)
  refine ⟨max d₀ 4, d₀Pos.trans_le (Nat.le_max_left _ _), ?_⟩
  intro d hd D ambient
  have big : d₀ ≤ d := (Nat.le_max_left _ _).trans hd
  have four : 4 ≤ d := (Nat.le_max_right _ _).trans hd
  have d0 := d₀Pos.trans_le big
  have dR0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d0
  have dR4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast four
  let P := (binaryPrecision r d : ℝ)
  let L := (binaryScale d : ℝ)
  let γ := (binaryGamma r d : ℝ)
  let V := 12*(d : ℝ)
  let z := γ*(d : ℝ)/4
  have P0 : 0 < P := Nat.cast_pos.mpr (binaryPrecision_pos r d)
  have L0 : 0 < L := Nat.cast_pos.mpr (binaryScale_pos d)
  have gEq : γ = 1/(400*P) := by push_cast [γ, binaryGamma]; rfl
  obtain ⟨g0, g1⟩ := binary_gamma_bounds r d
  have rate := thinningRate dR0 g0 g1 P0 L0 gEq (by simpa only [pow_one] using threshold d big)
  have expBound := exp_neg_le_inverse_power_of_degree d0 80 (by
    simpa only [L, binaryScale, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using rate)
  have Dhi : (D : ℝ) ≤ (2 : ℝ)^16*(d : ℝ)^16 := by exact_mod_cast ambient
  have factor := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) Dhi 3
  change (4*(D : ℝ)^3)*(2*Real.exp (-(z^2)/(2*(V+3*z)))) < 1
  rw [neg_div]
  calc
    _ ≤ (4*((2 : ℝ)^16*(d : ℝ)^16)^3)*(2*(1/(d : ℝ)^80)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left factor (by norm_num))
        (mul_le_mul_of_nonneg_left expBound (by norm_num))
        (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (by positivity)
    _ = (8*(2 : ℝ)^48)/(d : ℝ)^32 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show (80 : Nat) = 48+32 by decide, pow_add (d : ℝ)]
      field_simp
      ring
    _ < _ := by
      apply (div_lt_iff₀ (pow_pos dR0 _)).mpr
      have growth := pow_le_pow_left₀ (by norm_num) dR4 32
      norm_num at growth ⊢
      linarith only [growth]

end
end WeakTotalColoring.Rainbow.Layered
