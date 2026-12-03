import WeakTotalColoringMathlib.NibbleScheduleScales
import WeakTotalColoringMathlib.NibbleBinaryParameters

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

/-- The fixed-radius one-round estimates tolerate a polylogarithmic
increase in the count scale and decrease in the deviation scale. -/
theorem eventually_round_failure_with_polylog (k ℓ exponent j : Nat) {B T C : ℝ}
    (B0 : 0 < B) (T0 : 0 < T) (C0 : 0 < C) :
    ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ {h γ ε w : ℝ} {cap : Nat},
      0 < h → 0 ≤ w →
      localCountBound k h w ≤ B*(binaryScale d : ℝ)^j*(d : ℝ) →
      (T/(binaryScale d : ℝ)^j)*(d : ℝ) ≤ oneRoundTolerance k h γ ε w →
      (cap : ℝ) ≤ C*(d : ℝ) →
      let Q := (binaryScale d)^2
      let θ : ℝ := 1/(d : ℝ)^(exponent+2)
      4 ≤ Q ∧ ℓ ≤ Q ∧
      localCountBound k h w*(cap : ℝ)^2*((k : ℝ)+1)*Real.exp (-(Q : ℝ)/4) ≤ θ ∧
      1000 * Real.sqrt ((localWitnessBound k Q : ℝ)*localCountBound k h w) +
        2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k h w <
          oneRoundTolerance k h γ ε w ∧
      localFailureBound k Q h γ ε w θ ≤ 1/(d : ℝ)^exponent := by
  let W := (800 : ℝ)*((k : ℝ)+1)^3
  let F₁ := 4000^2*W*B/T^2
  let F₂ := 8000*W/T
  let F₃ := 4000*B/T
  let F₄ := 10000*W*B*((exponent+1 : Nat) : ℝ)/T^2
  let F₅ := B*C^2*((k : ℝ)+1)
  have W0 : 0 < W := by dsimp [W]; positivity
  have f₁ : 0 ≤ F₁ := by dsimp [F₁]; positivity
  have f₂ : 0 ≤ F₂ := by dsimp [F₂]; positivity
  have f₃ : 0 ≤ F₃ := by dsimp [F₃]; positivity
  have f₄ : 0 ≤ F₄ := by dsimp [F₄]; positivity
  have f₅ : 0 ≤ F₅ := by dsimp [F₅]; positivity
  obtain ⟨P, P0, growth⟩ := eventually_log2_succ_pow_le_degree (F₁+F₂+F₃+F₄+F₅)
    (by positivity) (7+3*j)
  let N := ℓ+4*(exponent+6)+4
  refine ⟨max P (max 200 (2^N)), P0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro d big h γ ε w cap h0 w0 countLe tol capU
  have dP : P ≤ d := (Nat.le_max_left _ _).trans big
  have d0 : 0 < d := P0.trans_le dP
  have dR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d0
  have dR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d0
  have d200 : (200 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.le_max_left 200 (2^N)).trans ((Nat.le_max_right P _).trans big)
  have Nlog := degree_log_cutoff (((Nat.le_max_right 200 (2^N)).trans (Nat.le_max_right P _)).trans big)
  let L := (binaryScale d : ℝ)
  let A := L^j
  let Q := (binaryScale d)^2
  let θ : ℝ := 1/(d : ℝ)^(exponent+2)
  have L1 : 1 ≤ L := by
    change (1 : ℝ) ≤ (binaryScale d : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (binaryScale_pos d)
  have L0 : 0 < L := by linarith only [L1]
  have A1 : 1 ≤ A := one_le_pow₀ L1
  have A0 : 0 < A := by linarith only [A1]
  have hGrowth : (F₁+F₂+F₃+F₄+F₅)*(L^7*A^3) ≤ (d : ℝ) := by
    rw [show L^7*A^3 = L^(7+3*j) by rw [pow_add]; dsimp [A]; rw [← pow_mul]; congr 2; omega]
    simpa only [L, binaryScale, Nat.cast_add, Nat.cast_one] using growth d dP
  have grow {F : ℝ} (F0 : 0 ≤ F) (Fsum : F ≤ F₁+F₂+F₃+F₄+F₅)
      {a b : Nat} (al : a ≤ 7) (bl : b ≤ 3) : F*(L^a*A^b) ≤ (d : ℝ) := by
    apply (mul_le_mul Fsum _ (by positivity) (by positivity)).trans hGrowth
    exact mul_le_mul (pow_le_pow_right₀ L1 al) (pow_le_pow_right₀ A1 bl) (by positivity) (by positivity)
  have rootGoal : (4000 : ℝ)^2*W*(B*A)*L^6 ≤ (T/A)^2*(d : ℝ) := by
    have src := grow f₁ (by linarith only [f₂, f₃, f₄, f₅]) (a := 6) (b := 3) (by decide) le_rfl
    have src' := divided_scale (show 0 < T^2 by positivity) (c := 4000^2*W*B) (L := L^6*A^3) (j := 1)
      (by simpa only [F₁, pow_one] using src)
    rw [div_pow, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [src']
  have witGoal : 8000*W*L^6 ≤ (T/A)*(d : ℝ) := by
    have src := grow f₂ (by linarith only [f₁, f₃, f₄, f₅]) (a := 6) (b := 1) (by decide) (by decide)
    have scaled := divided_scale T0 (c := 8000*W) (L := L^6*A) (j := 1)
      (by simpa only [F₂, pow_one] using src)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ A0).mpr (by nlinarith only [scaled])
  have tolGoal : 4000*(B*A) ≤ (T/A)*(d : ℝ) := by
    have src := grow f₃ (by linarith only [f₁, f₂, f₄, f₅]) (a := 0) (b := 2) (by decide) (by decide)
    have scaled := divided_scale T0 (c := 4000*B) (L := A^2) (j := 1)
      (by simpa only [F₃, pow_zero, one_mul, pow_one] using src)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ A0).mpr (by nlinarith only [scaled])
  have count0 : 0 < localCountBound k h w := by unfold localCountBound; positivity
  have witness0 : 0 < (localWitnessBound k Q : ℝ) := by unfold localWitnessBound; positivity
  have witLe : (localWitnessBound k Q : ℝ) ≤ W*L^6 := by
    simpa only [Q, binaryScale, W, L, Nat.cast_add, Nat.cast_one] using witness_bound_binary_log k d
  have cutoff : 4*(exponent+6) ≤ Nat.log2 d+1 := by dsimp [N] at Nlog; omega
  have cutoff2 : 2 ≤ binaryScale d := by unfold binaryScale; dsimp [N] at Nlog; omega
  have mixed : ℓ ≤ binaryScale d := by unfold binaryScale; dsimp [N] at Nlog; omega
  refine ⟨(by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left cutoff2 2),
    mixed.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (binaryScale_pos d)), ?_, ?_, ?_⟩
  · have pref := grow f₅ (by linarith only [f₁, f₂, f₃, f₄]) (a := 0) (b := 1) (by decide) (by decide)
    have fac : localCountBound k h w*(cap : ℝ)^2*((k : ℝ)+1) ≤ (d : ℝ)^4 := calc
      _ ≤ (B*A*(d : ℝ))*(C*(d : ℝ))^2*((k : ℝ)+1) := by
        gcongr
      _ = (F₅*A)*(d : ℝ)^3 := by dsimp [F₅]; ring
      _ ≤ (d : ℝ)*(d : ℝ)^3 := mul_le_mul_of_nonneg_right
        (by simpa only [pow_zero, pow_one, one_mul] using pref) (by positivity)
      _ = (d : ℝ)^4 := by ring
    exact exception_from_logarithmic_cutoff d exponent d0 (by positivity) fac cutoff
  · exact (deviation_scales dR0 (mul_pos B0 A0) (div_pos T0 A0) W0 L0 count0.le witness0.le
      countLe witLe (theta_le_inverse_degree dR1 exponent) rootGoal witGoal tolGoal).trans_le tol
  · have src := grow f₄ (by linarith only [f₁, f₂, f₃, f₅]) (a := 7) (b := 3) le_rfl le_rfl
    have scaled := divided_scale (show 0 < T^2 by positivity)
      (c := 10000*W*B*((exponent+1 : Nat) : ℝ)) (L := L^7*A^3) (j := 1)
      (by simpa only [F₄, pow_one] using src)
    have rateScale : 10000*W*(B*A)*((exponent+1 : Nat) : ℝ)*L^7 ≤ (T/A)^2*(d : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [scaled])
    have product : (localWitnessBound k Q : ℝ)*localCountBound k h w ≤ W*L^6*(B*A*(d : ℝ)) :=
      mul_le_mul witLe countLe count0.le (by positivity)
    have rate : ((exponent+1 : Nat) : ℝ)*L ≤
        (oneRoundTolerance k h γ ε w)^2 / (10000*(localWitnessBound k Q : ℝ)*localCountBound k h w) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ ((exponent+1 : Nat) : ℝ)*L*(10000*(W*L^6*(B*A*(d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [product]) (by positivity)
        _ = (10000*W*(B*A)*((exponent+1 : Nat) : ℝ)*L^7)*(d : ℝ) := by ring
        _ ≤ ((T/A)^2*(d : ℝ))*(d : ℝ) := mul_le_mul_of_nonneg_right rateScale dR0.le
        _ = ((T/A)*(d : ℝ))^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) tol _
    exact tail_from_logarithmic_rate d exponent d0 d200 (by
      simpa only [L, Q, binaryScale, Nat.cast_add, Nat.cast_one] using rate)

end
end WeakTotalColoring.Talagrand.NibbleConcentration
