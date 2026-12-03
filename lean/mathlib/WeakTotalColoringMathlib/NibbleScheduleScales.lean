import WeakTotalColoringMathlib.NibbleRoundStability

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

theorem degree_log_cutoff {d N : Nat} (large : 2^N ≤ d) : N ≤ Nat.log2 d := by
  have d0 : 0 < d := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge large ((Nat.log2_lt (Nat.ne_of_gt d0)).mp h))

theorem witness_bound_binary_log (k d : Nat) :
    (localWitnessBound k ((Nat.log2 d + 1)^2) : ℝ) ≤
      (800*(k+1)^3 : ℝ) * ((Nat.log2 d : ℝ)+1)^6 := by
  let L : ℝ := (Nat.log2 d : ℝ)+1
  have L1 : 1 ≤ L := by dsimp [L]; exact le_add_of_nonneg_left (by positivity)
  have Lsq : 1 ≤ L^2 := one_le_pow₀ L1
  unfold localWitnessBound
  push_cast
  change 100*((k : ℝ)+1)^3*(L^2+1)^3 ≤ 800*((k : ℝ)+1)^3*L^6
  calc
    _ ≤ 100*((k : ℝ)+1)^3*(2*L^2)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by ring

theorem theta_le_inverse_degree {d : ℝ} (one : 1 ≤ d) (exponent : Nat) :
    1/d^(exponent+2) ≤ 1/d := by
  apply div_le_div_of_nonneg_left zero_le_one (by linarith)
  simpa only [pow_one] using pow_le_pow_right₀ one (show 1 ≤ exponent+2 by omega)

theorem deviation_scales {count witness B W T L d θ : ℝ}
    (d0 : 0 < d) (B0 : 0 < B) (T0 : 0 < T) (W0 : 0 < W) (L0 : 0 < L)
    (count0 : 0 ≤ count) (wit0 : 0 ≤ witness)
    (count_le : count ≤ B*d) (wit_le : witness ≤ W*L^6) (theta_le : θ ≤ 1/d)
    (root_scale : 4000^2*W*B*L^6 ≤ T^2*d)
    (wit_scale : 8000*W*L^6 ≤ T*d) (error_scale : 4000*B ≤ T*d) :
    1000*Real.sqrt (witness*count) + 2000*witness + 1000*θ*count < T*d := by
  have product : witness*count ≤ W*L^6*(B*d) :=
    mul_le_mul wit_le count_le count0 (by positivity)
  have square : (4000 : ℝ)^2*(witness*count) ≤ (T*d)^2 := calc
    _ ≤ 4000^2*(W*L^6*(B*d)) := mul_le_mul_of_nonneg_left product (by norm_num)
    _ = (4000^2*W*B*L^6)*d := by ring
    _ ≤ (T^2*d)*d := mul_le_mul_of_nonneg_right root_scale d0.le
    _ = _ := by ring
  have root : 4000*Real.sqrt (witness*count) ≤ T*d := by
    have hs : (4000*Real.sqrt (witness*count))^2 ≤ (T*d)^2 := by
      rwa [mul_pow, Real.sq_sqrt (mul_nonneg wit0 count0)]
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hs
  have wit : 8000*witness ≤ T*d :=
    (by nlinarith only [wit_le] : 8000*witness ≤ 8000*W*L^6).trans wit_scale
  have error : 4000*θ*count ≤ T*d := calc
    _ ≤ 4000*(1/d)*(B*d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left theta_le (by norm_num)) count_le count0 (by positivity)
    _ = 4000*B := by field_simp
    _ ≤ _ := error_scale
  linarith only [root, wit, error, mul_pos T0 d0]

theorem tolerance_of_multiples (k : Nat) {a g ε v w d h γ w' : ℝ}
    (a0 : 0 < a) (g0 : 0 < g) (ε0 : 0 < ε) (v0 : 0 < v) (d0 : 0 < d)
    (lo : a*d ≤ h) (gamma : g ≤ γ) (conflictL : v ≤ w') (conflictU : w' ≤ w) :
    let E := Real.exp (-ε*((k : ℝ)-1+w))
    min (g*ε*E*a/8) (ε*v*E*a/32) * d ≤ oneRoundTolerance k h γ ε w' := by
  let E := Real.exp (-ε*((k : ℝ)-1+w))
  have E0 : 0 < E := Real.exp_pos _
  have h0 : 0 < h := (mul_pos a0 d0).trans_le lo
  have γ0 : 0 < γ := g0.trans_le gamma
  have w'0 : 0 < w' := v0.trans_le conflictL
  have heightLo : E*(a*d) ≤ nextHeight k h ε w' := by
    unfold nextHeight
    rw [mul_comm E]
    apply mul_le_mul lo _ E0.le h0.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith only [conflictU]) (by linarith)
  change min (g*ε*E*a/8) (ε*v*E*a/32)*d ≤ _
  unfold oneRoundTolerance
  apply le_min
  · calc
      _ ≤ (g*ε*E*a/8)*d := mul_le_mul_of_nonneg_right (min_le_left _ _) d0.le
      _ = (g*ε)*(E*(a*d))/8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right gamma ε0.le) heightLo (by positivity) (by positivity))
        (by norm_num)
  · calc
      _ ≤ (ε*v*E*a/32)*d := mul_le_mul_of_nonneg_right (min_le_right _ _) d0.le
      _ = (ε*v)*(E*(a*d))/32 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left conflictL ε0.le) heightLo (by positivity) (by positivity))
        (by norm_num)

private theorem bounds_for_binary_log {F : ℝ} (F0 : 0 ≤ F) :
    ∃ R : Nat, 0 < R ∧ ∀ d ≥ R, ∀ {c : ℝ}, c ≤ F →
      c*((Nat.log2 d : ℝ)+1)^6 ≤ (d : ℝ) ∧ c*((Nat.log2 d : ℝ)+1)^7 ≤ (d : ℝ) := by
  obtain ⟨R, R0, growth⟩ := eventually_log2_succ_pow_le_degree F F0 7
  refine ⟨R, R0, ?_⟩
  intro d big c hc
  let L : ℝ := (Nat.log2 d : ℝ)+1
  have L1 : 1 ≤ L := by dsimp [L]; exact le_add_of_nonneg_left (by positivity)
  have hex := (mul_le_mul_of_nonneg_right hc (show 0 ≤ L^7 by positivity)).trans (growth d big)
  refine ⟨?_, hex⟩
  calc
    _ ≤ F*L^6 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ F*L^7 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 (by decide)) F0
    _ ≤ _ := growth d big

theorem tail_from_logarithmic_rate (d exponent : Nat) (d0 : 0 < d)
    (large : (200 : ℝ) ≤ d) {x : ℝ}
    (rate : ((exponent+1 : Nat) : ℝ)*((Nat.log2 d : ℝ)+1) ≤ x) :
    100*Real.exp (-x)+100*(1/(d : ℝ)^(exponent+2)) ≤ 1/(d : ℝ)^exponent := by
  have dR0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have dOne : (1 : ℝ) ≤ d := by linarith
  have small := exp_neg_le_inverse_power_of_degree d0 (exponent+1) rate
  have θmono : 1/(d : ℝ)^(exponent+2) ≤ 1/(d : ℝ)^(exponent+1) := by
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ dOne (by omega))
  calc
    _ ≤ 200*(1/(d : ℝ)^(exponent+1)) := by linarith only [small, θmono]
    _ = (1/(d : ℝ)^exponent)*(200/(d : ℝ)) := by rw [pow_succ (d : ℝ) exponent]; field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ dR0).mpr (by simpa using large))

theorem exception_from_logarithmic_cutoff (d exponent : Nat) (d0 : 0 < d)
    {factor : ℝ} (factor0 : 0 ≤ factor) (prefactor : factor ≤ (d : ℝ)^4)
    (large : 4*(exponent+6) ≤ Nat.log2 d+1) :
    factor * Real.exp (-(((Nat.log2 d+1)^2 : Nat) : ℝ)/4) ≤ 1/(d : ℝ)^(exponent+2) := by
  have dR0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have small := binary_log_squared_exception_rate d0 (exponent+6) large
  calc
    _ ≤ (d : ℝ)^4*(1/(d : ℝ)^(exponent+6)) :=
      mul_le_mul prefactor small (Real.exp_pos _).le (factor0.trans prefactor)
    _ = _ := by rw [show exponent+6=(exponent+2)+4 by omega, pow_add]; field_simp

theorem divided_scale {d c L T : ℝ} {j : Nat}
    (T0 : 0 < T) (g : (c/T)*L^j ≤ d) : c*L^j ≤ T*d := by
  have h : (c*L^j)/T ≤ d := by simpa only [div_mul_eq_mul_div] using g
  linarith only [(div_le_iff₀ T0).mp h]

/-- One host-independent threshold supplies the witness cutoff,
exception mass, deviation threshold, and polynomial tails for
all nominal degrees in a fixed linear range. -/
theorem eventually_round_failure_inverse_power (k ℓ exponent : Nat) {a b g ε v w C : ℝ}
    (a0 : 0 < a) (b0 : 0 < b) (g0 : 0 < g) (ε0 : 0 < ε)
    (v0 : 0 < v) (w0 : 0 < w) (C0 : 0 < C) :
    ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ {h γ w' : ℝ} {cap : Nat},
      a*(d : ℝ) ≤ h → h ≤ b*(d : ℝ) → g ≤ γ →
      v ≤ w' → w' ≤ w → (cap : ℝ) ≤ C*(d : ℝ) →
      let Q := (Nat.log2 d + 1)^2
      let θ : ℝ := 1/(d : ℝ)^(exponent+2)
      4 ≤ Q ∧ ℓ ≤ Q ∧
      localCountBound k h w'*(cap : ℝ)^2*((k : ℝ)+1)*Real.exp (-(Q : ℝ)/4) ≤ θ ∧
      1000 * Real.sqrt ((localWitnessBound k Q : ℝ)*localCountBound k h w') +
        2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k h w' <
          oneRoundTolerance k h γ ε w' ∧
      localFailureBound k Q h γ ε w' θ ≤ 1/(d : ℝ)^exponent := by
  let W : ℝ := 800*((k : ℝ)+1)^3
  let B : ℝ := 2*((k : ℝ)+w+2)*b
  let E := Real.exp (-ε*((k : ℝ)-1+w))
  let T := min (g*ε*E*a/8) (ε*v*E*a/32)
  have W0 : 0 < W := by dsimp [W]; positivity
  have B0 : 0 < B := by dsimp [B]; positivity
  have E0 : 0 < E := Real.exp_pos _
  have T0 : 0 < T := lt_min (by positivity) (by positivity)
  let f₁ : ℝ := 4000^2*W*B/T^2
  let f₂ : ℝ := 8000*W/T
  let f₃ : ℝ := 10000*W*B*((exponent+1 : Nat) : ℝ)/T^2
  have f₁0 : 0 ≤ f₁ := by dsimp [f₁]; positivity
  have f₂0 : 0 ≤ f₂ := by dsimp [f₂]; positivity
  have f₃0 : 0 ≤ f₃ := by dsimp [f₃]; positivity
  obtain ⟨P, P0, growth⟩ := bounds_for_binary_log (show 0 ≤ f₁+f₂+f₃ by positivity)
  obtain ⟨R, Rlarge⟩ := exists_nat_gt (200 + B*C^2*((k : ℝ)+1) + 4000*B/T)
  let N := ℓ+4*(exponent+6)+4
  refine ⟨max P (max R (2^N)), Nat.lt_of_lt_of_le P0 (Nat.le_max_left _ _), ?_⟩
  intro d big h γ w' cap lo hi gamma conflictL conflictU capU
  have dP : P ≤ d := (Nat.le_max_left _ _).trans big
  have dR : R ≤ d := ((Nat.le_max_left _ _).trans (Nat.le_max_right P _)).trans big
  have dlog : 2^N ≤ d := ((Nat.le_max_right R _).trans (Nat.le_max_right P _)).trans big
  have d0 : 0 < d := Nat.lt_of_lt_of_le P0 dP
  have dR0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have dOne : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d0
  have dLargeR : 200 + B*C^2*((k : ℝ)+1) + 4000*B/T ≤ (d : ℝ) :=
    Rlarge.le.trans (by exact_mod_cast dR)
  have prefPos : 0 ≤ B*C^2*((k : ℝ)+1) := by positivity
  have tolPos : 0 ≤ 4000*B/T := by positivity
  have d200 : (200 : ℝ) ≤ d := by linarith only [dLargeR, prefPos, tolPos]
  have dPref : B*C^2*((k : ℝ)+1) ≤ d := by linarith only [dLargeR, tolPos]
  have dTol : 4000*B ≤ T*(d : ℝ) := by
    have scaled := (div_le_iff₀ T0).mp (show 4000*B/T ≤ (d : ℝ) by linarith only [dLargeR, prefPos])
    linarith only [scaled]
  have Nlog := degree_log_cutoff dlog
  let L : ℝ := (Nat.log2 d : ℝ)+1
  have L0 : 0 < L := by dsimp [L]; positivity
  let Q := (Nat.log2 d + 1)^2
  let θ : ℝ := 1/(d : ℝ)^(exponent+2)
  have h0 : 0 < h := (mul_pos a0 dR0).trans_le lo
  have w'0 : 0 < w' := v0.trans_le conflictL
  have count0 : 0 < localCountBound k h w' := by unfold localCountBound; positivity
  have countLe : localCountBound k h w' ≤ B*(d : ℝ) := by
    unfold localCountBound B
    calc
      _ ≤ 2*((k : ℝ)+w+2)*(b*(d : ℝ)) :=
        mul_le_mul (by linarith only [conflictU]) hi h0.le (by positivity)
      _ = _ := by ring
  have wit0 : 0 < (localWitnessBound k Q : ℝ) := by unfold localWitnessBound; positivity
  have witLe : (localWitnessBound k Q : ℝ) ≤ W*L^6 := witness_bound_binary_log k d
  have tolerance : T*(d : ℝ) ≤ oneRoundTolerance k h γ ε w' :=
    tolerance_of_multiples k a0 g0 ε0 v0 dR0 lo gamma conflictL conflictU
  have root_scale : 4000^2*W*B*L^6 ≤ T^2*(d : ℝ) := divided_scale (by positivity)
    (growth d dP (c := f₁) (by linarith only [f₂0, f₃0])).1
  have witness_scale : 8000*W*L^6 ≤ T*(d : ℝ) := divided_scale T0
    (growth d dP (c := f₂) (by linarith only [f₁0, f₃0])).1
  have tail_scale : 10000*W*B*((exponent+1 : Nat) : ℝ)*L^7 ≤ T^2*(d : ℝ) :=
    divided_scale (by positivity) (growth d dP (c := f₃) (by linarith only [f₁0, f₂0])).2
  have errorLog : 4*(exponent+6) ≤ Nat.log2 d+1 := by dsimp [N] at Nlog; omega
  have q4 : 4 ≤ Q := by
    have two : 2 ≤ Nat.log2 d+1 := by dsimp [N] at Nlog; omega
    exact (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left two 2)
  have qℓ : ℓ ≤ Q := by
    have little : ℓ ≤ Nat.log2 d+1 := by dsimp [N] at Nlog; omega
    exact little.trans (by dsimp [Q]; rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨q4, qℓ, ?_, ?_, ?_⟩
  · have factor : localCountBound k h w'*(cap : ℝ)^2*((k : ℝ)+1) ≤
        (B*C^2*((k : ℝ)+1))*(d : ℝ)^3 := by
      calc
        _ ≤ (B*(d : ℝ))*(C*(d : ℝ))^2*((k : ℝ)+1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul countLe (pow_le_pow_left₀ (by positivity) capU _) (by positivity) (by positivity))
            (by positivity)
        _ = _ := by ring
    have bigFactor := mul_le_mul_of_nonneg_right dPref (show 0 ≤ (d : ℝ)^3 by positivity)
    have bigFactor' : (B*C^2*((k : ℝ)+1))*(d : ℝ)^3 ≤ (d : ℝ)^4 := by
      simpa only [show (d : ℝ)^4 = (d : ℝ)*(d : ℝ)^3 by ring] using bigFactor
    exact exception_from_logarithmic_cutoff d exponent d0 (by positivity) (factor.trans bigFactor') errorLog
  · exact (deviation_scales dR0 B0 T0 W0 L0 count0.le wit0.le
      countLe witLe (theta_le_inverse_degree dOne exponent) root_scale witness_scale dTol).trans_le tolerance
  · have product : (localWitnessBound k Q : ℝ)*localCountBound k h w' ≤ W*L^6*(B*(d : ℝ)) :=
      mul_le_mul witLe countLe count0.le (by positivity)
    have rate : ((exponent+1 : Nat) : ℝ)*L ≤
        (oneRoundTolerance k h γ ε w')^2 / (10000*(localWitnessBound k Q : ℝ)*localCountBound k h w') := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ ((exponent+1 : Nat) : ℝ)*L*(10000*(W*L^6*(B*(d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith only [product]) (by positivity)
        _ = (10000*W*B*((exponent+1 : Nat) : ℝ)*L^7)*(d : ℝ) := by ring
        _ ≤ (T^2*(d : ℝ))*(d : ℝ) := mul_le_mul_of_nonneg_right tail_scale dR0.le
        _ = (T*(d : ℝ))^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) tolerance _
    exact tail_from_logarithmic_rate d exponent d0 d200 rate

end
end WeakTotalColoring.Talagrand.NibbleConcentration
