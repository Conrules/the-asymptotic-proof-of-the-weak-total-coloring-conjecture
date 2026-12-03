import WeakTotalColoringMathlib.NibbleSchedule
import WeakTotalColoringMathlib.NibbleScheduleScales

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

/-- A finite calibrated schedule with uniform local estimates and a
prescribed final uncovered-mass bound. -/
structure RoundPlan (k ℓ d cap : Nat) (γ₀ w₀ : ℚ) (loss : ℝ) where
  rounds : Nat
  h : Nat → ℚ
  w : Nat → ℚ
  γ : Nat → ℝ
  ε : ℚ
  Q : Nat
  θ : ℝ
  η : ℚ
  h_initial : h 0 = (d : ℚ)
  γ_initial : γ 0 = (γ₀ : ℝ)
  w_initial : w 0 = w₀
  epsilon_nonneg : 0 ≤ ε
  stay_nonneg : 0 ≤ 1-ε/2
  eta_nonneg : 0 ≤ η
  admissible : ∀ t < rounds, 0 < h t ∧ ε < h t ∧ ε*w t ≤ 1
  step : ∀ t < rounds, SmallRoundParameters (k : ℝ) (h t : ℝ) (γ t) (ε : ℝ) (w t : ℝ)
  bands : ∀ t < rounds, RoundBandTransfer k (h t : ℝ) (γ t) (w t : ℝ) (ε : ℝ)
    (h (t+1) : ℝ) (γ (t+1)) (w (t+1) : ℝ)
  cutoff : 4 ≤ Q
  mixed_le : ℓ ≤ Q
  exception : ∀ t < rounds, localCountBound k (h t : ℝ) (w t : ℝ)*(cap : ℝ)^2*((k : ℝ)+1)*
    Real.exp (-(Q : ℝ)/4) ≤ θ
  large : ∀ t < rounds, 1000*Real.sqrt
    ((localWitnessBound k Q : ℝ)*localCountBound k (h t : ℝ) (w t : ℝ)) +
    2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k (h t : ℝ) (w t : ℝ) <
      oneRoundTolerance k (h t : ℝ) (γ t) (ε : ℝ) (w t : ℝ)
  failure : ∀ t < rounds, localFailureBound k Q (h t : ℝ) (γ t) (ε : ℝ) (w t : ℝ) θ ≤ (η : ℝ)
  uncovered : (1-(ε : ℝ)/2)^rounds +
    (rounds : ℝ)*(cap : ℝ)^(3*rounds)*((k : ℝ)+1)*(η : ℝ) ≤ loss

private theorem probability_overhead {d cap rounds k : Nat} (d0 : 0 < d)
    {C loss : ℝ} (C0 : 0 < C) (ld : (cap : ℝ) ≤ C*(d : ℝ))
    (large : (rounds : ℝ)*C^(3*rounds)*((k : ℝ)+1) ≤ loss*(d : ℝ)) :
    (rounds : ℝ)*(cap : ℝ)^(3*rounds)*((k : ℝ)+1)*(1/(d : ℝ)^(3*rounds+1)) ≤ loss := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast d0
  calc
    _ ≤ (rounds : ℝ)*(C*(d : ℝ))^(3*rounds)*((k : ℝ)+1)*(1/(d : ℝ)^(3*rounds+1)) := by
      gcongr
    _ = ((rounds : ℝ)*C^(3*rounds)*((k : ℝ)+1))/(d : ℝ) := by
      rw [mul_pow, pow_succ (d : ℝ) (3*rounds)]
      field_simp
    _ ≤ _ := (div_le_iff₀ hD).mpr large

/-- Select the initial tolerance and a uniform minimum sampled degree.
The calibrated iteration then applies to every bounded static host
with the indicated small mixed codegree. -/
theorem exists_round_plan (k ℓ : Nat) (k0 : 0 < k) (w₀ : ℚ) (w0 : 0 < w₀)
    {C loss : ℝ} (C0 : 0 < C) (loss0 : 0 < loss) :
    ∃ γ₀ : ℚ, 0 < γ₀ ∧ (γ₀ : ℝ) ≤ 1 ∧
      ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ cap : Nat, (cap : ℝ) ≤ C*(d : ℝ) →
        Nonempty (RoundPlan k ℓ d cap γ₀ w₀ loss) := by
  obtain ⟨γ₀, ε, rounds, γ0, ε0, εhalf, rounds0, survival, time⟩ :=
    exists_round_parameters k k0 w₀ w0 (show 0 < loss/2 by positivity)
  let g (t : Nat) := gammaAt k γ₀ ε t
  let w (t : Nat) := conflictAt w₀ ε t
  have γR : 0 < (γ₀ : ℝ) := by exact_mod_cast γ0
  have εR : 0 < (ε : ℝ) := by exact_mod_cast ε0
  have wR : 0 < (w₀ : ℝ) := by exact_mod_cast w0
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt k0
  have rankGamma (t : Nat) (ht : t ≤ rounds) : (k : ℝ)*(g t : ℝ) ≤ 1/100 := by
    have z : (100 : ℚ)*((k : ℚ)*g t) ≤ 1 := by
      linarith only [(time t ht).2.1]
    have zR : (100 : ℝ)*((k : ℝ)*(g t : ℝ)) ≤ 1 := by exact_mod_cast z
    linarith only [zR]
  have gLower (t : Nat) (ht : t ≤ rounds) : (γ₀ : ℝ) ≤ (g t : ℝ) := by
    exact_mod_cast (time t ht).1
  have gUpper (t : Nat) (ht : t ≤ rounds) : (g t : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right kR (show 0 ≤ (g t : ℝ) from γR.le.trans (gLower t ht))
    linarith only [h, rankGamma t ht]
  have g0le : (γ₀ : ℝ) ≤ 1 := by
    simpa [g, gammaAt] using gUpper 0 (Nat.zero_le rounds)
  let E := Real.exp (-(ε : ℝ)*((k : ℝ)-1+(w₀ : ℝ)))
  let B : ℝ := 1+(k : ℝ)*(ε : ℝ)/2
  let a := E^rounds
  let b := B^rounds
  let v : ℝ := w rounds
  have E0 : 0 < E := Real.exp_pos _
  have E1 : E ≤ 1 := by
    unfold E
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have B1 : 1 ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (by positivity)
  have a0 : 0 < a := pow_pos E0 _
  have b0 : 0 < b := by exact pow_pos (by linarith : 0 < B) _
  have v0 : 0 < v := by
    change 0 < (w rounds : ℝ)
    exact_mod_cast (time rounds (Nat.le_refl _)).2.2.1
  let exponent := 3*rounds+1
  obtain ⟨P, P0, estimates⟩ :=
    eventually_round_failure_inverse_power k ℓ exponent a0 b0 γR εR v0 wR C0
  let overlap : ℝ := 2*(k : ℝ)^2+2*(k : ℝ)+2
  let overhead : ℝ := (rounds : ℝ)*C^(3*rounds)*((k : ℝ)+1)
  obtain ⟨R, largeR⟩ := exists_nat_gt (max (max (1/a) (overlap/((γ₀ : ℝ)*a/10))) (overhead/(loss/2)))
  refine ⟨γ₀, γ0, g0le, max P R, Nat.lt_of_lt_of_le P0 (Nat.le_max_left _ _), ?_⟩
  intro d big cap capU
  have dP : P ≤ d := (Nat.le_max_left _ _).trans big
  have dR : R ≤ d := (Nat.le_max_right _ _).trans big
  have d0 : 0 < d := Nat.lt_of_lt_of_le P0 dP
  have dR0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have dQ0 : 0 < (d : ℚ) := by exact_mod_cast d0
  have dGate : max (max (1/a) (overlap/((γ₀ : ℝ)*a/10))) (overhead/(loss/2)) ≤ (d : ℝ) :=
    largeR.le.trans (by exact_mod_cast dR)
  have dOne : 1 ≤ a*(d : ℝ) := by
    have z := (div_le_iff₀ a0).mp ((le_max_left _ _).trans ((le_max_left _ _).trans dGate))
    simpa only [mul_comm] using z
  have dOverlap : overlap ≤ ((γ₀ : ℝ)/10)*(a*(d : ℝ)) := by
    have z := (div_le_iff₀ (show 0 < (γ₀ : ℝ)*a/10 by positivity)).mp
      ((le_max_right (1/a) _).trans ((le_max_left _ _).trans dGate))
    linarith only [z]
  have dOverhead : overhead ≤ (loss/2)*(d : ℝ) := by
    have z := (div_le_iff₀ (show 0 < loss/2 by positivity)).mp
      ((le_max_right _ _).trans dGate)
    simpa only [mul_comm] using z
  have gammas : ∀ t ≤ rounds, gammaAt k γ₀ ε t ≤ 1 := by
    intro t ht
    exact_mod_cast gUpper t ht
  obtain ⟨h, hInit, hpos, band, window⟩ :=
    exists_rational_heights k k0 (d : ℚ) γ₀ ε w₀ dQ0 γ0 ε0 εhalf w0 rounds gammas
  have heightLo (t : Nat) (ht : t ≤ rounds) : a*(d : ℝ) ≤ (h t : ℝ) := by
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one E0.le E1 ht) dR0.le
    have z' : (d : ℝ)*E^t ≤ (h t : ℝ) := by
      simpa only [Rat.cast_natCast, E] using (window t ht).1
    simpa only [a, mul_comm] using z.trans z'
  have heightHi (t : Nat) (ht : t ≤ rounds) : (h t : ℝ) ≤ b*(d : ℝ) := by
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 ht) dR0.le
    have z' : (h t : ℝ) ≤ (d : ℝ)*B^t := by
      simpa only [Rat.cast_natCast, B] using (window t ht).2
    simpa only [b, mul_comm] using z'.trans z
  have wLower (t : Nat) (ht : t ≤ rounds) : v ≤ (w t : ℝ) := by
    have base0 : 0 ≤ 1-ε/3 := by linarith
    have base1 : 1-ε/3 ≤ 1 := by linarith
    have result : w rounds ≤ w t := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one base0 base1 ht) w0.le
    change (w rounds : ℝ) ≤ (w t : ℝ)
    exact_mod_cast result
  have wUpper (t : Nat) (ht : t ≤ rounds) : (w t : ℝ) ≤ (w₀ : ℝ) := by
    exact_mod_cast (time t ht).2.2.2.1
  have step (t : Nat) (ht : t < rounds) : SmallRoundParameters (k : ℝ) (h t : ℝ) (g t : ℝ) (ε : ℝ) (w t : ℝ) := by
    have h0 : 0 < (h t : ℝ) := by exact_mod_cast hpos t
    have gt := gLower t ht.le
    have wt := wLower t ht.le
    refine ⟨kR, h0, γR.le.trans gt, εR.le, v0.le.trans wt, rankGamma t ht.le, ?_, ?_⟩
    · have small : ε*((k : ℚ)+w t+(w t)^2+1) ≤ g t/1000 := (time t ht.le).2.2.2.2
      have cast : ((ε*((k : ℚ)+w t+(w t)^2+1) : ℚ) : ℝ) ≤ ((g t/1000 : ℚ) : ℝ) := by exact_mod_cast small
      simpa using cast
    · change overlap ≤ ((g t : ℝ)/10)*(h t : ℝ)
      exact dOverlap.trans (mul_le_mul (div_le_div_of_nonneg_right gt (by norm_num)) (heightLo t ht.le)
        (by positivity) (div_nonneg (γR.le.trans gt) (by norm_num)))
  have admissible (t : Nat) (ht : t < rounds) : 0 < h t ∧ ε < h t ∧ ε*w t ≤ 1 := by
    have hOne : (1 : ℝ) ≤ h t := dOne.trans (heightLo t ht.le)
    have hOneQ : (1 : ℚ) ≤ h t := by exact_mod_cast hOne
    have wt := (step t ht).conflict_nonneg
    have scale := mul_le_mul_of_nonneg_left
      (show (w t : ℝ) ≤ (k : ℝ)+(w t : ℝ)+(w t : ℝ)^2+1 by nlinarith [sq_nonneg (w t : ℝ)])
      εR.le
    have keep : (ε : ℝ)*(w t : ℝ) ≤ 1 := by
      linarith only [scale, (step t ht).epsilon_scale, gUpper t ht.le]
    exact ⟨hpos t, lt_of_lt_of_le (by linarith) hOneQ, by exact_mod_cast keep⟩
  let Q := (Nat.log2 d+1)^2
  let θ : ℝ := 1/(d : ℝ)^(exponent+2)
  let η : ℚ := 1/(d : ℚ)^exponent
  have ηR : (η : ℝ) = 1/(d : ℝ)^exponent := by push_cast [η]; rfl
  have roundsEst (t : Nat) (ht : t ≤ rounds) :=
    estimates d dP (heightLo t ht) (heightHi t ht) (gLower t ht)
      (wLower t ht) (wUpper t ht) capU
  have small := roundsEst 0 (Nat.zero_le rounds)
  have total := probability_overhead (cap := cap) (k := k) (rounds := rounds) d0 C0 capU dOverhead
  refine ⟨{
    rounds := rounds, h := h, w := w, γ := fun t => (g t : ℝ), ε := ε
    Q := Q, θ := θ, η := η
    h_initial := hInit
    γ_initial := by simp [g, gammaAt]
    w_initial := by simp [w, conflictAt]
    epsilon_nonneg := ε0.le
    stay_nonneg := by linarith
    eta_nonneg := by dsimp [η]; positivity
    admissible := admissible
    step := step
    bands := band
    cutoff := small.1
    mixed_le := small.2.1
    exception := fun t ht => (roundsEst t ht.le).2.2.1
    large := fun t ht => (roundsEst t ht.le).2.2.2.1
    failure := fun t ht => by rw [ηR]; exact (roundsEst t ht.le).2.2.2.2
    uncovered := by rw [ηR]; linarith only [survival, total] }⟩

end
end WeakTotalColoring.Talagrand.NibbleConcentration
