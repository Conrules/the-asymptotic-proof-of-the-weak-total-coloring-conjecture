import WeakTotalColoringMathlib.CleanupRuleTails

namespace WeakTotalColoring.CleanupSampling

noncomputable section

theorem exp_sub_one_le_quadratic {a : ℝ} (_a0 : 0 ≤ a) (aHalf : a ≤ 1 / 2) :
    Real.exp a - 1 ≤ a + 2 * a ^ 2 := by
  have complement : 0 < 1 - a := by linarith
  have h := Real.add_one_le_exp (-a)
  have inverse : 1 - a ≤ (Real.exp a)⁻¹ := by
    simpa [sub_eq_add_neg, add_comm, Real.exp_neg] using h
  have scaled := mul_le_mul_of_nonneg_right inverse (Real.exp_pos a).le
  rw [inv_mul_cancel₀ (Real.exp_pos a).ne'] at scaled
  have upper : Real.exp a ≤ 1 / (1 - a) := (le_div_iff₀ complement).mpr (by simpa [mul_comm] using scaled)
  have polynomial : 1 / (1 - a) ≤ 1 + a + 2 * a ^ 2 := by
    apply (div_le_iff₀ complement).mpr
    have nonneg := mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - 2 * a by linarith)
    nlinarith only [nonneg]
  linarith only [upper.trans polynomial]

theorem exp_neg_sub_one_le_quadratic {a : ℝ} (a0 : 0 ≤ a) :
    Real.exp (-a) - 1 ≤ -a + a ^ 2 := by
  have denom : 0 < 1 + a := by positivity
  have upper : Real.exp (-a) ≤ 1 / (1 + a) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) denom).mpr (by simpa [add_comm] using Real.add_one_le_exp a)
  have polynomial : 1 / (1 + a) ≤ 1 - a + a ^ 2 := by
    apply (div_le_iff₀ denom).mpr
    have nonneg := pow_nonneg a0 3
    nlinarith only [nonneg]
  linarith only [upper.trans polynomial]

/-- The upper binomial tilt when the host degree is within the initial slack
and the overflow starts at least a third of the way to the upper margin. -/
theorem sampled_degree_upper_exponent {γ d μ threshold : ℝ}
    (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (d0 : 0 ≤ d) (μ0 : 0 ≤ μ)
    (meanBound : μ ≤ (1 + γ / 100) * d)
    (cutoff : (1 + γ / 3) * d ≤ threshold) :
    μ * (Real.exp (γ / 12) - 1) - (γ / 12) * threshold ≤ -(γ ^ 2 * d / 100) := by
  let tilt := γ / 12
  have t0 : 0 ≤ tilt := by dsimp [tilt]; positivity
  have tHalf : tilt ≤ 1 / 2 := by dsimp [tilt]; linarith
  have simple := exp_sub_one_le_quadratic t0 tHalf
  have step1 := mul_le_mul_of_nonneg_left simple μ0
  have step2 := mul_le_mul_of_nonneg_right meanBound (show 0 ≤ tilt + 2 * tilt ^ 2 by positivity)
  have step3 := mul_le_mul_of_nonneg_left cutoff t0
  have excess : (1 + γ / 100) * (tilt + 2 * tilt ^ 2) - tilt * (1 + γ / 3) ≤ -γ ^ 2 / 100 := by
    dsimp [tilt]
    nlinarith only [mul_nonneg (sq_nonneg γ) (sub_nonneg.mpr γ1), sq_nonneg γ]
  have scaled := mul_le_mul_of_nonneg_right excess d0
  change μ * (Real.exp tilt - 1) - tilt * threshold ≤ _
  linarith only [step1, step2, step3, scaled]

/-- Symmetric lower-tail calculation with a negative tilt. -/
theorem sampled_degree_lower_exponent {γ d μ threshold : ℝ}
    (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (d0 : 0 ≤ d) (μ0 : 0 ≤ μ)
    (meanBound : (1 - γ / 100) * d ≤ μ)
    (cutoff : threshold ≤ (1 - γ / 3) * d) :
    μ * (Real.exp (-(γ / 8)) - 1) + (γ / 8) * threshold ≤ -(γ ^ 2 * d / 100) := by
  let tilt := γ / 8
  have t0 : 0 ≤ tilt := by dsimp [tilt]; positivity
  have t1 : tilt ≤ 1 := by dsimp [tilt]; linarith
  have simple := exp_neg_sub_one_le_quadratic t0
  have nonpos : -tilt + tilt ^ 2 ≤ 0 := by
    nlinarith only [mul_nonneg t0 (sub_nonneg.mpr t1)]
  have step1 := mul_le_mul_of_nonneg_left simple μ0
  have step2 := mul_le_mul_of_nonpos_right meanBound nonpos
  have step3 := mul_le_mul_of_nonneg_left cutoff t0
  have excess : (1 - γ / 100) * (-tilt + tilt ^ 2) + tilt * (1 - γ / 3) ≤ -γ ^ 2 / 100 := by
    dsimp [tilt]
    nlinarith only [mul_nonneg γ0 (sq_nonneg γ), sq_nonneg γ]
  have scaled := mul_le_mul_of_nonneg_right excess d0
  change μ * (Real.exp (-tilt) - 1) + tilt * threshold ≤ _
  linarith only [step1, step2, step3, scaled]

theorem sampled_conflict_upper_exponent {μ d threshold : ℝ}
    (μ0 : 0 ≤ μ) (cutoff : 3 * μ + d ≤ threshold) :
    μ * (Real.exp 1 - 1) - threshold ≤ -d := by
  have h := exp_sub_one_le_quadratic (a := 1 / 2) (by norm_num) (by norm_num)
  have halfBound : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
  have e1 : Real.exp 1 ≤ 4 := by
    calc
      _ = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        exact congrArg Real.exp (by norm_num)
      _ ≤ _ := by
        have bound := pow_le_pow_left₀ (Real.exp_pos (1 / 2 : ℝ)).le halfBound 2
        norm_num at bound ⊢
        exact bound
  have fact := mul_le_mul_of_nonneg_left (show Real.exp 1 - 1 ≤ 3 by linarith) μ0
  linarith only [fact, cutoff]

private theorem multiply_probability_le {D U p N bound : ℝ}
    (Dpos : 0 < D) (p0 : 0 ≤ p) (bound0 : 0 ≤ bound)
    (sizes : N ≤ bound * D) (sample : p ≤ U / D) : N * p ≤ bound * U := by
  calc
    _ ≤ (bound * D) * p := mul_le_mul_of_nonneg_right sizes p0
    _ ≤ (bound * D) * (U / D) := mul_le_mul_of_nonneg_left sample (by positivity)
    _ = _ := by field_simp

universe u

/-- Calibrate the six deletion risks against the scales of Section 13.1.
The first two exponentials decrease with the sampling target degree.
The heavy-pair term vanishes with D, and the last three terms are
controlled by the common-neighbor scale θ. -/
theorem markingRisk_le_at_scales {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)}
    (host : ConflictCleanup H) {k slotCap conflictCap partnerCap heavyItemCap codegreeCap : Nat}
    {D U p b θ γ d : ℝ} (Dpos : 0 < D) (p0 : 0 ≤ p)
    (U0 : 0 ≤ U) (b0 : 0 ≤ b) (θ0 : 0 ≤ θ)
    (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (d0 : 0 ≤ d)
    (sample : p ≤ U / D)
    (slotMean : (slotCap : ℝ) * p ≤ (1 + γ / 100) * d)
    (slotCut : (1 + γ / 3) * d ≤ (host.degreeLimit : ℝ))
    (conflictScale : (conflictCap : ℝ) ≤ b * D)
    (conflictCut : 3 * b * U + d ≤ ((host.conflictLimit + 1 : Nat) : ℝ))
    (heavyScale : (host.heavyLimit : ℝ) ≤ θ * D)
    (codegreeScale : (codegreeCap : ℝ) ≤ θ * D) :
    markingRisk host p (γ / 12) 1 k slotCap conflictCap partnerCap heavyItemCap codegreeCap ≤
      (k : ℝ) * Real.exp (-(γ ^ 2 * d / 100)) + Real.exp (-d) +
      ((partnerCap + k * heavyItemCap : Nat) : ℝ) * (U / D) +
      (k : ℝ) * (θ * U) * (b * U) + (θ * U) * (b * U) + (θ * U) * (b * U) ^ 2 +
      ((k * (k - 1) / 2 : Nat) : ℝ) * ((θ * U) ^ 2 / 2) := by
  have conflictHit := multiply_probability_le Dpos p0 b0 conflictScale sample
  have heavyHit := multiply_probability_le Dpos p0 θ0 heavyScale sample
  have codegreeHit := multiply_probability_le Dpos p0 θ0 codegreeScale sample
  have slotTail := sampled_degree_upper_exponent γ0 γ1 d0 (by positivity) slotMean slotCut
  have conflictTail := sampled_conflict_upper_exponent (μ := (conflictCap : ℝ) * p) (by positivity)
    (show 3 * ((conflictCap : ℝ) * p) + d ≤ ((host.conflictLimit + 1 : Nat) : ℝ) by
      linarith only [conflictHit, conflictCut])
  have r1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr slotTail) (Nat.cast_nonneg k)
  have r2 := Real.exp_le_exp.mpr conflictTail
  have r3 := mul_le_mul_of_nonneg_left sample
    (Nat.cast_nonneg (α := ℝ) (partnerCap + k * heavyItemCap))
  have t4 : ((host.heavyLimit * (k * conflictCap) : Nat) : ℝ) * p ^ 2 ≤
      (k : ℝ) * (θ * U) * (b * U) := by
    push_cast
    calc
      _ = (k : ℝ) * ((host.heavyLimit : ℝ) * p) * ((conflictCap : ℝ) * p) := by ring
      _ ≤ _ := by gcongr
  have t5a : ((conflictCap * host.heavyLimit : Nat) : ℝ) * p ^ 2 ≤ (θ * U) * (b * U) := by
    push_cast
    calc
      _ = ((host.heavyLimit : ℝ) * p) * ((conflictCap : ℝ) * p) := by ring
      _ ≤ _ := by gcongr
  have t5b : ((conflictCap * (conflictCap * host.heavyLimit) : Nat) : ℝ) * p ^ 3 ≤
      (θ * U) * (b * U) ^ 2 := by
    push_cast
    calc
      _ = ((host.heavyLimit : ℝ) * p) * ((conflictCap : ℝ) * p) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t6 : ((k * (k - 1) / 2 : Nat) : ℝ) * (((codegreeCap : ℝ) * p) * ((codegreeCap : ℝ) * p) / 2) ≤
      ((k * (k - 1) / 2 : Nat) : ℝ) * ((θ * U) ^ 2 / 2) := by
    rw [← pow_two]
    gcongr
  unfold markingRisk
  rw [one_mul]
  linarith only [r1, r2, r3, t4, t5a, t5b, t6]

end
end WeakTotalColoring.CleanupSampling
