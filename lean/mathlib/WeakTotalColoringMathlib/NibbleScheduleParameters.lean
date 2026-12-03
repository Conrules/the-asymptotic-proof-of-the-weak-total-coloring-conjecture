import WeakTotalColoringMathlib.NibbleRateBounds

namespace WeakTotalColoring.Talagrand.NibbleConcentration

def gammaAt (k : Nat) (γ ε : ℚ) (i : Nat) : ℚ := γ * (1 + 21 * (k : ℚ) * ε) ^ i

def conflictAt (w ε : ℚ) (i : Nat) : ℚ := w * (1 - ε / 3) ^ i

theorem gammaAt_succ (k : Nat) (γ ε : ℚ) (i : Nat) :
    gammaAt k γ ε (i + 1) = gammaAt k γ ε i * (1 + 21 * (k : ℚ) * ε) := by
  simp only [gammaAt, pow_succ, mul_assoc]

theorem conflictAt_succ (w ε : ℚ) (i : Nat) :
    conflictAt w ε (i + 1) = conflictAt w ε i * (1 - ε / 3) := by
  simp only [conflictAt, pow_succ, mul_assoc]

/-- The desired small missed probability fixes the number of rounds and
the two initial small parameters, independently of the host degree. -/
theorem exists_round_parameters (k : Nat) (k0 : 0 < k) (w : ℚ) (w0 : 0 < w)
    {loss : ℝ} (loss0 : 0 < loss) :
    ∃ (γ ε : ℚ) (rounds : Nat), 0 < γ ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < rounds ∧
      (1 - (ε : ℝ) / 2) ^ rounds ≤ loss ∧
      ∀ i ≤ rounds,
        γ ≤ gammaAt k γ ε i ∧ (k : ℚ) * gammaAt k γ ε i ≤ 1/100 ∧
        0 < conflictAt w ε i ∧ conflictAt w ε i ≤ w ∧
        ε * ((k : ℚ) + conflictAt w ε i + (conflictAt w ε i)^2 + 1) ≤ gammaAt k γ ε i / 1000 := by
  have rank0 : 0 < (k : ℝ) := by exact_mod_cast k0
  have wR : 0 < (w : ℝ) := by exact_mod_cast w0
  obtain ⟨M, largeM⟩ := exists_nat_gt (2 / loss)
  have M0 : 0 < M := by exact_mod_cast (lt_trans (by positivity : 0 < 2 / loss) largeM)
  let W : ℝ := Real.exp (21 * (k : ℝ) * (M : ℝ))
  obtain ⟨γ, γ0, γsmall⟩ := exists_rat_btwn
    (show (0 : ℝ) < 1 / (100 * (k : ℝ) * W) by dsimp [W]; positivity)
  have γQ : 0 < γ := by exact_mod_cast γ0
  let B : ℝ := (k : ℝ) + (w : ℝ) + (w : ℝ)^2 + 1
  obtain ⟨N, largeN⟩ := exists_nat_gt (max (2 : ℝ) (1000 * B / (γ : ℝ)))
  have N2 : (2 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt largeN
  have N0 : 0 < (N : ℝ) := by linarith
  have NQ0 : 0 < (N : ℚ) := by exact_mod_cast N0
  let ε : ℚ := 1 / (N : ℚ)
  have ε0 : 0 < ε := by dsimp [ε]; positivity
  have εhalfR : (ε : ℝ) ≤ 1/2 := by
    push_cast [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) N2.le
  have εhalf : ε ≤ 1/2 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast N2.le)
  let rounds := M * N
  have rounds0 : 0 < rounds := Nat.mul_pos M0 (by exact_mod_cast N0)
  have εtime : (ε : ℝ) * (rounds : ℝ) = (M : ℝ) := by
    push_cast [ε, rounds]
    field_simp
  have expLoss : Real.exp (-(M : ℝ) / 2) ≤ loss := by
    rw [show -(M : ℝ) / 2 = -((M : ℝ) / 2) by ring, Real.exp_neg]
    apply inv_le_of_inv_le₀ loss0
    have scaled := (div_lt_iff₀ loss0).mp largeM
    have scaled' : 1 / loss ≤ (M : ℝ) / 2 := by
      apply (div_le_iff₀ loss0).mpr
      nlinarith only [scaled]
    calc
      loss⁻¹ = 1 / loss := by rw [one_div]
      _ ≤ (M : ℝ) / 2 := scaled'
      _ ≤ _ := by linarith only [Real.add_one_le_exp ((M : ℝ) / 2)]
  have εR : 0 < (ε : ℝ) := by exact_mod_cast ε0
  have lossBound : (1 - (ε : ℝ) / 2) ^ rounds ≤ loss := by
    calc
      _ ≤ (Real.exp (-(ε : ℝ) / 2)) ^ rounds :=
        pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp (-(ε : ℝ) / 2)]) _
      _ = Real.exp (-(M : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        linarith only [εtime]
      _ ≤ _ := expLoss
  refine ⟨γ, ε, rounds, γQ, ε0, εhalf, rounds0, lossBound, ?_⟩
  intro i hi
  have γle : γ ≤ gammaAt k γ ε i := by
    unfold gammaAt
    exact le_mul_of_one_le_right γQ.le
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have frac : (0 : ℚ) < 1 - ε / 3 := by linarith
  have wpos : 0 < conflictAt w ε i := mul_pos w0 (pow_pos frac _)
  have wle : conflictAt w ε i ≤ w := by
    unfold conflictAt
    exact mul_le_of_le_one_right w0.le (pow_le_one₀ frac.le (by linarith))
  refine ⟨γle, ?_, wpos, wle, ?_⟩
  · have iLe : (i : ℝ) ≤ (rounds : ℝ) := by exact_mod_cast hi
    have iTime : (ε : ℝ) * (i : ℝ) ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_left iLe εR.le).trans εtime.le
    have γpow : (1 + 21 * (k : ℝ) * (ε : ℝ)) ^ i ≤ W := by
      calc
        _ ≤ Real.exp (21 * (k : ℝ) * (ε : ℝ)) ^ i :=
          pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (21 * (k : ℝ) * (ε : ℝ))]) _
        _ = Real.exp (21 * (k : ℝ) * ((ε : ℝ) * (i : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        _ ≤ W := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left iTime (by positivity))
    have scaled := (lt_div_iff₀ (show 0 < 100 * (k : ℝ) * W by dsimp [W]; positivity)).mp γsmall
    have realBound : (k : ℝ) * (gammaAt k γ ε i : ℝ) ≤ 1/100 := by
      push_cast [gammaAt]
      have prod := mul_le_mul_of_nonneg_left γpow (show 0 ≤ (k : ℝ) * (γ : ℝ) by positivity)
      nlinarith only [scaled, prod]
    have scaled' : (100 : ℚ) * ((k : ℚ) * gammaAt k γ ε i) ≤ 1 := by
      exact_mod_cast (show (100 : ℝ) * ((k : ℝ) * (gammaAt k γ ε i : ℝ)) ≤ 1 by linarith)
    linarith only [scaled']
  · have Nbig := (le_max_right (2 : ℝ) (1000 * B / (γ : ℝ))).trans_lt largeN
    have scaled := (div_lt_iff₀ γ0).mp Nbig
    have small : (ε : ℝ) * B ≤ (γ : ℝ) / 1000 := by
      push_cast [ε]
      rw [one_div, inv_mul_eq_div]
      apply (div_le_iff₀ N0).mpr
      nlinarith only [scaled]
    have cBound : (k : ℝ) + (conflictAt w ε i : ℝ) + (conflictAt w ε i : ℝ)^2 + 1 ≤ B := by
      have cNonneg : 0 ≤ (conflictAt w ε i : ℝ) := by exact_mod_cast wpos.le
      have cLe : (conflictAt w ε i : ℝ) ≤ (w : ℝ) := by exact_mod_cast wle
      have cSq := pow_le_pow_left₀ cNonneg cLe 2
      dsimp [B]
      linarith
    have γRle : (γ : ℝ) ≤ (gammaAt k γ ε i : ℝ) := by exact_mod_cast γle
    have final := (mul_le_mul_of_nonneg_left cBound εR.le).trans (small.trans (div_le_div_of_nonneg_right γRle (by norm_num)))
    exact_mod_cast final

end WeakTotalColoring.Talagrand.NibbleConcentration
