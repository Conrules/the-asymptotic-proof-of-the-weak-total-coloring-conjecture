import WeakTotalColoringMathlib.NibbleBinaryParameters

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

set_option maxRecDepth 1500
set_option maxHeartbeats 1000000

def binaryRowError (r d D : Nat) : ℝ :=
  (binaryEpsilon r d : ℝ)*(D : ℝ)/(4*(binaryScale d : ℝ)^r)

def binaryRowVariance (d D : Nat) : ℝ := (32*8^6 : ℝ)*(D : ℝ)*(d : ℝ)^7

def binaryFailure (d : Nat) : Rat := 1/(d : Rat)^40

theorem binary_failure_cast (d : Nat) : (binaryFailure d : ℝ) = 1/(d : ℝ)^40 := by
  push_cast [binaryFailure]
  rfl

theorem binary_row_error_pos (r d D : Nat) (D0 : 0 < D) : 0 < binaryRowError r d D := by
  have ε0 := (binary_calibration r d).2.1
  have L0 : (0 : ℝ) < (binaryScale d : ℝ) := Nat.cast_pos.mpr (binaryScale_pos d)
  have Dpositive : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr D0
  unfold binaryRowError
  positivity

theorem binary_row_error_normalized (r d D : Nat) :
    binaryRowError r d D / ((binaryEpsilon r d : ℝ)/2) = (D : ℝ)/(2*(binaryScale d : ℝ)^r) := by
  have ε0 := (binary_calibration r d).2.1.ne'
  have L0 : (0 : ℝ) < (binaryScale d : ℝ) := Nat.cast_pos.mpr (binaryScale_pos d)
  unfold binaryRowError
  field_simp
  ring

theorem binary_row_variance_bound {d D rowSize slotCap : Nat} (rD : rowSize ≤ D) (slot : slotCap ≤ 2*d) :
    (((rowSize*slotCap)*(4*slotCap)^2 : Nat) : ℝ)*((((4*slotCap)^2*4 : Nat) : ℝ)^2) ≤
      binaryRowVariance d D := by
  have r : (rowSize : ℝ) ≤ (D : ℝ) := by exact_mod_cast rD
  have s : (slotCap : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast slot
  push_cast
  calc
    _ ≤ ((D : ℝ)*(2*(d : ℝ)))*(4*(2*(d : ℝ)))^2*((4*(2*(d : ℝ)))^2*4)^2 := by gcongr
    _ = _ := by unfold binaryRowVariance; ring

theorem binary_local_lemma_budget {d D rowSize slotCap : Nat}
    (large : 10^15 ≤ d) (DHi : D ≤ 2^16*d^16) (rD : rowSize ≤ D) (slot : slotCap ≤ 2*d) :
    4 * binaryFailure d * (((rowSize+1)*(slotCap+1)*((4*slotCap)^6*(4+1+4*1)) : Nat)+1 : Rat) ≤ 1 := by
  have dL : (10^15 : ℝ) ≤ (d : ℝ) := by exact_mod_cast large
  have d1 : (1 : ℝ) ≤ (d : ℝ) := by linarith only [dL]
  have d0 : (0 : ℝ) < (d : ℝ) := by linarith only [d1]
  have rowL : (rowSize : ℝ) ≤ 2^16*(d : ℝ)^16 := by exact_mod_cast rD.trans DHi
  have slotL : (slotCap : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast slot
  have rowPlus : (rowSize : ℝ)+1 ≤ 2^17*(d : ℝ)^16 := by
    have dp : (1 : ℝ) ≤ (d : ℝ)^16 := one_le_pow₀ d1
    norm_num at rowL ⊢
    linarith only [rowL, dp]
  have deps : ((rowSize : ℝ)+1)*((slotCap : ℝ)+1)*((4*(slotCap : ℝ))^6*9) ≤ (10^13 : ℝ)*(d : ℝ)^23 := by
    calc
      _ ≤ (2^17*(d : ℝ)^16)*(3*(d : ℝ))*((8*(d : ℝ))^6*9) := by
        have s : (slotCap : ℝ)+1 ≤ 3*(d : ℝ) := by linarith only [slotL, d1]
        have a : 4*(slotCap : ℝ) ≤ 8*(d : ℝ) := by linarith only [slotL]
        exact mul_le_mul (mul_le_mul rowPlus s (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a _) (by norm_num))
          (by positivity) (by positivity)
      _ ≤ _ := by
        have h : (0 : ℝ) ≤ (d : ℝ)^23 := by positivity
        ring_nf
        linarith only [h]
  have bound : 4*(((rowSize : ℝ)+1)*((slotCap : ℝ)+1)*((4*(slotCap : ℝ))^6*9)+1) ≤ (d : ℝ)^40 := by
    have d23 : (1 : ℝ) ≤ (d : ℝ)^23 := one_le_pow₀ d1
    have first : (4 : ℝ)*(10^13*(d : ℝ)^23+1) ≤ (d : ℝ)^24 := by
      rw [pow_succ]
      have big := mul_le_mul_of_nonneg_left dL (show (0 : ℝ) ≤ (d : ℝ)^23 by positivity)
      linarith only [big, d23]
    have le24 : (d : ℝ)^24 ≤ (d : ℝ)^40 := pow_le_pow_right₀ d1 (by decide)
    linarith only [deps, first.trans le24]
  have ratio : (4 : ℝ) * (binaryFailure d : ℝ) *
      (((rowSize : ℝ)+1)*((slotCap : ℝ)+1)*((4*(slotCap : ℝ))^6*9)+1) ≤ 1 := by
    rw [binary_failure_cast]
    rw [show (4 : ℝ)*(1/(d : ℝ)^40) = 4/(d : ℝ)^40 by ring, div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using bound)
  exact_mod_cast ratio

/-- The row trial count is proportional to the ambient row-size limit,
and its tail is polynomially small at the working sampled degree. -/
theorem eventually_binary_row_failure (r : Nat) :
    ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ D : Nat, d^16 ≤ D →
      2*Real.exp (-(2*(binaryRowError r d D)^2)/binaryRowVariance d D) ≤ (binaryFailure d : ℝ) := by
  let G := 84*timeMultiplier r
  let K : ℝ := 32*8^6
  let C : ℝ := 16000000
  obtain ⟨d₀, d₀Pos, threshold⟩ := eventually_log2_succ_pow_le_degree
    (41*K*C^2*(4 : ℝ)^(2*G)) (by positivity) (1+2*(2*G+r))
  refine ⟨max d₀ 2, d₀Pos.trans_le (Nat.le_max_left _ _), ?_⟩
  intro d hd D ambient
  have dLarge : d₀ ≤ d := (Nat.le_max_left _ _).trans hd
  have dTwo : 2 ≤ d := (Nat.le_max_right _ _).trans hd
  have d0 : 0 < d := by omega
  have dR0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d0
  have dR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d0
  have dR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dTwo
  have D0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr ((Nat.pow_pos d0).trans_le ambient)
  let L := (binaryScale d : ℝ)
  let P := (binaryPrecision r d : ℝ)
  let den := C*P*L^r
  have L0 : 0 < L := Nat.cast_pos.mpr (binaryScale_pos d)
  have P0 : 0 < P := Nat.cast_pos.mpr (binaryPrecision_pos r d)
  have den0 : 0 < den := mul_pos (mul_pos (by norm_num [C]) P0) (pow_pos L0 _)
  have K0 : 0 < K := by dsimp [K]; positivity
  have h16 : (d : ℝ)^16 ≤ (D : ℝ) := by
    simpa only [Nat.cast_pow] using (Nat.cast_le.mpr ambient : ((d^16 : Nat) : ℝ) ≤ (D : ℝ))
  have hPow : (d : ℝ)^8 ≤ (D : ℝ) :=
    (pow_le_pow_right₀ dR1 (by decide : 8 ≤ 16)).trans h16
  have growth : 41*K*L*den^2 ≤ (d : ℝ) := by
    have q := threshold d dLarge
    have eq : 41*K*L*den^2 = 41*K*C^2*(4 : ℝ)^(2*G) * L^(1+2*(2*G+r)) := by
      dsimp only [den]
      have p : P = (4 : ℝ)^G * L^(2*G) := binaryPrecision_cast r d
      have a : ((4 : ℝ)^G)^2 = (4 : ℝ)^(2*G) := by rw [← pow_mul, Nat.mul_comm]
      have b : (L^(2*G)*L^r)^2 = L^(2*(2*G+r)) := by rw [← pow_add, ← pow_mul, Nat.mul_comm]
      rw [p, show C*((4 : ℝ)^G*L^(2*G))*L^r = C*((4 : ℝ)^G*(L^(2*G)*L^r)) by ring,
        mul_pow, mul_pow ((4 : ℝ)^G), a, b, pow_add L, pow_one]
      ring
    rw [eq]
    simpa only [L, binaryScale, Nat.cast_add, Nat.cast_one] using q
  have dEnough : (41 : ℝ)*L ≤ 2*(binaryRowError r d D)^2/binaryRowVariance d D := by
    have errEq : binaryRowError r d D = (D : ℝ)/den := by
      have εEq : (binaryEpsilon r d : ℝ) = 1/(4000000*P) := by push_cast [binaryEpsilon]; rfl
      unfold binaryRowError
      rw [εEq]
      change 1/(4000000*P)*(D : ℝ)/(4*L^r) = (D : ℝ)/den
      dsimp only [den, C]
      field_simp
      ring
    have V0 : 0 < binaryRowVariance d D := by unfold binaryRowVariance; positivity
    rw [errEq, div_pow]
    apply (le_div_iff₀ V0).mpr
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos den0 2)).mpr
    change 41*L*(K*(D : ℝ)*(d : ℝ)^7)*den^2 ≤ 2*(D : ℝ)^2
    have h : (41*K*L*den^2)*(d : ℝ)^7 ≤ (d : ℝ)^8 := by
      rw [pow_succ' (d : ℝ) 7]
      exact mul_le_mul_of_nonneg_right growth (by positivity)
    have h' := mul_le_mul_of_nonneg_right (h.trans hPow) D0.le
    nlinarith only [h', sq_nonneg (D : ℝ)]
  have tail := exp_neg_le_inverse_power_of_degree d0 41 (by
    simpa only [L, binaryScale, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using dEnough)
  rw [binary_failure_cast]
  rw [neg_div]
  calc
    _ ≤ 2*(1/(d : ℝ)^41) := mul_le_mul_of_nonneg_left tail (by norm_num)
    _ = (1/(d : ℝ)^40)*(2/(d : ℝ)) := by rw [pow_succ (d : ℝ) 40]; field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ dR0).mpr (by simpa using dR2))

end
end WeakTotalColoring.Talagrand.NibbleConcentration
