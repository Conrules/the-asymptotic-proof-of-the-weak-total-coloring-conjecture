import WeakTotalColoringMathlib.NibbleBinaryBudgets
import WeakTotalColoringMathlib.NibbleBinarySchedule
import WeakTotalColoringMathlib.NibbleSequentialPlan

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

set_option maxRecDepth 1500
set_option maxHeartbeats 1000000

theorem eventually_binary_precision_power (r e j : Nat) (C : ℝ) (C0 : 0 ≤ C) :
    ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀,
      C*(binaryPrecision r d : ℝ)^e*(binaryScale d : ℝ)^j ≤ (d : ℝ) := by
  let G := 84*timeMultiplier r
  obtain ⟨d₀, d₀Pos, h⟩ := eventually_log2_succ_pow_le_degree (C*((4 : ℝ)^G)^e)
    (by positivity) (2*G*e+j)
  refine ⟨d₀, d₀Pos, fun d hd => ?_⟩
  have p : (binaryPrecision r d : ℝ) = (4 : ℝ)^G*(binaryScale d : ℝ)^(2*G) := binaryPrecision_cast r d
  rw [p, mul_pow, ← pow_mul ((binaryScale d : ℝ)), ← mul_assoc, mul_assoc C]
  have growth := h d hd
  rw [pow_add] at growth
  simpa only [binaryScale, Nat.cast_add, Nat.cast_one, mul_assoc] using growth

theorem binary_gamma_bounds (r d : Nat) : 0 < (binaryGamma r d : ℝ) ∧ (binaryGamma r d : ℝ) ≤ 1 := by
  have hi := (binary_at_bounds r d (Nat.zero_le (binaryRounds r d))).2.1
  have h : 4*(binaryGamma r d : ℝ) ≤ 1/100 := by simpa only [gammaAt, pow_zero, mul_one] using hi
  exact ⟨(binary_calibration r d).1, by linarith only [h]⟩

private theorem binarySlotCap_le (r d : Nat) :
    ⌊(1+(binaryGamma r d : ℝ)/2)*(d : ℝ)⌋₊ ≤ 2*d := by
  obtain ⟨g0, g1⟩ := binary_gamma_bounds r d
  have d0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have val : (1+(binaryGamma r d : ℝ)/2)*(d : ℝ) ≤ 2*(d : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [g1]) d0
  have hi := (Nat.floor_le (by positivity : 0 ≤ (1+(binaryGamma r d : ℝ)/2)*(d : ℝ))).trans val
  exact_mod_cast hi

private theorem combine_half_bounds {x D L : ℝ} (bound : x ≤ (1/(2*L))*D) :
    x + D/(2*L) ≤ D/L := calc
  _ ≤ (1/(2*L))*D + D/(2*L) := add_le_add bound le_rfl
  _ = _ := by ring

/-- A concrete calibrated plan with at most an inverse polylogarithmic
fraction of the ambient size left uncovered in every target row. -/
theorem eventually_binary_sequential_plan (r : Nat) :
    ∃ d₀ : Nat, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ D rowSize : Nat,
      d^16 ≤ D → D ≤ 2^16*d^16 → rowSize ≤ D →
      let γ := (binaryGamma r d : ℝ)
      let slotCap := ⌊(1+γ/2)*(d : ℝ)⌋₊
      ∃ plan : SequentialPlan 4 2 (4*slotCap) rowSize slotCap 1,
        plan.h 0 = (d : Rat) ∧ plan.gamma 0 = γ ∧ 0 ≤ plan.w 0 ∧
        (1-(plan.epsilon : ℝ)/2)^plan.rounds*(rowSize : ℝ) + plan.error/((plan.epsilon : ℝ)/2) ≤
          (D : ℝ)/(binaryScale d : ℝ)^r := by
  let G := 84*timeMultiplier r
  let A := (4 : ℝ)^G
  let B := 14*A
  let T := 1/(12800000000*A^4)
  have A0 : 0 < A := by dsimp [A]; positivity
  have B0 : 0 < B := by dsimp [B]; positivity
  have T0 : 0 < T := by dsimp [T]; positivity
  obtain ⟨u, u0, scales⟩ := eventually_round_failure_with_polylog 4 2 40 (8*G) B0 T0 (C := 8) (by norm_num)
  obtain ⟨v, _, overlap⟩ := eventually_binary_precision_power r 2 0 200000 (by norm_num)
  obtain ⟨z, _, rowTail⟩ := eventually_binary_row_failure r
  refine ⟨max u (max v (max z (10^15))), u0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro d hd D rowSize ambientLo ambientHi rowBound
  have du : u ≤ d := (Nat.le_max_left _ _).trans hd
  have dv : v ≤ d := (Nat.le_max_left _ _).trans ((Nat.le_max_right u _).trans hd)
  have dz : z ≤ d := (Nat.le_max_left _ _).trans ((Nat.le_max_right v _).trans ((Nat.le_max_right u _).trans hd))
  have huge : 10^15 ≤ d :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right v _).trans ((Nat.le_max_right u _).trans hd))
  have d2 : 2 ≤ d := (by decide : 2 ≤ 10^15).trans huge
  have d0 : 0 < d := u0.trans_le du
  have D0 : 0 < D := (Nat.pow_pos d0).trans_le ambientLo
  let γ := binaryGamma r d
  let ε := binaryEpsilon r d
  let rounds := binaryRounds r d
  let P := (binaryPrecision r d : ℝ)
  let L := (binaryScale d : ℝ)
  let cap := ⌊(1+(γ : ℝ)/2)*(d : ℝ)⌋₊
  have P0 : 0 < P := Nat.cast_pos.mpr (binaryPrecision_pos r d)
  have L1 : 1 ≤ L := by
    change (1 : ℝ) ≤ (binaryScale d : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (binaryScale_pos d)
  have L0 : 0 < L := by linarith only [L1]
  have pIdentity : P = A*L^(2*G) := binaryPrecision_cast r d
  have capLe : cap ≤ 2*d := binarySlotCap_le r d
  have capReal : ((4*cap : Nat) : ℝ) ≤ 8*(d : ℝ) := by
    have ce : (cap : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast capLe
    push_cast
    linarith only [ce]
  have overlapNow : 200000*P^2 ≤ (d : ℝ) := by simpa only [pow_zero, mul_one] using overlap d dv
  obtain ⟨h, hInit, heights⟩ := exists_binary_height_schedule r d d0 overlapNow
  let g (i : Nat) := (gammaAt 4 γ ε i : ℝ)
  let w (i : Nat) := conflictAt 1 ε i
  have estimates (i : Nat) (hi : i < rounds) := by
    obtain ⟨_, step, _, count, tol⟩ := heights i hi
    have count' : localCountBound 4 (h i : ℝ) (w i : ℝ) ≤ B*L^(8*G)*(d : ℝ) := by
      refine count.trans ?_
      change 14*P*(d : ℝ) ≤ B*L^(8*G)*(d : ℝ)
      rw [pIdentity, ← mul_assoc 14 A]
      change (B*L^(2*G))*(d : ℝ) ≤ (B*L^(8*G))*(d : ℝ)
      have p : L^(2*G) ≤ L^(8*G) := pow_le_pow_right₀ L1 (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p B0.le) (Nat.cast_nonneg d)
    have tol' : (T/L^(8*G))*(d : ℝ) ≤ oneRoundTolerance 4 (h i : ℝ) (g i) (ε : ℝ) (w i : ℝ) := by
      have eq : T/L^(8*G) = 1/(12800000000*P^4) := by
        rw [pIdentity, mul_pow, ← pow_mul L, show 2*G*4 = 8*G by omega]
        dsimp only [T]
        rw [div_div, mul_assoc]
      rw [eq]
      exact tol
    exact scales d du step.height_pos step.conflict_nonneg count' tol' capReal
  have rts : 0 < rounds := by
    change 0 < binaryRounds r d
    unfold binaryRounds binaryTime timeMultiplier
    exact Nat.mul_pos (Nat.mul_pos (by omega) (binaryScale_pos _)) (Nat.mul_pos (by decide) (binaryPrecision_pos r d))
  have initial := estimates 0 rts
  obtain ⟨_, ε0, εhalf, _, _⟩ := binary_calibration r d
  have stay : 0 ≤ 1-ε/2 := by
    have h : (0 : ℝ) ≤ 1-(ε : ℝ)/2 := by linarith only [εhalf]
    exact_mod_cast h
  let plan : SequentialPlan 4 2 (4*cap) rowSize cap 1 := {
    rounds := rounds
    h := h
    w := w
    gamma := g
    epsilon := ε
    cutoff := (binaryScale d)^2
    theta := 1/(d : ℝ)^(40+2)
    prob := binaryFailure d
    V := binaryRowVariance d D
    error := binaryRowError r d D
    epsilon_pos := Rat.cast_pos.mp ε0
    stay_nonneg := stay
    admissible := fun i hi => (heights i hi).1
    step := fun i hi => (heights i hi).2.1
    bands := fun i hi => (heights i hi).2.2.1
    cutoff_min := initial.1
    mixed_le := initial.2.1
    exception := fun i hi => (estimates i hi).2.2.1
    large := fun i hi => (estimates i hi).2.2.2.1
    degree_failure := fun i hi => by rw [binary_failure_cast]; exact (estimates i hi).2.2.2.2
    V_pos := by
      have : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr D0
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d0
      unfold binaryRowVariance
      positivity
    error_pos := binary_row_error_pos r d D D0
    V_bound := binary_row_variance_bound rowBound capLe
    row_failure := rowTail d dz D ambientLo
    local_lemma := binary_local_lemma_budget huge ambientHi rowBound capLe }
  refine ⟨plan, hInit, ?_, ?_, ?_⟩
  · change (gammaAt 4 γ ε 0 : ℝ) = (γ : ℝ)
    simp only [gammaAt, pow_zero, mul_one]
  · change 0 ≤ conflictAt 1 ε 0
    simp only [conflictAt, pow_zero, mul_one, zero_le_one]
  · change (1-(ε : ℝ)/2)^rounds*(rowSize : ℝ) + binaryRowError r d D/((ε : ℝ)/2) ≤ (D : ℝ)/L^r
    rw [binary_row_error_normalized]
    have rowCast : (rowSize : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr rowBound
    have product : (1-(ε : ℝ)/2)^rounds*(rowSize : ℝ) ≤ 1/(2*L^r)*(D : ℝ) :=
      mul_le_mul (binary_survival r d d2) rowCast (Nat.cast_nonneg rowSize)
        (one_div_nonneg.mpr (mul_nonneg (by norm_num) (pow_nonneg L0.le _)))
    change (1-(ε : ℝ)/2)^rounds*(rowSize : ℝ) + (D : ℝ)/(2*L^r) ≤ (D : ℝ)/L^r
    exact combine_half_bounds (L := L^r) product

end
end WeakTotalColoring.Talagrand.NibbleConcentration
