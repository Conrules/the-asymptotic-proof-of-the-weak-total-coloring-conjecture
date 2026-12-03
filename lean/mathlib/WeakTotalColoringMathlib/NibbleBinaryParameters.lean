import WeakTotalColoringMathlib.NibbleSchedule
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

def binaryScale (d : Nat) : Nat := Nat.log2 d + 1

def timeMultiplier (r : Nat) : Nat := 2*r+4

def binaryTime (r d : Nat) : Nat := timeMultiplier r * binaryScale (binaryScale d)

def binaryPrecision (r d : Nat) : Nat := (4*(binaryScale d)^2)^(84*timeMultiplier r)

def binaryGamma (r d : Nat) : Rat := 1/(400*(binaryPrecision r d : Rat))

def binaryEpsilon (r d : Nat) : Rat := 1/(4000000*(binaryPrecision r d : Rat))

def binaryRounds (r d : Nat) : Nat := binaryTime r d * (4000000*binaryPrecision r d)

theorem binaryScale_pos (d : Nat) : 0 < binaryScale d := Nat.succ_pos _

theorem binaryPrecision_pos (r d : Nat) : 0 < binaryPrecision r d := by
  have hd := binaryScale_pos d
  unfold binaryPrecision
  positivity

theorem binaryPrecision_cast (r d : Nat) :
    (binaryPrecision r d : ℝ) = (4 : ℝ)^(84*timeMultiplier r) *
      (binaryScale d : ℝ)^(2*(84*timeMultiplier r)) := by
  simp only [binaryPrecision, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_mul]

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h := (one_sub_exp_bounds (show (0 : ℝ) ≤ 1/2 by norm_num) le_rfl).2
  have half : (1 : ℝ) / 2 ≤ Real.exp (-(1/2 : ℝ)) := by norm_num at h ⊢; simpa using h
  rw [Real.exp_neg] at half
  have scaled := mul_le_mul_of_nonneg_right half (Real.exp_nonneg (1/2))
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at scaled
  have h2 : Real.exp (1/2 : ℝ) ≤ 2 := by linarith only [scaled]
  simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ)*(1/2)=1 by norm_num] using
    (pow_le_pow_left₀ (Real.exp_nonneg (1/2)) h2 2).trans (by norm_num : (2 : ℝ)^2 ≤ 4)

private theorem exp_binaryScale_upper {d : Nat} (d0 : 0 < d) :
    Real.exp (binaryScale d : ℝ) ≤ 4*(d : ℝ)^2 := by
  have power : (2 : ℝ)^Nat.log2 d ≤ (d : ℝ) := by exact_mod_cast Nat.log2_self_le d0.ne'
  calc
    _ = (Real.exp 1)^binaryScale d := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ)^binaryScale d := pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_four _
    _ = 4*((2 : ℝ)^Nat.log2 d)^2 := by
      unfold binaryScale
      rw [pow_succ, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) power _) (by norm_num)

theorem exp_binaryTime_upper (r d : Nat) :
    Real.exp (84*(binaryTime r d : ℝ)) ≤ (binaryPrecision r d : ℝ) := by
  have expand : 84*(binaryTime r d : ℝ) =
      ((84*timeMultiplier r : Nat) : ℝ)*(binaryScale (binaryScale d) : ℝ) := by
    push_cast [binaryTime]
    ring
  rw [expand, Real.exp_nat_mul]
  push_cast [binaryPrecision]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (exp_binaryScale_upper (binaryScale_pos d)) _

theorem binary_calibration (r d : Nat) :
    (0 : ℝ) < (binaryGamma r d : ℝ) ∧
    (0 : ℝ) < (binaryEpsilon r d : ℝ) ∧
    (binaryEpsilon r d : ℝ) ≤ 1/2 ∧
    10000*(binaryEpsilon r d : ℝ) = (binaryGamma r d : ℝ) ∧
    (binaryEpsilon r d : ℝ)*(binaryRounds r d : ℝ) = (binaryTime r d : ℝ) := by
  have P0 : (0 : ℝ) < (binaryPrecision r d : ℝ) := by exact_mod_cast binaryPrecision_pos r d
  have P1 : (1 : ℝ) ≤ (binaryPrecision r d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (binaryPrecision_pos r d)
  push_cast [binaryGamma, binaryEpsilon, binaryRounds]
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [P1]
  · field_simp
    ring
  · field_simp

theorem binary_exponent_bounds (r d : Nat) {i : Nat} (upto : i ≤ binaryRounds r d)
    {c : ℝ} (c0 : 0 ≤ c) (c84 : c ≤ 84) :
    Real.exp (c*(binaryEpsilon r d : ℝ)*(i : ℝ)) ≤ (binaryPrecision r d : ℝ) ∧
    1/(binaryPrecision r d : ℝ) ≤ Real.exp (-(c*(binaryEpsilon r d : ℝ)*(i : ℝ))) := by
  obtain ⟨_, e0, _, _, time⟩ := binary_calibration r d
  have i' : (i : ℝ) ≤ (binaryRounds r d : ℝ) := by exact_mod_cast upto
  have scale : c*(binaryEpsilon r d : ℝ)*(i : ℝ) ≤ 84*(binaryTime r d : ℝ) := by
    calc
      _ ≤ c*((binaryEpsilon r d : ℝ)*(binaryRounds r d : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i' e0.le) c0
      _ = c*(binaryTime r d : ℝ) := by rw [time]
      _ ≤ _ := mul_le_mul_of_nonneg_right c84 (Nat.cast_nonneg _)
  have upper := (Real.exp_le_exp.mpr scale).trans (exp_binaryTime_upper r d)
  exact ⟨upper, by
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) upper⟩

theorem binary_at_bounds (r d : Nat) {i : Nat} (upto : i ≤ binaryRounds r d) :
    let γ := binaryGamma r d
    let ε := binaryEpsilon r d
    let P := (binaryPrecision r d : ℝ)
    (γ : ℝ) ≤ (gammaAt 4 γ ε i : ℝ) ∧
    4*(gammaAt 4 γ ε i : ℝ) ≤ 1/100 ∧
    1/P ≤ (conflictAt 1 ε i : ℝ) ∧ (conflictAt 1 ε i : ℝ) ≤ 1 := by
  let γ := binaryGamma r d
  let ε := binaryEpsilon r d
  let P := (binaryPrecision r d : ℝ)
  obtain ⟨γ0, ε0, εhalf, _, _⟩ := binary_calibration r d
  have P0 : 0 < P := Nat.cast_pos.mpr (binaryPrecision_pos r d)
  have plus : 1 + 84*(ε : ℝ) ≤ Real.exp (84*(ε : ℝ)) := by
    linarith only [Real.add_one_le_exp (84*(ε : ℝ))]
  have power : (1+84*(ε : ℝ))^i ≤ P := calc
    _ ≤ (Real.exp (84*(ε : ℝ)))^i := pow_le_pow_left₀ (by positivity) plus _
    _ = Real.exp (84*(ε : ℝ)*(i : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := (binary_exponent_bounds r d upto (c := 84) (by norm_num) le_rfl).1
  have base : (0 : ℝ) ≤ 1-(ε : ℝ)/3 := by linarith only [εhalf]
  have lower : Real.exp (-(ε : ℝ)) ≤ 1-(ε : ℝ)/3 := by
    have small := one_sub_exp_bounds (show (0 : ℝ) ≤ (ε : ℝ)/3 by positivity)
      (show (ε : ℝ)/3 ≤ 1/2 by linarith only [εhalf])
    have sq := mul_nonneg ε0.le (show (0 : ℝ) ≤ 1/2-(ε : ℝ) by linarith only [εhalf])
    exact (Real.exp_le_exp.mpr (by nlinarith only [sq, ε0])).trans small.1
  have lowerPower : 1/P ≤ (1-(ε : ℝ)/3)^i := calc
    _ ≤ Real.exp (-(1*(ε : ℝ)*(i : ℝ))) :=
      (binary_exponent_bounds r d upto (c := 1) zero_le_one (by norm_num)).2
    _ = (Real.exp (-(ε : ℝ)))^i := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) lower _
  have γpow : (gammaAt 4 γ ε i : ℝ) = (γ : ℝ)*(1+84*(ε : ℝ))^i := by
    push_cast [gammaAt]
    norm_num
  have wpow : (conflictAt 1 ε i : ℝ) = (1-(ε : ℝ)/3)^i := by
    push_cast [conflictAt]
    simp
  change (γ : ℝ) ≤ (gammaAt 4 γ ε i : ℝ) ∧ _ ∧ _ ∧ _
  rw [γpow, wpow]
  refine ⟨le_mul_of_one_le_right γ0.le
    (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num) ε0.le))), ?_, lowerPower, ?_⟩
  · calc
      _ ≤ 4*((γ : ℝ)*P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left power γ0.le) (by norm_num)
      _ = _ := by
        push_cast [γ, binaryGamma]
        change 4*((1/(400*P))*P) = 1/100
        field_simp
        norm_num
  · exact pow_le_one₀ base (by linarith only [ε0])

theorem binary_survival (r d : Nat) (d2 : 2 ≤ d) :
    (1-(binaryEpsilon r d : ℝ)/2)^binaryRounds r d ≤ 1/(2*(binaryScale d : ℝ)^r) := by
  obtain ⟨_, ε0, εhalf, _, time⟩ := binary_calibration r d
  have L2 : 2 ≤ binaryScale d := by
    have dz : d ≠ 0 := by omega
    have log : 1 ≤ Nat.log2 d := Nat.le_of_not_gt (fun hh => Nat.not_lt_of_ge d2
      ((Nat.log2_lt dz).mp hh))
    exact Nat.succ_le_succ log
  have L2R : (2 : ℝ) ≤ (binaryScale d : ℝ) := by exact_mod_cast L2
  have enough : ((r+1 : Nat) : ℝ)*((Nat.log2 (binaryScale d) : ℝ)+1) ≤ (binaryTime r d : ℝ)/2 := by
    push_cast [binaryTime, timeMultiplier, binaryScale]
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.log2 (Nat.log2 d + 1))]
  have bound := exp_neg_le_inverse_power_of_degree (binaryScale_pos d) (r+1) enough
  calc
    _ ≤ (Real.exp (-(binaryEpsilon r d : ℝ)/2))^binaryRounds r d :=
      pow_le_pow_left₀ (by linarith only [εhalf])
        (by linarith only [Real.add_one_le_exp (-(binaryEpsilon r d : ℝ)/2)]) _
    _ = Real.exp (-((binaryTime r d : ℝ)/2)) := by
      rw [← Real.exp_nat_mul]
      rw [show (binaryRounds r d : ℝ)*(-(binaryEpsilon r d : ℝ)/2) =
        -((binaryEpsilon r d : ℝ)*(binaryRounds r d : ℝ)/2) by ring, time]
    _ ≤ _ := bound
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      rw [pow_succ]
      calc
        _ ≤ (binaryScale d : ℝ)^r*(binaryScale d : ℝ) :=
          by simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left L2R (by positivity : 0 ≤ (binaryScale d : ℝ)^r)

end
end WeakTotalColoring.Talagrand.NibbleConcentration
