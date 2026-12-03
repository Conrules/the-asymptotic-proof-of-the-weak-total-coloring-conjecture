import WeakTotalColoringMathlib.ExponentialPowerTails
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.OptionTable

noncomputable section

theorem inverse_pow_antitone {R : ℝ} (large : 1 ≤ R) {a b : Nat} (order : a ≤ b) :
    1 / R^b ≤ 1 / R^a :=
  div_le_div_of_nonneg_left zero_le_one (pow_pos (zero_lt_one.trans_le large) _) (pow_le_pow_right₀ large order)

theorem three_inverse_power_le {R : ℝ} (large : 8 ≤ R) {k power : Nat} (order : k+1 ≤ power) :
    3*(1/R^power) ≤ 1/R^k := by
  have R0 : 0 < R := by linarith
  have R1 : 1 ≤ R := by linarith
  rw [mul_one_div]
  apply (div_le_div_iff₀ (pow_pos R0 _) (pow_pos R0 _)).mpr
  rw [one_mul]
  calc
    _ ≤ R*R^k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg R0.le _)
    _ = R^(k+1) := by rw [pow_succ]; ring
    _ ≤ R^power := pow_le_pow_right₀ R1 order

private theorem pow_times_inverse_le_one {R : ℝ} (large : 1 ≤ R) {a b : Nat} (order : a ≤ b) :
    R^a * (1/R^b) ≤ 1 := by
  have R0 : 0 < R := zero_lt_one.trans_le large
  rw [mul_one_div]
  exact (div_le_one (pow_pos R0 _)).mpr (pow_le_pow_right₀ large order)

theorem narrowing_cap_exponential_at_power {R D N V : ℝ} (power : Nat) (large : 8 ≤ R)
    (D0 : 0 ≤ D) (degrees : D ≤ R^16) (count : 0 ≤ N ∧ N ≤ D)
    (closure : 0 ≤ V ∧ V ≤ D*(2*D)^2)
    (tail : 2*Real.exp (-R) ≤ 1/R^(49+power)) :
    (N+V)*Real.exp ((1/8 : ℝ)*2*(Real.exp 1-1) - (R+1)) ≤ 1/R^power := by
  have R0 : 0 < R := by linarith
  have R1 : 1 ≤ R := by linarith
  have D3 : D*(2*D)^2 ≤ 4*R^48 := by
    have m := pow_le_pow_left₀ D0 degrees 3
    rw [← pow_mul] at m
    change D^3 ≤ R^48 at m
    nlinarith only [m]
  have countBound : N+V ≤ R^49 := by
    have smallPow : R^16 ≤ R^48 := pow_le_pow_right₀ R1 (by decide)
    have lower := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ R by linarith) (pow_nonneg R0.le 48)
    have lower' : 5*R^48 ≤ R^49 := lower.trans_eq (by ring)
    linarith only [lower', count.2, degrees, closure.2, D3, smallPow]
  have eThree : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x := 1) (n := 4) (by norm_num) (by norm_num) (by decide)
    exact h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have rate : (1/8 : ℝ)*2*(Real.exp 1-1) - (R+1) ≤ -R := by linarith only [eThree]
  have base : Real.exp (-R) ≤ 1/R^(49+power) := by linarith only [tail, Real.exp_nonneg (-R)]
  calc
    _ ≤ R^49 * Real.exp (-R) :=
      mul_le_mul countBound (Real.exp_le_exp.mpr rate) (Real.exp_nonneg _) (by positivity)
    _ ≤ R^49 * (1/R^(49+power)) := mul_le_mul_of_nonneg_left base (by positivity)
    _ = _ := by
      rw [pow_add, ← mul_div_assoc]
      exact mul_div_mul_left _ _ (pow_pos R0 49).ne'

theorem narrowing_cap_exponential {R D N V : ℝ} (large : 8 ≤ R)
    (D0 : 0 ≤ D) (degrees : D ≤ R^16) (count : 0 ≤ N ∧ N ≤ D)
    (closure : 0 ≤ V ∧ V ≤ D*(2*D)^2)
    (tail : 2*Real.exp (-R) ≤ 1/R^649) :
    (N+V)*Real.exp ((1/8 : ℝ)*2*(Real.exp 1-1) - (R+1)) ≤ 1/R^600 :=
  narrowing_cap_exponential_at_power 600 large D0 degrees count closure tail

/-- A single growing scale provides explicit power-error bounds for
local statistics, with freely chosen probability power. -/
theorem narrowing_local_tail_scales_at_power {R N β bad : ℝ} (power : Nat) (powerLarge : 16 ≤ power) (large : 8 ≤ R)
    (N0 : 0 ≤ N) (size : N ≤ R^16) (beta0 : 0 < β)
    (bad0 : 0 ≤ bad) (badSmall : bad ≤ 1/R^(power+power))
    (expSmall : 2*Real.exp (-R) ≤ 1/R^power) :
    let z := β*R^12
    let t := 1/R^power
    let K := β*(4*R+8)
    let B := 4*(N+1)*(R+1)
    z + 2*(β*N)*(bad+t) ≤ β*R^13 ∧
      2*Real.exp (-(z^2)/(2*(K^2*B+K*z))) + bad/t + bad ≤ 3*(1/R^power) := by
  let z := β*R^12
  let t := 1/R^power
  let K := β*(4*R+8)
  let B := 4*(N+1)*(R+1)
  have R0 : 0 < R := by linarith
  have R1 : 1 ≤ R := by linarith
  have t0 : 0 < t := by dsimp [t]; positivity
  have small : 1/R^(power+power) ≤ t := inverse_pow_antitone R1 (Nat.le_add_left power power)
  have Nbad : N*(bad+t) ≤ 2 := by
    have b := badSmall.trans small
    calc
      _ ≤ R^16*(t+t) := mul_le_mul size (add_le_add b le_rfl)
        (add_nonneg bad0 t0.le) (pow_nonneg R0.le _)
      _ = 2*(R^16*t) := by ring
      _ ≤ 2*1 := mul_le_mul_of_nonneg_left (pow_times_inverse_le_one R1 powerLarge) (by norm_num)
      _ = _ := by ring
  have sizeShift : z + 2*(β*N)*(bad+t) ≤ β*R^13 := by
    have pp : 1 ≤ R^12 := one_le_pow₀ R1
    have products : 5*R^12 ≤ R^13 := by
      calc
        _ ≤ R*R^12 := mul_le_mul_of_nonneg_right (by linarith only [large]) (pow_nonneg R0.le _)
        _ = _ := by ring
    calc
      _ = β*(R^12 + 2*(N*(bad+t))) := by dsimp [z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Nbad, pp, products]) beta0.le
  have k0 : 0 < K := by dsimp [K]; positivity
  have z0 : 0 < z := by dsimp [z]; positivity
  have B0 : 0 < B := by dsimp [B]; positivity
  have Bbound : B ≤ 16*R^17 := by
    have Nbound : N+1 ≤ 2*R^16 := by linarith only [size, one_le_pow₀ R1 (n := 16)]
    have Rbound : R+1 ≤ 2*R := by linarith
    calc
      _ = 4*((N+1)*(R+1)) := by dsimp [B]; ring
      _ ≤ 4*((2*R^16)*(2*R)) := mul_le_mul_of_nonneg_left
        (mul_le_mul Nbound Rbound (by positivity) (by positivity)) (by norm_num)
      _ = _ := by ring
  have Kbound : K ≤ 8*β*R := by
    dsimp [K]
    calc
      _ ≤ β*(8*R) := mul_le_mul_of_nonneg_left (by linarith only [large]) beta0.le
      _ = _ := by ring
  have q1 : K^2*B ≤ 1024*β^2*R^19 := by
    calc
      _ ≤ (8*β*R)^2*(16*R^17) :=
        mul_le_mul (pow_le_pow_left₀ k0.le Kbound 2) Bbound B0.le (by positivity)
      _ = _ := by ring
  have q2 : K*z ≤ 8*β^2*R^19 := by
    have powComp : R^13 ≤ R^19 := pow_le_pow_right₀ R1 (by decide)
    calc
      _ ≤ (8*β*R)*z := mul_le_mul_of_nonneg_right Kbound z0.le
      _ = 8*β^2*R^13 := by dsimp [z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left powComp (by positivity)
  have denominator : 0 < 2*(K^2*B+K*z) := by positivity
  have exponent : R ≤ z^2/(2*(K^2*B+K*z)) := by
    apply (le_div_iff₀ denominator).mpr
    have scale : (2064 : ℝ) ≤ R^4 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 8 by norm_num) large 4
      norm_num at h ⊢
      linarith only [h]
    calc
      _ ≤ R*(2064*β^2*R^19) := mul_le_mul_of_nonneg_left (by linarith only [q1,q2]) R0.le
      _ = (β^2*R^20)*2064 := by ring
      _ ≤ (β^2*R^20)*(R^4) := mul_le_mul_of_nonneg_left scale (by positivity)
      _ = _ := by dsimp [z]; ring
  have expBound : 2*Real.exp (-(z^2)/(2*(K^2*B+K*z))) ≤ t := by
    have negative : -(z^2)/(2*(K^2*B+K*z)) ≤ -R := by rw [neg_div]; linarith only [exponent]
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr negative) (by norm_num : (0 : ℝ) ≤ 2)
    exact h.trans expSmall
  have reciprocal : bad/t ≤ t := by
    apply (div_le_iff₀ t0).mpr
    exact badSmall.trans_eq (by
      dsimp [t]
      rw [pow_add, div_mul_div_comm, one_mul])
  change (z + 2*(β*N)*(bad+t) ≤ β*R^13) ∧
    (2*Real.exp (-(z^2)/(2*(K^2*B+K*z))) + bad/t + bad ≤ 3*t)
  exact ⟨sizeShift,by linarith only [expBound, reciprocal, badSmall.trans small]⟩

theorem narrowing_local_tail_scales {R N β bad : ℝ} (large : 8 ≤ R)
    (N0 : 0 ≤ N) (size : N ≤ R^16) (beta0 : 0 < β)
    (bad0 : 0 ≤ bad) (badSmall : bad ≤ 1/R^600)
    (expSmall : 2*Real.exp (-R) ≤ 1/R^649) :
    let z := β*R^12
    let t := 1/R^300
    let K := β*(4*R+8)
    let B := 4*(N+1)*(R+1)
    z + 2*(β*N)*(bad+t) ≤ β*R^13 ∧
      2*Real.exp (-(z^2)/(2*(K^2*B+K*z))) + bad/t + bad ≤ 1/R^192 := by
  have R1 : 1 ≤ R := by linarith
  have exactScale := narrowing_local_tail_scales_at_power 300 (by decide) large N0 size beta0 bad0 badSmall
    (expSmall.trans (inverse_pow_antitone R1 (by decide : 300 ≤ 649)))
  exact ⟨exactScale.1, exactScale.2.trans (three_inverse_power_le large (by decide))⟩

end

end WeakTotalColoring.OptionTable

