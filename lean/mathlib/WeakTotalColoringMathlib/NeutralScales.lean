import WeakTotalColoringMathlib.DegreeScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.NeutralSelection

noncomputable section

abbrev logScale (D : Nat) : Nat := D.log2+1

private theorem neutralDenominator_le (D R u z : ℝ) (D1 : 1 ≤ D)
    (rowCap : R ≤ 2*D) (u1 : 1 ≤ u) (zCap : z ≤ D) :
    2*(R*u*(2*u)^2+1+2*u*z) ≤ 22*D*u^3 := by
  have u0 : 0 ≤ u := zero_le_one.trans u1
  have D0 : 0 ≤ D := zero_le_one.trans D1
  have uThree : u ≤ u^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ u1 (by decide : 1 ≤ (3:Nat)))
  have drift : 2*u*z ≤ 2*D*u^3 := by
    calc
      _ ≤ 2*u*D := mul_le_mul_of_nonneg_left zCap (by positivity)
      _ = 2*D*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left uThree (by positivity)
  have variation : R*u*(2*u)^2 ≤ 8*D*u^3 := by
    calc
      _ = R*(4*u^3) := by ring
      _ ≤ (2*D)*(4*u^3) := mul_le_mul_of_nonneg_right rowCap (by positivity)
      _ = _ := by ring
  have constant : (1:ℝ) ≤ D*u^3 := one_le_mul_of_one_le_of_one_le D1 (one_le_pow₀ u1)
  linarith only [drift,variation,constant]

private theorem neutralRate_bound (a : Nat) (D ell C u z denominator : ℝ)
    (D0 : 0 < D) (ell0 : 0 < ell) (u0 : 0 ≤ u) (denom0 : 0 < denominator)
    (cap : u ≤ C*ell^4) (variation : denominator ≤ 22*D*u^3)
    (power : 154*10^6*C^3*ell^(a+a+13) ≤ D)
    (margin : D/(1000*ell^a) ≤ z) :
    7*ell ≤ z^2/denominator := by
  apply (le_div_iff₀ denom0).mpr
  let p := ell^a
  have p0 : 0 < p := by dsimp [p]; positivity
  have factored : 154*10^6*C^3*ell^13*p^2 ≤ D := by
    apply le_trans _ power
    dsimp [p]
    rw [pow_add ell (a+a), pow_add ell a]
    ring_nf
    exact le_rfl
  calc
    _ ≤ 7*ell*(22*D*u^3) := mul_le_mul_of_nonneg_left variation (by positivity)
    _ ≤ 7*ell*(22*D*(C*ell^4)^3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 cap _) (by positivity))
        (by positivity)
    _ = ((154*10^6*C^3*ell^13*p^2)*D)/((1000*p)^2) := by field_simp [p0.ne']; ring
    _ ≤ (D*D)/((1000*p)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right factored D0.le) (sq_nonneg _)
    _ = (D/(1000*p))^2 := by rw [div_pow,pow_two D]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) margin _

/-- Sampling with an inverse polylogarithmic probability gives a
summable tail for every block and head test. -/
theorem eventually_neutral_tail (A C : Nat) :
    ∃ D₀ : Nat, ∀ D ≥ D₀, ∀ K R : Nat, K ≤ C*(logScale D)^4 → R ≤ 2*D →
      ∀ μ : ℝ, (D : ℝ)/(10*((logScale D : Nat):ℝ)^A) ≤ μ → μ ≤ 2*(D:ℝ) →
      let z := 0.01*μ
      let swing : ℝ := ((2*(2*K+1) : Nat) : ℝ)
      2*Real.exp (-(z^2)/(2*((R*(2*K+1) : Nat)*swing^2+1+swing*z))) ≤ 1/(D:ℝ)^6 := by
  let C' : ℝ := 2*(C:ℝ)+1
  obtain ⟨D₁, _, gate⟩ := eventually_log2_succ_pow_le_degree
    (154*10^6*C'^3) (by dsimp [C']; positivity) (A+A+13)
  refine ⟨max D₁ 2, ?_⟩
  intro D large K R crowd rowCap μ lower upper
  let d : ℝ := D
  let ell : ℝ := logScale D
  let u : ℝ := ((2*K+1:Nat):ℝ)
  let z := (0.01:ℝ)*μ
  let denom : ℝ := 2*((R:ℝ)*u*(2*u)^2+1+2*u*z)
  have dNat : 2 ≤ D := (le_max_right _ _).trans large
  have dOne : (1:ℝ) ≤ d := by
    dsimp only [d]
    exact_mod_cast (show 1 ≤ D by omega)
  have dPos : 0 < d := zero_lt_one.trans_le dOne
  have eOne : (1:ℝ) ≤ ell := by
    dsimp only [ell]
    exact_mod_cast (show 1 ≤ logScale D by unfold logScale; omega)
  have ePos : 0 < ell := zero_lt_one.trans_le eOne
  have uOne : (1:ℝ) ≤ u := by
    dsimp only [u]
    exact_mod_cast (show 1 ≤ 2*K+1 by omega)
  have u0 : 0 ≤ u := zero_le_one.trans uOne
  have uCap : u ≤ C'*ell^4 := by
    have h : (K:ℝ) ≤ (C:ℝ)*ell^4 := by
      dsimp only [ell]
      exact_mod_cast crowd
    have eFour : (1:ℝ) ≤ ell^4 := one_le_pow₀ eOne
    simp only [u,C',Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    nlinarith only [h,eFour]
  have zLower : d/(1000*ell^A) ≤ z := by
    have eq : d/(1000*ell^A) = (0.01:ℝ)*(d/(10*ell^A)) := by
      field_simp [ePos.ne']
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left lower (by norm_num)
  have z0 : 0 ≤ z := (div_pos dPos (by positivity)).le.trans zLower
  have zCap : z ≤ d := by linarith only [upper, dPos, show z = 0.01*μ from rfl]
  have dEnough : 154*10^6*C'^3*ell^(A+A+13) ≤ d := by
    simpa only [ell,logScale,Nat.cast_add,Nat.cast_one] using gate D ((le_max_left _ _).trans large)
  have denom0 : 0 < denom := by dsimp only [denom]; positivity
  have rCap : (R:ℝ) ≤ 2*d := by
    dsimp only [d]
    exact_mod_cast rowCap
  have ratio := neutralRate_bound A d ell C' u z denom dPos ePos u0 denom0 uCap
    (neutralDenominator_le d R u z dOne rCap uOne zCap)
    dEnough zLower
  have dPosNat : 0 < D := by omega
  have tail : Real.exp (-(z^2)/denom) ≤ 1/d^7 := by
    rw [neg_div]
    exact exp_neg_le_inverse_power_of_degree dPosNat 7
      (by simpa only [ell,logScale,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using ratio)
  have main : 2*Real.exp (-(z^2)/denom) ≤ 1/d^6 := by
    calc
      _ ≤ 2*(1/d^7) := mul_le_mul_of_nonneg_left tail (by norm_num)
      _ = (2/d)*(1/d^6) := by rw [pow_succ d 6]; field_simp [dPos.ne']
      _ ≤ _ := by
        have dTwo : (2:ℝ) ≤ d := by
          dsimp only [d]
          exact_mod_cast dNat
        have one : 2/d ≤ 1 := (div_le_div_of_nonneg_right dTwo dPos.le).trans_eq (div_self dPos.ne')
        exact mul_le_of_le_one_left (by positivity) one
  simpa only [z,denom,u,Nat.cast_mul,Nat.cast_ofNat] using main

end
end WeakTotalColoring.NeutralSelection
