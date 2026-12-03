import WeakTotalColoringMathlib.NeutralScales
import Mathlib.Data.Rat.Cast.Order

namespace WeakTotalColoring.NeutralSelection

noncomputable section

def activationProbability (D A : Nat) : Rat := 1/((logScale D : Nat):Rat)^A

theorem activationProbability_range (D A : Nat) :
    0 < activationProbability D A ∧ activationProbability D A ≤ 1 := by
  have h : (1:Rat) ≤ (logScale D : Nat) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le D.log2))
  have power : (1:Rat) ≤ ((logScale D : Nat):Rat)^A := one_le_pow₀ h
  constructor
  · unfold activationProbability
    positivity
  · unfold activationProbability
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using power)

theorem activationProbability_real (D A : Nat) :
    (activationProbability D A : ℝ) = 1/((logScale D : Nat):ℝ)^A := by
  push_cast [activationProbability]
  rfl

/-- The polylogarithmic cap on equal-missing vertices is small at the
neutral activation probability as soon as its exponent exceeds four. -/
theorem eventually_neutral_activation (A C : Nat) (long : 5 ≤ A) :
    ∃ D₀ : Nat, ∀ D ≥ D₀, ∀ K ≤ C*(logScale D)^4,
      ((K:ℝ)+1)*(activationProbability D A : ℝ) ≤ 1/100 ∧ K ≤ D := by
  obtain ⟨D₁,_,gate⟩ := eventually_log2_succ_pow_le_degree (C:ℝ) (by positivity) 4
  let threshold := 100*(C+1)
  refine ⟨max D₁ (2^threshold), ?_⟩
  intro D large K bound
  have dNat : 0 < D := (Nat.pow_pos (by decide : 0 < 2)).trans_le ((le_max_right _ _).trans large)
  have logNat := (Nat.le_log2 dNat.ne').mpr ((le_max_right _ _).trans large)
  let ell : ℝ := logScale D
  have one : (1:ℝ) ≤ ell := by
    dsimp only [ell]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le D.log2))
  have pos : 0 < ell := zero_lt_one.trans_le one
  have cutoff : (100:ℝ)*((C:ℝ)+1) ≤ ell := by
    dsimp only [ell]
    exact_mod_cast (show threshold ≤ logScale D from logNat.trans (Nat.le_succ _))
  have k : (K:ℝ) ≤ (C:ℝ)*ell^4 := by
    dsimp only [ell]
    exact_mod_cast bound
  have k' : (K:ℝ)+1 ≤ ((C:ℝ)+1)*ell^4 := by
    have h : (1:ℝ) ≤ ell^4 := one_le_pow₀ one
    linarith only [k,h]
  have byDegree : (C:ℝ)*ell^4 ≤ D := by
    simpa only [ell,logScale,Nat.cast_add,Nat.cast_one] using gate D ((le_max_left _ _).trans large)
  refine ⟨?_, ?_⟩
  · rw [activationProbability_real]
    change ((K:ℝ)+1)*(1/ell^A) ≤ _
    calc
      _ ≤ (((C:ℝ)+1)*ell^4)*(1/ell^A) := mul_le_mul_of_nonneg_right k' (by positivity)
      _ ≤ (((C:ℝ)+1)*ell^4)*(1/ell^5) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one long)
      _ = ((C:ℝ)+1)/ell := by field_simp [pos.ne']
      _ ≤ _ := (div_le_iff₀ pos).mpr (by linarith only [cutoff])
  · exact_mod_cast (k.trans byDegree)

theorem neutral_dependency_small (D K : Nat) (large : 100 ≤ D) (few : K ≤ D) :
    4*(1/(D:Rat)^6)*((((2*D*(2*K+1))*((D+1)*(2*D+1)) : Nat):Rat)+1) ≤ 1 := by
  have D1 : 1 ≤ D := by omega
  have sphere : 2*K+1 ≤ 3*D := by omega
  have set : (2*D*(2*K+1))*((D+1)*(2*D+1)) ≤ 36*D^4 := by
    calc
      _ ≤ (2*D*(3*D))*((2*D)*(3*D)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ sphere)
        (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have Dpos : 0 < (D:Rat) := by exact_mod_cast (show 0 < D by omega)
  have four : (1:Rat) ≤ (D:Rat)^4 :=
    one_le_pow₀ (by exact_mod_cast D1)
  have two : (148:Rat) ≤ (D:Rat)^2 := by
    have lower : (100:Rat) ≤ (D:Rat) := by exact_mod_cast large
    have hp := pow_le_pow_left₀ (show (0:Rat) ≤ 100 by decide) lower 2
    norm_num at hp
    linarith only [hp]
  have coeff : (((2*D*(2*K+1))*((D+1)*(2*D+1)) : Nat):Rat) ≤ 36*(D:Rat)^4 := by
    exact_mod_cast set
  have bound : (4:Rat)*((((2*D*(2*K+1))*((D+1)*(2*D+1)) : Nat):Rat)+1) ≤ (D:Rat)^6 := by
    calc
      _ ≤ (148:Rat)*(D:Rat)^4 := by linarith only [four,coeff]
      _ ≤ (D:Rat)^2*(D:Rat)^4 := mul_le_mul_of_nonneg_right two (by positivity)
      _ = _ := by rw [← pow_add]
  have rewrite : (4:Rat)*(1/(D:Rat)^6)*((((2*D*(2*K+1))*((D+1)*(2*D+1)) : Nat):Rat)+1) =
      (4:Rat)*((((2*D*(2*K+1))*((D+1)*(2*D+1)) : Nat):Rat)+1)/((D:Rat)^6) := by ring
  rw [rewrite]
  apply (div_le_iff₀ (pow_pos Dpos _)).mpr
  simpa only [one_mul] using bound

end
end WeakTotalColoring.NeutralSelection
