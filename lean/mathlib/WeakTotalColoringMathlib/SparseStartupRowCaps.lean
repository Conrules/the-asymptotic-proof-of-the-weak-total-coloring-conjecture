import WeakTotalColoringMathlib.SparseStartupRowTails
import WeakTotalColoringMathlib.VirtualExposureGood
import WeakTotalColoringMathlib.StartupTrialMarginals
import Mathlib.Data.Rat.BigOperators

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
variable (timePositive : 0 < M) (priorityPositive : 0 < P)
variable (extra : (i : Fin n) → FiniteProbability (Fin (D+1) → Bool))
variable (target : Rat) (target0 : 0 ≤ target)

set_option hygiene false in
local notation "trial" => startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0
set_option hygiene false in
local notation "takeRaw" => rowExposureRaw (G := G) (D := D) (M := M) (P := P) bits

theorem rowExposure_colorMultiplicity_le (x : Fin n) (c : Fin (D+1)) :
    colorMultiplicity (rowExposureDesign (G := G) missing bits x) c ≤
      ((neighbors G x).filter (fun u => missing u = c)).card := by
  unfold colorMultiplicity rowExposureDesign
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨atImage,same⟩ := Finset.mem_filter.mp he
    obtain ⟨u,near,rfl⟩ := Finset.mem_image.mp atImage
    exact Finset.mem_filter.mpr ⟨near,same⟩
  · intro e he f hf eq
    exact Prod.ext eq ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

theorem startupTrial_inverse_palette_bound (D0 : 0 < D)
    (crossing : ∀ i, D ≤ 4*(crossingHeads G bits i).length) (i : Fin n) :
    1/((crossingHeads G bits i).length : ℝ) ≤ 4/(D : ℝ) := by
  have Dpos : (0 : ℝ) < D := by exact_mod_cast D0
  have len : (0 : ℝ) < (crossingHeads G bits i).length := by
    exact_mod_cast (show 0 < (crossingHeads G bits i).length by have h := crossing i; omega)
  apply (div_le_div_iff₀ len Dpos).mpr
  simpa only [one_mul,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (crossing i)

/-- The cap exception for an actual startup row is bounded independently
of the ambient number of graph vertices. -/
theorem rowCapGood_startup_failure_mass (regular : G.Regular D) (x : Fin n) {K : Nat}
    (D2 : 2 ≤ D) (small : K+1 ≤ D)
    (missingCap : ∀ y c, ((neighbors G y).filter (fun u => missing u = c)).card ≤ K)
    (crossing : ∀ i, D ≤ 4*(crossingHeads G bits i).length)
    (power : Nat) (logEnough : 4*(power+5) ≤ D.log2+1) :
    let J := virtualExposureCap D (K+1)
    (independentTrials trial).toReal.mass (fun ω => ¬ rowCapGood old missing bits x (D*J) J ω) ≤
      1/(D : ℝ)^power := by
  let design := rowExposureDesign (G := G) missing bits x
  let U := K+1
  let J := virtualExposureCap D U
  have D0 : 0 < D := by omega
  have Dpos : (0 : ℝ) < D := by exact_mod_cast D0
  have divCast : ((4/(D : Rat) : Rat) : ℝ) = 4/(D : ℝ) := by push_cast; rfl
  have reciprocal (i : Fin n) := startupTrial_inverse_palette_bound bits D0 crossing i
  obtain ⟨head,colors⟩ := startupTrials_exposure_marginals old R missing bits nonempty timePositive
    priorityPositive extra target target0 (ρ := 4/(D : Rat)) (fun i => by rw [divCast]; exact reciprocal i)
  have direct : design.direct.card ≤ D*U := (rowExposure_direct_card_le missing bits x regular
    (fun y => missingCap y (missing y))).trans_eq (Nat.mul_comm _ _)
  have headCount : design.heads.card ≤ D := rowExposure_heads_card_le missing bits x regular
  have colorCount : design.colors.card ≤ D := rowExposure_colors_card_le missing bits x regular
  have headCap : design.heads.card ≤ D*U := headCount.trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (show 1 ≤ U by dsimp only [U]; omega))
  have colorMultiplicityBound (c : Fin (D+1)) : colorMultiplicity design c ≤ U :=
    (rowExposure_colorMultiplicity_le missing bits x c).trans ((missingCap x c).trans (Nat.le_succ _))
  have costs := design.primary_mass_sum_le old bits takeRaw trial (fun y => (regular y).le)
    (by positivity : 0 ≤ (4/(D : Rat))) head colors
  have realCosts := (Rat.cast_le (K := ℝ)).mpr costs
  push_cast [Rat.cast_sum] at realCosts
  have clean : (D : ℝ)*(4/(D : ℝ)) = 4 := by field_simp
  rw [clean] at realCosts
  have budget : ∑ i, ((trial i).mass (design.primaryTest old bits takeRaw i) : ℝ) ≤
      ((32*D*U : Nat) : ℝ) := by
    have h₁ : (design.direct.card : ℝ) ≤ (D : ℝ)*(U : ℝ) := by exact_mod_cast direct
    have h₂ : (design.heads.card : ℝ) ≤ D := by exact_mod_cast headCount
    have h₃ : (design.colors.card : ℝ) ≤ D := by exact_mod_cast colorCount
    have U1 : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by dsimp only [U]; omega)
    have mul := mul_le_mul_of_nonneg_left U1 Dpos.le
    push_cast
    linarith only [realCosts,h₁,h₂,h₃,mul]
  have every (i : Fin n) (k : ProposalKey n D) :
      (trial i).toReal.mass (coordinateKey old bits takeRaw i k) ≤ 4/(D : ℝ) := by
    cases k with
    | inl c => exact (startupTrials_rawColor_mass_le old R missing bits nonempty timePositive
        priorityPositive extra target target0 i c).trans (reciprocal i)
    | inr y => exact (startupTrials_rawHead_mass_le old R missing bits nonempty timePositive
        priorityPositive extra target target0 i y).trans (reciprocal i)
  have failure := goodVirtualExposure_failure_mass old bits takeRaw design trial regular D0 U (power+5)
    (by dsimp only [U]; omega) logEnough direct headCap colorMultiplicityBound budget every
  have counted := testedProposalKeys_card_le design regular
  have atMost : (testedProposalKeys (G := G) design).card+1 ≤ D^5 := by
    have peak : design.direct.card+D*(design.heads.card+design.colors.card) ≤ 3*D^2 := by
      calc
        _ ≤ D*U + D*(D+D) := Nat.add_le_add direct
          (Nat.mul_le_mul_left _ (Nat.add_le_add headCount colorCount))
        _ ≤ D*D + D*(D+D) := Nat.add_le_add (Nat.mul_le_mul_left _ small) le_rfl
        _ = _ := by ring
    have low : D+2 ≤ D^3 := by
      have h : 2*D ≤ D*D := Nat.mul_le_mul_right _ D2
      have j : D*D ≤ D^3 := by
        rw [pow_succ,pow_two]
        exact Nat.le_mul_of_pos_right _ D0
      omega
    have d4 : 4 ≤ D^2 := Nat.pow_le_pow_left D2 2
    calc
      _ ≤ D+1+D*(3*D^2)+1 := Nat.add_le_add_right (counted.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ peak) _)) _
      _ = D+2+3*D^3 := by ring
      _ ≤ 4*D^3 := by omega
      _ ≤ _ := by rw [show D^5 = D^2*D^3 by rw [← pow_add]]; exact Nat.mul_le_mul_right _ d4
  change (independentTrials trial).toReal.mass (fun ω => ¬ design.Good old bits takeRaw (D*J) J ω) ≤ _
  refine failure.trans ?_
  have numerator : (((testedProposalKeys (G := G) design).card+1 : Nat) : ℝ) ≤ (D : ℝ)^5 := by
    exact_mod_cast atMost
  refine (div_le_div_of_nonneg_right numerator (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

end
end WeakTotalColoring.SparseStartup
