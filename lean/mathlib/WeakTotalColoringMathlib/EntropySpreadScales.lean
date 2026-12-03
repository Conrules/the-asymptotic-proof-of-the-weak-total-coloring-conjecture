import WeakTotalColoringMathlib.EntropySpread
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.EntropyReplay

noncomputable section

private theorem log2_growth_of_polynomial {D W r C : Nat} (D0 : 0 < D) (W0 : 0 < W)
    (Csmall : C ≤ D) (power : W ≤ C*D^r) :
    W.log2+1 ≤ (r+2)*(D.log2+1) := by
  have capacity : W ≤ D^(r+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact power.trans (Nat.mul_le_mul_right _ Csmall)
  have bits : D < 2^(D.log2+1) := (Nat.log2_lt D0.ne').mp (Nat.lt_succ_self _)
  have bound : W < 2^((D.log2+1)*(r+1)) := by
    rw [pow_mul]
    exact capacity.trans_lt (Nat.pow_lt_pow_left bits (by omega))
  have logBound := (Nat.log2_lt W0.ne').mpr bound
  calc
    _ ≤ (D.log2+1)*(r+1) := by omega
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)

/-- Polynomial hypotheses for the dyadic entropy argument, with natural
exponents after choosing a common scale. The strict power gaps allow
rounding, fixed constants, and the logarithmic number of bins. -/
theorem eventually_entropy_spread_parameters (w m ell q a Cw Cm Cu : Nat)
    (scoreGap : w+3 ≤ ell) (recordGap : m+3 ≤ ell+q) (choiceGap : 1 ≤ q) :
    ∃ D₀ : Nat, ∀ D ≥ D₀, ∀ W L M U Q : Nat,
      0 < W → W ≤ Cw*D^w → M ≤ Cm*D^m → D^ell ≤ L →
      U ≤ Cu*D^a → D^q ≤ Q →
      ∃ B J : Nat, 1 ≤ B ∧ 8*B < Q ∧
        2*W ≤ L/(W.log2+1) ∧ 12*M ≤ B*(L/(W.log2+1)) ∧
        J*(2*W) ≤ L/(W.log2+1) ∧ U ≤ 2^(J+1) := by
  obtain ⟨Dl, _, logGate⟩ :=
    eventually_log2_succ_pow_le_degree (w+2 : ℝ) (by positivity) 1
  obtain ⟨DU, _, localGate⟩ :=
    eventually_log2_succ_pow_le_degree (a+2 : ℝ) (by positivity) 1
  let first := max (max 9 Cu) (max (2*Cw) (12*Cm))
  let gate := max first (max Dl DU)
  refine ⟨gate, ?_⟩
  intro D large W L M U Q W0 Wbound Mbound Lbound Ubound Qbound
  have hFirst : first ≤ D := (le_max_left _ _).trans large
  have hDl : Dl ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans large)
  have hDu : DU ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans large)
  have h9 : 9 ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hFirst)
  have hCu : Cu ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hFirst)
  have hW : 2*Cw ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hFirst)
  have hM : 12*Cm ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hFirst)
  have Dpos : 0 < D := by omega
  have basePositive (r : Nat) : 1 ≤ D^r := Nat.one_le_pow r D Dpos
  have logNat : (w+2)*(D.log2+1) ≤ D := by
    have h := logGate D hDl
    simp only [pow_one] at h
    exact_mod_cast h
  have bins : W.log2+1 ≤ D :=
    (log2_growth_of_polynomial Dpos W0 (by omega) Wbound).trans logNat
  have portion : D^(ell-1) ≤ L/(W.log2+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ ≤ D^(ell-1)*D := Nat.mul_le_mul_left _ bins
      _ = D^ell := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ ell)]
      _ ≤ _ := Lbound
  let B := D^(q-1)
  have budget : 8*B < Q := by
    have short : 8*B < D*B := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos Dpos)
    have prod : D*B = D^q := by
      dsimp [B]
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel choiceGap]
    exact (short.trans_eq prod).trans_le Qbound
  have fits : D*(2*W) ≤ L/(W.log2+1) := by
    calc
      _ ≤ D*(2*(Cw*D^w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Wbound)
      _ = (2*Cw)*D^(w+1) := by rw [pow_succ]; ring
      _ ≤ D*D^(w+1) := Nat.mul_le_mul_right _ hW
      _ = D^(w+2) := (Nat.mul_comm _ _).trans (pow_succ D (w+1)).symm
      _ ≤ D^(ell-1) := Nat.pow_le_pow_right Dpos (by omega)
      _ ≤ _ := portion
  have supply : 12*M ≤ B*(L/(W.log2+1)) := by
    calc
      _ ≤ 12*(Cm*D^m) := Nat.mul_le_mul_left _ Mbound
      _ = (12*Cm)*D^m := by ring
      _ ≤ D*D^m := Nat.mul_le_mul_right _ hM
      _ = D^(m+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ D^((q-1)+(ell-1)) := Nat.pow_le_pow_right Dpos (by omega)
      _ = B*D^(ell-1) := by rw [pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ portion
  have localSmall : U ≤ 2^(D+1) := by
    by_cases U0 : U=0
    · simp [U0]
    have logNat : (a+2)*(D.log2+1) ≤ D := by
      have h := localGate D hDu
      simp only [pow_one] at h
      exact_mod_cast h
    have logU := (log2_growth_of_polynomial Dpos (Nat.pos_of_ne_zero U0) hCu Ubound).trans logNat
    have two : U < 2^(U.log2+1) := (Nat.log2_lt U0).mp (Nat.lt_succ_self _)
    exact two.le.trans (Nat.pow_le_pow_right (by decide) (logU.trans (Nat.le_succ _)))
  refine ⟨B, D, basePositive _, budget, ?_, supply, fits, localSmall⟩
  have basic : 2*W ≤ D*(2*W) := by
    simpa using Nat.mul_le_mul_right (2*W) (Nat.one_le_of_lt Dpos)
  exact basic.trans fits

end
end WeakTotalColoring.EntropyReplay
