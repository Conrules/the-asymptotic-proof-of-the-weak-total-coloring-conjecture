import WeakTotalColoringMathlib.DegreeScales
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

namespace WeakTotalColoring

/-- A common integer scale for the rational powers of the degree. -/
def dyadicDegreeRoot (D scale : Nat) : Nat := 2^(D.log2/scale)

theorem dyadicDegreeRoot_pos (D scale : Nat) : 0 < dyadicDegreeRoot D scale := by
  unfold dyadicDegreeRoot
  positivity

theorem dyadicDegreeRoot_power_bounds {D scale : Nat} (Dpos : 0 < D) (scalePos : 0 < scale) :
    (dyadicDegreeRoot D scale)^scale ≤ D ∧ D < 2^scale*(dyadicDegreeRoot D scale)^scale := by
  let exponent := D.log2
  let part := exponent/scale
  have lower : 2^exponent ≤ D := Nat.le_of_not_gt
    (fun h => Nat.lt_irrefl _ ((Nat.log2_lt Dpos.ne').mpr h))
  have upper : D < 2^(exponent+1) := (Nat.log2_lt Dpos.ne').mp (Nat.lt_succ_self _)
  change (2^part)^scale ≤ D ∧ D < 2^scale*(2^part)^scale
  rw [← pow_mul, ← pow_add]
  have split := Nat.div_add_mod exponent scale
  have rem := Nat.mod_lt exponent scalePos
  have mul_eq : scale*(exponent/scale) = part*scale := Nat.mul_comm _ _
  rw [mul_eq] at split
  exact ⟨(Nat.pow_le_pow_right (by decide) (by omega)).trans lower,
    upper.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem eventually_dyadicDegreeRoot_ge (scale R : Nat) (scalePos : 0 < scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, R ≤ dyadicDegreeRoot D scale := by
  refine ⟨2^(R*scale),by positivity, fun D hD => ?_⟩
  have positive : 0 < D := (Nat.pow_pos (by decide : 0 < 2)).trans_le hD
  have log := (Nat.le_log2 positive.ne').mpr hD
  have quotient : R ≤ D.log2/scale := (Nat.le_div_iff_mul_le scalePos).mpr log
  have power (n : Nat) : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have positive : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  exact (power R).trans (Nat.pow_le_pow_right (by decide) quotient)

theorem scaled_dyadic_power_le {base C a b : Nat}
    (positive : 0 < base) (coeff : C ≤ base) (lt : a < b) :
    C*base^a ≤ base^b := by
  calc
    _ ≤ base*base^a := Nat.mul_le_mul_right _ coeff
    _ = base^(a+1) := (Nat.mul_comm _ _).trans (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right positive lt

theorem eventually_log2_power_le_dyadicDegreeRoot (scale C k : Nat) (scalePos : 0 < scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, C*(D.log2+1)^k ≤ dyadicDegreeRoot D scale := by
  obtain ⟨D₀,positive,large⟩ := eventually_log2_succ_pow_le_degree
    ((2:ℝ)^scale*(C:ℝ)^scale) (by positivity) (k*scale)
  refine ⟨D₀,positive,fun D big => ?_⟩
  have upper := (dyadicDegreeRoot_power_bounds (positive.trans_le big) scalePos).2.le
  have h : (2:ℝ)^scale*(C:ℝ)^scale*((D.log2:ℝ)+1)^(k*scale) ≤
      (2:ℝ)^scale*(dyadicDegreeRoot D scale:ℝ)^scale :=
    (large D big).trans (by exact_mod_cast upper)
  rw [pow_mul, mul_assoc, ← mul_pow] at h
  have power := le_of_mul_le_mul_left h (show (0:ℝ)<2^scale by positivity)
  have root := le_of_pow_le_pow_left₀ (Nat.ne_of_gt scalePos)
    (Nat.cast_nonneg (dyadicDegreeRoot D scale)) power
  exact_mod_cast root

end WeakTotalColoring
