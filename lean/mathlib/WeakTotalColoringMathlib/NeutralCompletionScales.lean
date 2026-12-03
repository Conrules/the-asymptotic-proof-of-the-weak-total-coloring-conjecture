import WeakTotalColoringMathlib.RainbowMatchingScales
import WeakTotalColoringMathlib.DyadicDegreeScale
import WeakTotalColoringMathlib.Section5CutScales

namespace WeakTotalColoring.DenseAssignments

open NeutralSelection Rainbow.CutSampling ColorCut
noncomputable section

abbrev denseNeutralActivationExponent : Nat := 8

def finalWidth (D scale Cw : Nat) : Nat := Cw*(dyadicDegreeRoot D scale)^(scale-20)

def finalReplayBudget (D scale : Nat) : Nat := (dyadicDegreeRoot D scale)^(scale-2)

def finalBoundaryBudget (D scale Cm : Nat) : Nat := Cm*(dyadicDegreeRoot D scale)^(2*scale-400)

def initialWideError (D J : Nat) : ℝ :=
  (D : ℝ)/(logScale D : ℝ)^(denseNeutralActivationExponent*J+3)

structure NeutralCompletionMargins (D scale J C Cw : Nat) : Prop where
  eligibility : 12*(C*finalReplayBudget D scale*cutMissingCap 12000016 D +
    C*finalReplayBudget D scale + C*finalReplayBudget D scale) ≤ D
  earlierLoss :
    (((2*C+Cw+1)*finalReplayBudget D scale : Nat) : ℝ) ≤
      (matchingTolerance D denseNeutralActivationExponent J : ℝ)*(D : ℝ)/2000
  wideLoss :
    initialWideError D J ≤ (matchingTolerance D denseNeutralActivationExponent J : ℝ)*(D : ℝ)/2000

/-- The slowly shrinking matching tolerance absorbs all polynomially
sublinear errors and the leading wide-column loss. The eligibility
loss multiplied by twelve is below the degree, leaving at least
three quarters of the rows eligible when the row count is at least
one third of the degree. -/
theorem eventually_neutral_completion_margins (scale J C Cw : Nat) (size : 401 ≤ scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, NeutralCompletionMargins D scale J C Cw := by
  have scalePos : 0 < scale := by omega
  have gap : scale-2 < scale := by omega
  let eligibilityConstant := 12*C*(12000016+2)
  let errorConstant := 2*C+Cw+1
  let j := denseNeutralActivationExponent*J
  obtain ⟨U,U0,eligibleGate⟩ := eventually_log2_power_le_dyadicDegreeRoot scale eligibilityConstant 4 scalePos
  obtain ⟨V,_,errorGate⟩ := eventually_log2_power_le_dyadicDegreeRoot scale (2000*errorConstant) j scalePos
  let main := max U (max V (2^2000))
  refine ⟨main, U0.trans_le (Nat.le_max_left ..), ?_⟩
  intro D large
  have first : U ≤ D := (Nat.le_max_left _ _).trans large
  have second : V ≤ D := (Nat.le_max_left _ _).trans ((Nat.le_max_right U _).trans large)
  have third : 2^2000 ≤ D := (Nat.le_max_right V _).trans ((Nat.le_max_right U _).trans large)
  have D0 := U0.trans_le first
  let r := dyadicDegreeRoot D scale
  let log := logScale D
  let P := finalReplayBudget D scale
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have rBand : r^scale ≤ D := (dyadicDegreeRoot_power_bounds D0 scalePos).1
  have L1 : 1 ≤ log := Nat.succ_le_succ (Nat.zero_le _)
  have L1R : (1 : ℝ) ≤ (log : ℝ) := by exact_mod_cast L1
  have bigLog : 2000 ≤ log := ((Nat.le_log2 D0.ne').mpr third).trans (Nat.le_succ _)
  have bigLogR : (2000 : ℝ) ≤ (log : ℝ) := by exact_mod_cast bigLog
  have rootBudget {z : Nat} (cap : z ≤ r) : z*P ≤ D :=
    (scaled_dyadic_power_le r0 cap gap).trans rBand
  have eligible : eligibilityConstant*log^4*P ≤ D := rootBudget (eligibleGate D first)
  have errors : (2000*errorConstant)*log^j*P ≤ D := rootBudget (errorGate D second)
  have Dnonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have L4 : 1 ≤ log^4 := Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one L1)
    have count : 12000016*log^4+2 ≤ (12000016+2)*log^4 := by
      rw [Nat.add_mul]
      omega
    change 12*(C*P*(12000016*log^4)+C*P+C*P) ≤ D
    calc
      _ = (12*C*(12000016*log^4+2))*P := by ring
      _ ≤ (12*C*((12000016+2)*log^4))*P :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)
      _ = eligibilityConstant*log^4*P := by dsimp only [eligibilityConstant]; ring
      _ ≤ _ := eligible
  · have L0 : (0 : ℝ) < (log : ℝ) := by linarith only [L1R]
    have scaled : (2000*(errorConstant : ℝ))*(log : ℝ)^j*(P : ℝ) ≤ (D : ℝ) := by exact_mod_cast errors
    have divide : ((errorConstant*P : Nat) : ℝ) ≤ (D : ℝ)/(2000*(log : ℝ)^j) := by
      apply (le_div_iff₀ (by positivity)).mpr
      push_cast
      nlinarith only [scaled]
    rw [matchingTolerance_real]
    calc
      _ ≤ (D : ℝ)/(2000*(log : ℝ)^j) := divide
      _ = _ := by
        change (D : ℝ)/(2000*(log : ℝ)^j) = (1/(log : ℝ)^j)*(D : ℝ)/2000
        ring
  · have L0 : (0 : ℝ) < (log : ℝ) := by linarith only [L1R]
    have cubed : (2000 : ℝ) ≤ (log : ℝ)^3 := bigLogR.trans
      (by simpa only [pow_one] using pow_le_pow_right₀ L1R (by decide : 1 ≤ (3 : Nat)))
    rw [matchingTolerance_real]
    change (D : ℝ)/(log : ℝ)^(j+3) ≤ (1/(log : ℝ)^j)*(D : ℝ)/2000
    calc
      _ = (D : ℝ)/((log : ℝ)^j*(log : ℝ)^3) := by rw [pow_add]
      _ ≤ (D : ℝ)/((log : ℝ)^j*2000) := div_le_div_of_nonneg_left Dnonneg (by positivity)
        (mul_le_mul_of_nonneg_left cubed (by positivity))
      _ = _ := by ring

end
end WeakTotalColoring.DenseAssignments
