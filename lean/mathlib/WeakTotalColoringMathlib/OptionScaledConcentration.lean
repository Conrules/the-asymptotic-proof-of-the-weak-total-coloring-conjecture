import WeakTotalColoringMathlib.OptionNarrowingRealization
import WeakTotalColoringMathlib.OptionTailScales

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def statisticMaxWeight (L : Nat) : NarrowingTest n q → ℚ
  | .source _ => 1
  | .head _ | .color _ _ => 1 / (L : ℚ)

theorem statisticMaxWeight_pos (L : Nat) (positive : 0 < L) (test : NarrowingTest n q) :
    0 < statisticMaxWeight L test := by
  have h : (0 : ℚ) < L := by exact_mod_cast positive
  cases test <;> simp [statisticMaxWeight, h]

theorem testWeight_le_max {L : Nat} (positive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length) (test : NarrowingTest n q) (e : A.Id) :
    0 ≤ A.testWeight test e ∧ A.testWeight test e ≤ statisticMaxWeight L test := by
  have w0 : 0 ≤ A.weight e := by unfold weight; positivity
  have w1 := A.option_weight_le_inverse positive sizes e
  cases test
  · norm_num [testWeight, statisticMaxWeight]
  · exact ⟨w0,w1⟩
  · exact ⟨w0,w1⟩

/-- At a dyadic or integer scale with degree bounded by its sixteenth
power, all local narrowing failures have one common inverse-power bound. -/
theorem scaled_narrowing_statistic_tail_at_power (J : Graph (Fin n))
    {R D : Nat} (power : Nat) (powerLarge : 16 ≤ power) (large : 8 ≤ R) (scale : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (headCap : ∀ y, A.headLoad y ≤ 1) (colorCap : ∀ x c, A.conflictLoad J x c ≤ 1)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) (test : NarrowingTest n q) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance (1/8) (by norm_num) (by norm_num)) heads colors
    Q.mass (fun ω => A.narrowingDeviationBad J (p := 1/8) (by norm_num) (by norm_num)
      acceptance heads colors (R^14) (1/(R : ℚ)) (1/(R : ℚ)) test (A.statistic J ω test)) ≤ 3*(1/(R : ℚ)^power) := by
  let Q := A.narrowingLaw (A.acceptanceRound acceptance (1/8) (by norm_num) (by norm_num)) heads colors
  let X := fun ω => A.statistic J ω test
  let N := (A.testedOptions J test).card
  let V := (A.touchedCompetitors J (A.testedAcceptances J test)).card
  let L := R^14
  let β := statisticMaxWeight L test
  let z := (β : ℝ)*(R : ℝ)^12
  let u := 1/(R : ℝ)^power
  let P := A.proposalLaw (1/8) (by norm_num) (by norm_num)
  let bad := P.toReal.mass (fun ω => ¬A.NarrowingGood J test R ω)
  have RR : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have l0 : 0 < L := pow_pos (show 0 < R by omega) _
  have β0 : 0 < β := statisticMaxWeight_pos L l0 test
  have βR0 : 0 < (β : ℝ) := by exact_mod_cast β0
  have nLe : (N : ℝ) ≤ D := by exact_mod_cast A.testedOptions_card_le_degrees J test dG dJ
  have vLe : (V : ℝ) ≤ (D : ℝ)*(2*(D : ℝ))^2 := by
    exact_mod_cast A.touchedCompetitors_card_le J test dG dJ
  have bad0 : 0 ≤ bad := P.toReal.mass_nonneg _
  have badSmall : bad ≤ 1/(R : ℝ)^(power+power) := by
    have raw := A.narrowing_good_exception_le J headCap colorCap test
      (p := 1/8) (by norm_num) (by norm_num) 1 zero_le_one R
    have applyScale := narrowing_cap_exponential_at_power (power+power)
      (by exact_mod_cast large : (8 : ℝ) ≤ R) (Nat.cast_nonneg D)
      (by exact_mod_cast scale : (D : ℝ) ≤ (R : ℝ)^16)
      ⟨Nat.cast_nonneg N,nLe⟩ ⟨Nat.cast_nonneg V,vLe⟩ expSmall
    apply raw.trans
    push_cast
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    simpa only [N,V,one_mul, show (1/8 : ℝ)*2=1/4 by norm_num] using applyScale
  have expForLocal := expSmall.trans (inverse_pow_antitone (show (1 : ℝ) ≤ R by linarith only [(show (8 : ℝ) ≤ R by exact_mod_cast large)]) (show power ≤ 49+(power+power) by omega))
  have shift := narrowing_local_tail_scales_at_power power powerLarge
    (by exact_mod_cast large : (8 : ℝ) ≤ R) (Nat.cast_nonneg N)
    (nLe.trans (by exact_mod_cast scale)) βR0 bad0 badSmall expForLocal
  dsimp only at shift
  have βTol :
      (β : ℝ)*(R : ℝ)^13 =
        ((roundingTolerance L (1/(R : ℚ)) (1/(R : ℚ)) test : ℚ) : ℝ) := by
    have Rn : (R : ℝ) ≠ 0 := RR.ne'
    cases test <;>
      simp only [β, L, statisticMaxWeight, roundingTolerance, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_div, Rat.cast_one, Rat.cast_pow, Nat.cast_pow, one_mul] <;>
      rw [show (14 : Nat) = 13+1 by decide, pow_add] <;> field_simp [Rn]
  have tail := A.narrowing_statistic_tail (p := 1/8) (by norm_num) (by norm_num)
    acceptance heads colors J test (by norm_num) headCap colorCap R β0
    (fun e _ => A.testWeight_le_max l0 sizes test e) z u (by dsimp [z]; positivity) (by dsimp [u]; positivity)
  dsimp only at tail
  let region := fun ω : A.NarrowingDraw =>
    z + 2*((β : ℝ)*(N : ℝ))*(bad+u) ≤ |(X ω : ℝ) - (Q.expectation X : ℝ)|
  have actual : Q.toReal.mass region ≤ 3*(1/(R : ℝ)^power) := tail.trans shift.2
  change Q.mass (fun ω => A.narrowingDeviationBad J (p := 1/8) (by norm_num) (by norm_num)
    acceptance heads colors L (1/(R : ℚ)) (1/(R : ℚ)) test (X ω)) ≤ _
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← mass_toReal]
  push_cast
  apply (Q.toReal.mass_mono_of_event_imp (second := region) ?_).trans actual
  intro ω deviation
  have raw : roundingTolerance L (1/(R : ℚ)) (1/(R : ℚ)) test < |X ω - Q.expectation X| :=
    of_decide_eq_true deviation
  have converted :
      ((roundingTolerance L (1/(R : ℚ)) (1/(R : ℚ)) test : ℚ) : ℝ) <
        |(X ω : ℝ) - (Q.expectation X : ℝ)| := by exact_mod_cast raw
  change z + 2*((β : ℝ)*(N : ℝ))*(bad+u) ≤ _
  rw [← βTol] at converted
  exact shift.1.trans converted.le

theorem scaled_narrowing_statistic_tail (J : Graph (Fin n))
    {R D : Nat} (large : 8 ≤ R) (scale : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (headCap : ∀ y, A.headLoad y ≤ 1) (colorCap : ∀ x c, A.conflictLoad J x c ≤ 1)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^649)
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) (test : NarrowingTest n q) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance (1/8) (by norm_num) (by norm_num)) heads colors
    Q.mass (fun ω => A.narrowingDeviationBad J (p := 1/8) (by norm_num) (by norm_num)
      acceptance heads colors (R^14) (1/(R : ℚ)) (1/(R : ℚ)) test (A.statistic J ω test)) ≤
        1/(R : ℚ)^192 := by
  have main := A.scaled_narrowing_statistic_tail_at_power J 300 (by decide) large scale dG dJ sizes headCap colorCap expSmall acceptance heads colors test
  refine main.trans ?_
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact three_inverse_power_le (by exact_mod_cast large) (by decide)

end

end WeakTotalColoring.OptionTable

