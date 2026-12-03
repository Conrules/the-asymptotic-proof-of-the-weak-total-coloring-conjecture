import WeakTotalColoringMathlib.OptionScaledRound
import WeakTotalColoringMathlib.OptionAuxiliaryLocalLemma

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def ScaledNarrowingCalibration.trials {J : Graph (Fin n)} {R : Nat} {r : ℚ}
    (law : A.ScaledNarrowingCalibration J R r) :=
  A.narrowCoordinateTrials scaledProposalRate_nonneg scaledProposalRate_le_one law.acceptance law.heads law.colors

def ScaledNarrowingCalibration.coreBad {J : Graph (Fin n)} {R : Nat} {r : ℚ}
    (law : A.ScaledNarrowingCalibration J R r) :=
  A.narrowingDeviationBad J scaledProposalRate_nonneg scaledProposalRate_le_one law.acceptance law.heads law.colors
    (R^14) (narrowingTrim R) (narrowingTrim R)

theorem ScaledNarrowingCalibration.coreTail {J : Graph (Fin n)} {R D : Nat} {r : ℚ}
    (law : A.ScaledNarrowingCalibration J R r)
    (power : Nat) (powerLarge : 16 ≤ power)
    (large : 8 ≤ R) (degree : D ≤ R^16) (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    (headCap : ∀ y, A.headLoad y ≤ 1) (colorCap : ∀ x c, A.conflictLoad J x c ≤ 1)
    (test : NarrowingTest n q) :
    (independentTrials (law.trials A)).mass
      (fun ω => law.coreBad A test (A.statistic J (A.readNarrowingDraw ω) test)) ≤ 3*(1/(R : ℚ)^power) := by
  let event := fun ω => law.coreBad A test (A.statistic J ω test)
  have eq := A.expectation_coordinate_narrowing scaledProposalRate_nonneg scaledProposalRate_le_one
    law.acceptance law.heads law.colors (fun ω => if event ω then 1 else 0)
  change (independentTrials (law.trials A)).mass (fun ω => event (A.readNarrowingDraw ω)) =
    (A.scaledNarrowingLaw law.acceptance law.heads law.colors).mass event at eq
  rw [eq]
  exact A.scaled_narrowing_statistic_tail_at_power J power powerLarge large degree dG dJ sizes headCap colorCap expSmall
    law.acceptance law.heads law.colors test

/-- The scaled round can also enforce auxiliary conditions determined by
coordinate scopes in the same probability experiment. -/
theorem exists_scaled_narrowing_round_with_auxiliary (J : Graph (Fin n))
    {R D rows columns : Nat} (power : Nat) (powerLarge : 300 ≤ power) (large : 8 ≤ R) (degree : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    {r : ℚ} (lower : 3/50 ≤ r) (top : r ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ r)
    (law : A.ScaledNarrowingCalibration J R r)
    {I : Type u} (extra : Finset I)
    (extraScope : I → Finset (Fin ((A.coinCount+n)+(A.coinCount+n))))
    (extraBad : I → A.RoundCoordinates → Bool)
    (readBound : ∀ t ∈ extra, (extraScope t).card ≤ rows)
    (columnBound : ∀ i, (extra.filter (fun t => i ∈ extraScope t)).card ≤ columns)
    (depends : ∀ t ∈ extra, FiniteProbability.DependsOn (extraBad t) (fun i => i ∈ extraScope t))
    (small : 4*(3*(1/(R : ℚ)^power))*
      ((((max (10*(D+1)^3) rows)*((2*D+1)^5*(q+2)+columns) : Nat) : ℚ)+1) ≤ 1)
    (extraTail : ∀ t ∈ extra, (independentTrials (law.trials A)).mass (extraBad t) ≤ 3*(1/(R : ℚ)^power)) :
    ∃ ω : A.RoundCoordinates, A.NarrowingEstimates J (A.readNarrowingDraw ω) narrowingRate r r
      (narrowingSlackPenalty R) (narrowingTrim R) (narrowingLoadError R) ∧
      (∀ t ∈ extra, extraBad t ω = false) := by
  obtain ⟨ω,core,aux⟩ := A.exists_avoiding_narrowing_with_auxiliary J (law.trials A) (law.coreBad A)
    extra extraScope extraBad dG dJ readBound columnBound depends small
    (law.coreTail A power (by omega) large degree dG dJ sizes expSmall (fun y => (headCap y).trans top)
      (fun x c => (colorCap x c).trans top)) extraTail
  have one : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have fixed := expSmall.trans (inverse_pow_antitone one (show 649 ≤ 49+(power+power) by omega))
  exact ⟨ω,A.estimates_of_scaled_narrowing J large degree dG dJ sizes fixed lower top headCap colorCap
    law (A.readNarrowingDraw ω) core,aux⟩

end

end WeakTotalColoring.OptionTable
