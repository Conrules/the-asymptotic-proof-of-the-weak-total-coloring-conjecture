import WeakTotalColoringMathlib.OptionExposureBudget
import WeakTotalColoringMathlib.OptionExposureLipschitz

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

theorem coordinate_narrowing_mass (event : A.NarrowingDraw → Prop) :
    (independentTrials (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).toReal.mass
      (fun ω => event (A.readNarrowingDraw ω)) =
    (A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors).toReal.mass event := by
  rw [real_mass_as_rat, real_mass_as_rat]
  unfold FiniteProbability.mass
  exact congrArg (fun q : ℚ => (q : ℝ))
    (A.expectation_coordinate_narrowing p0 p1 acceptance heads colors
      (fun x => if decide (event x) then 1 else 0))

theorem narrowingLaw_proposal_expectation (f : A.Outcome → ℚ) :
    (A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors).expectation
      (fun ω => f ω.proposals.1) = (A.proposalLaw p p0 p1).expectation f := by
  unfold narrowingLaw acceptanceRound
  simp only [expectation_map, expectation_product, expectation_const]

theorem coordinate_raw_proposal_mass (event : A.Outcome → Prop) :
    (independentTrials (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).toReal.mass
      (fun ω => event (A.decodedOffers ω)) =
    (A.proposalLaw p p0 p1).toReal.mass event := by
  change ((independentTrials (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).toReal.mass
    (fun ω => event (A.readNarrowingDraw ω).proposals.1)) = _
  rw [A.coordinate_narrowing_mass p0 p1 acceptance heads colors (fun ω => event ω.proposals.1)]
  rw [real_mass_as_rat, real_mass_as_rat]
  unfold FiniteProbability.mass
  exact congrArg (fun q : ℚ => (q : ℝ))
    (A.narrowingLaw_proposal_expectation p0 p1 acceptance heads colors (fun w => if decide (event w) then 1 else 0))

/-- The actual narrowing statistic concentrates under its real four-block
product law. The exposure budget and the two-outcome Lipschitz constant
use only the test size, proposal cap and maximum summand weight. -/
theorem narrowing_statistic_tail (J : Graph (Fin n)) (test : NarrowingTest n q)
    (small : p ≤ 1/4) (headBound : ∀ y, A.headLoad y ≤ 1)
    (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)
    (cap : Nat) {β : ℚ} (βpos : 0 < β)
    (weights : ∀ e ∈ A.testedOptions J test, 0 ≤ A.testWeight test e ∧ A.testWeight test e ≤ β)
    (z t : ℝ) (z0 : 0 < z) (t0 : 0 < t) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
    let X := fun ω => A.statistic J ω test
    let N := (A.testedOptions J test).card
    let M := (β : ℝ) * (N : ℝ)
    let K := (β : ℝ) * (4 * (cap : ℝ) + 8)
    let B := 4 * ((N : ℝ) + 1) * ((cap : ℝ) + 1)
    let bad := (A.proposalLaw p p0 p1).toReal.mass (fun ω => ¬ A.NarrowingGood J test cap ω)
    Q.toReal.mass (fun ω => z + 2 * M * (bad + t) ≤ |(X ω : ℝ) - (Q.expectation X : ℝ)|) ≤
      2 * Real.exp (-(z ^ 2) / (2*(K^2 * B + K*z))) + bad/t + bad := by
  let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
  let trials := A.narrowCoordinateTrials p0 p1 acceptance heads colors
  let P := independentTrials trials
  let plan := A.narrowingExposurePlan J test trials
  let X := fun ω => A.statistic J ω test
  let Y := fun ω => X (A.readNarrowingDraw ω)
  let N := (A.testedOptions J test).card
  let M := β * (N : ℚ)
  let K := β * (4*(cap : ℚ)+8)
  let B : ℝ := 4*((N : ℝ)+1)*((cap : ℝ)+1)
  let valid := fun ω => A.NarrowingGood J test cap (A.decodedOffers ω)
  let supported := fun ω => ∃ w : ℚ, (ω,w) ∈ P.support ∧ 0 < w
  let good := fun ω => valid ω ∧ supported ω
  have base : plan.law = P := posterior_nil _ _
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have K0 : 0 < K := by dsimp [K]; positivity
  have B0 : 0 < B := by dsimp [B]; positivity
  have bound : plan.law.AlmostSure (fun ω => |Y ω| ≤ M) := by
    intro entry _ _
    have range := A.statistic_range J test (A.readNarrowingDraw entry.1) βpos.le weights
    change |A.statistic J (A.readNarrowingDraw entry.1) test| ≤ M
    rw [abs_of_nonneg range.1]
    exact range.2
  have stable (a : A.RoundCoordinates) (ga : good a) (b : A.RoundCoordinates) (gb : good b) :
      |Y a - Y b| ≤ K * hammingDistance a b :=
    A.narrowingStatistic_lipschitz_on_good J test a b βpos.le weights ga.1 gb.1
  have determines (a : A.RoundCoordinates) (ga : good a) (b : A.RoundCoordinates) (_ : good b)
      (consistent : transcriptEvent (plan.terminalTranscript a) b = true) : Y b = Y a := by
    obtain ⟨w,member,positive⟩ := ga.2
    have eq := A.narrowingExposurePlan_terminal J test trials a member positive
    change plan.terminalTranscript a = _ at eq
    rw [eq] at consistent
    exact A.narrowingReadHistory_determines J test a b consistent
  have budget : plan.law.toReal.AlmostSure (fun ω => good ω → (plan.hitBudget ω : ℝ) ≤ B) := by
    intro entry _ _ hg
    obtain ⟨w,member,positive⟩ := hg.2
    have b := A.narrowingExposure_budget J test p0 p1 acceptance heads colors small headBound colorBound
      entry.1 member positive cap hg.1
    change (plan.hitBudget entry.1 : ℝ) ≤ 4*((N : ℝ)+1)*((cap : ℝ)+1)
    exact_mod_cast b
  have badSame : plan.law.toReal.mass (fun ω => ¬good ω) =
      (A.proposalLaw p p0 p1).toReal.mass (fun ω => ¬A.NarrowingGood J test cap ω) := by
    rw [base, ← A.coordinate_raw_proposal_mass p0 p1 acceptance heads colors]
    unfold RealFiniteProbability.mass
    apply P.toReal.expectation_congr_of_almostSure
    rw [almostSure_toReal]
    intro row hm hw
    have yes : supported row.1 := ⟨row.2,by cases row; simpa using hm,hw⟩
    simp [good, valid, yes]
  have means : plan.law.expectation Y = Q.expectation X := by
    rw [base]
    exact A.expectation_coordinate_narrowing p0 p1 acceptance heads colors X
  have result := plan.statistic_abs_tail Y good M K M0 K0 bound stable determines B z t B0 z0 t0 budget
  dsimp only at result
  rw [badSame, means, base] at result
  have extracted := A.coordinate_narrowing_mass p0 p1 acceptance heads colors
    (fun ω => z + 2*(M : ℝ)*((A.proposalLaw p p0 p1).toReal.mass
      (fun a => ¬A.NarrowingGood J test cap a)+t) ≤ |(X ω : ℝ)-(Q.expectation X : ℝ)|)
  change P.toReal.mass _ = _ at extracted
  change P.toReal.mass (fun ω => z + 2*(M : ℝ)*((A.proposalLaw p p0 p1).toReal.mass
    (fun a => ¬A.NarrowingGood J test cap a)+t) ≤ |(X (A.readNarrowingDraw ω) : ℝ)-(Q.expectation X : ℝ)|) ≤ _ at result
  rw [extracted] at result
  simpa only [M,K,B, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using result

end

end WeakTotalColoring.OptionTable

