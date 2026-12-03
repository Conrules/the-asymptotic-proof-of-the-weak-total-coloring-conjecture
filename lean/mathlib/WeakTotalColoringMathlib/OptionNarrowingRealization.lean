import WeakTotalColoringMathlib.OptionNarrowingMeans
import WeakTotalColoringMathlib.OptionNarrowingLocalLemma
import WeakTotalColoringMathlib.OptionNarrowingRecurrence
import WeakTotalColoringMathlib.FiniteConditionalMeanTail
import WeakTotalColoringMathlib.OptionLocalConcentration

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

@[simp] theorem source_statistic (ω : A.NarrowingDraw) (x : Fin n) :
    A.statistic J ω (.source x) = ((A.twoTestIndices J ω x).length : ℚ) := by
  unfold statistic
  change (∑ e ∈ A.sourceOptions x, if A.testFlag J ω (.source x) e then 1 else 0) = _
  rw [A.sourceOptions_eq_map, Finset.sum_map, A.twoTestCount_eq]
  rfl

@[simp] theorem head_statistic (ω : A.NarrowingDraw) (y : Fin n) :
    A.statistic J ω (.head y) = A.headNumerator J ω y := by
  unfold statistic
  rw [A.headNumerator_eq_sum J]
  apply Finset.sum_congr rfl
  intro e _
  change (if A.testFlag J ω (.head y) e then A.weight e else 0) =
    (if A.testFlag J ω (.head y) e then 1 else 0) * A.weight e
  split <;> simp

@[simp] theorem color_statistic (ω : A.NarrowingDraw) (x : Fin n) (c : Fin q) :
    A.statistic J ω (.color x c) = A.colorNumerator J ω x c := by
  unfold statistic
  rw [A.colorNumerator_eq_sum J]
  apply Finset.sum_congr rfl
  intro e _
  change (if A.testFlag J ω (.color x c) e then A.weight e else 0) =
    (if A.testFlag J ω (.color x c) e then 1 else 0) * A.weight e
  split <;> simp

theorem headNumerator_range (ω : A.NarrowingDraw) (y : Fin n) :
    0 ≤ A.headNumerator J ω y ∧ A.headNumerator J ω y ≤ A.headLoad y := by
  unfold headNumerator headLoad
  have w0 (e : A.Id) : 0 ≤ A.weight e := by unfold weight; positivity
  exact ⟨Finset.sum_nonneg (fun e _ => w0 e),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => w0 e)⟩

def roundingTolerance (L : Nat) (trimming weightError : ℚ) : NarrowingTest n q → ℚ
  | .source _ => (L : ℚ)*trimming
  | .head _ | .color _ _ => weightError

variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

def narrowingDeviationBad (L : Nat) (trimming weightError : ℚ) (test : NarrowingTest n q) (value : ℚ) : Bool :=
  let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
  decide (roundingTolerance L trimming weightError test <
    |value - Q.expectation (fun ω => A.statistic J ω test)|)

/-- A sample avoiding the three narrowing deviations has the deterministic
allowances needed to trim its lists and continue the iteration. -/
theorem narrowingEstimates_of_deviations
    {L : Nat} {ρ r t penalty trimming error deterministicError weightError failure : ℚ}
    (size : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (trimNonneg : 0 ≤ trimming) (weightError0 : 0 ≤ weightError)
    (det0 : 0 ≤ deterministicError) (rhoLe : ρ ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ t)
    (sR0 : 0 < 1 - ρ * r) (sP0 : 0 ≤ 1 - ρ * t - penalty)
    (headAllowance : r*((1-ρ)*(1-ρ*t-penalty) + deterministicError/(1-ρ*r)) +
      2*weightError + r*failure/(1-ρ*r) ≤ r*(1-ρ*t-penalty)*(1-ρ+error))
    (colorAllowance : t*((1-ρ)*(1-ρ*r) + deterministicError) + weightError ≤
      t*(1-ρ*r)*(1-ρ+error))
    (headChance : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ y, Q.mass (fun ω => A.headSurvives J ω y) = 1-ρ*r)
    (bothChance : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ f, Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f) =
        (1-ρ*r)*(1-ρ*t-penalty))
    (headCorrelation : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        A.headSurvives J ω (A.head f)) - (1-ρ)*Q.mass (fun ω => A.headSurvives J ω (A.head f))| ≤ deterministicError)
    (bothCorrelation : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) -
        (1-ρ)*Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)| ≤ deterministicError)
    (tail : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ test, Q.mass (fun ω => A.narrowingDeviationBad J p0 p1 acceptance heads colors L
        trimming weightError test (A.statistic J ω test)) ≤ failure)
    (sample : A.NarrowingDraw)
    (good : ∀ test, A.narrowingDeviationBad J p0 p1 acceptance heads colors L trimming weightError
      test (A.statistic J sample test) = false) :
    A.NarrowingEstimates J sample ρ r t penalty trimming error := by
  let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
  let sR := 1-ρ*r
  let sP := 1-ρ*t-penalty
  have band (test : NarrowingTest n q) :
      |A.statistic J sample test - Q.expectation (fun ω => A.statistic J ω test)| ≤
        roundingTolerance L trimming weightError test := by
    have h := good test
    change decide (roundingTolerance L trimming weightError test <
      |A.statistic J sample test - Q.expectation (fun ω => A.statistic J ω test)|) = false at h
    exact le_of_not_gt (of_decide_eq_false h)
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    by_cases live : 0 < (A.row x).length
    · have h := (abs_le.mp (band (.source x))).1
      simp only [A.source_statistic, roundingTolerance] at h
      rw [A.twoTestCount_expectation J Q bothChance x] at h
      have enough : (L : ℚ)*trimming ≤ ((A.row x).length : ℚ)*trimming :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size x live) trimNonneg
      have room : ((A.row x).length : ℚ) * narrowingFactor ρ r t penalty trimming ≤
          ((A.twoTestIndices J sample x).length : ℚ) := by
        unfold narrowingFactor
        rw [mul_sub]
        linarith only [h, enough]
      exact (Nat.floor_le_floor room).trans_eq (Nat.floor_natCast _)
    · have empty : (A.row x).length = 0 := by omega
      simp [empty]
  · intro y _
    let event := fun a => A.headSurvives J a y
    have eventPos : 0 < Q.mass event := (headChance y).symm ▸ sR0
    let conditioned := Q.condition event eventPos
    let f := fun a => A.headNumerator J a y
    have hc : Q.mass (fun a => decide (weightError < |f a - Q.expectation f|)) ≤ failure := by
      have h := tail (.head y)
      change Q.mass (fun a => decide (roundingTolerance L trimming weightError (.head y) <
        |A.statistic J a (.head y) - Q.expectation (fun b => A.statistic J b (.head y))|)) ≤ failure at h
      simpa only [roundingTolerance, A.head_statistic] using h
    have range (a : A.NarrowingDraw) : 0 ≤ f a ∧ f a ≤ r :=
      ⟨(A.headNumerator_range J a y).1, (A.headNumerator_range J a y).2.trans (headCap y)⟩
    have shift := Q.expectation_le_condition_expectation_add_tail event eventPos f range weightError0 hc
    rw [show Q.mass event = sR from headChance y] at shift
    have μ : conditioned.expectation f ≤ r*((1-ρ)*sP + deterministicError/sR) :=
      A.headNumerator_conditional_expectation_le J Q sR0 rhoLe sP0 det0 y (headCap y)
        (headChance y) bothChance bothCorrelation
    have hi := (abs_le.mp (band (.head y))).2
    simp only [A.head_statistic, roundingTolerance] at hi
    have target : f sample ≤ r*((1-ρ)*sP+deterministicError/sR) +
        2*weightError + r*failure/sR := by
      change f sample - Q.expectation f ≤ weightError at hi
      linarith only [hi, shift, μ]
    exact target.trans headAllowance
  · intro x c
    have μ := A.colorNumerator_expectation_le J Q sR0.le rhoLe det0 x c (colorCap x c)
      headChance headCorrelation
    have hi := (abs_le.mp (band (.color x c))).2
    simp only [A.color_statistic, roundingTolerance] at hi
    exact (show A.colorNumerator J sample x c ≤ t*((1-ρ)*sR+deterministicError)+weightError by
      linarith only [hi, μ]).trans colorAllowance

/-- A simultaneous finite narrowing round follows from the local tail
bound and the three prescribed mean estimates. The explicit scalar
conditions specify how much load allowance is spent on the deviations. -/
theorem exists_narrowing_estimates_of_tail
    {L D : Nat} {ρ r t penalty trimming error deterministicError weightError failure : ℚ}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (size : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (trimNonneg : 0 ≤ trimming) (weightError0 : 0 ≤ weightError)
    (det0 : 0 ≤ deterministicError) (rhoLe : ρ ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ t)
    (sR0 : 0 < 1 - ρ * r) (sP0 : 0 ≤ 1 - ρ * t - penalty)
    (localLemma : 4*failure*((narrowingDependencyCap D q : ℚ)+1) ≤ 1)
    (headAllowance : r*((1-ρ)*(1-ρ*t-penalty) + deterministicError/(1-ρ*r)) +
      2*weightError + r*failure/(1-ρ*r) ≤ r*(1-ρ*t-penalty)*(1-ρ+error))
    (colorAllowance : t*((1-ρ)*(1-ρ*r) + deterministicError) + weightError ≤
      t*(1-ρ*r)*(1-ρ+error))
    (headChance : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ y, Q.mass (fun ω => A.headSurvives J ω y) = 1-ρ*r)
    (bothChance : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ f, Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f) =
        (1-ρ*r)*(1-ρ*t-penalty))
    (headCorrelation : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        A.headSurvives J ω (A.head f)) - (1-ρ)*Q.mass (fun ω => A.headSurvives J ω (A.head f))| ≤ deterministicError)
    (bothCorrelation : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) -
        (1-ρ)*Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)| ≤ deterministicError)
    (tail : let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
      ∀ test, Q.mass (fun ω => A.narrowingDeviationBad J p0 p1 acceptance heads colors L
        trimming weightError test (A.statistic J ω test)) ≤ failure) :
    ∃ sample : A.NarrowingDraw, A.NarrowingEstimates J sample ρ r t penalty trimming error := by
  let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
  let trials := A.narrowCoordinateTrials p0 p1 acceptance heads colors
  let bad := A.narrowingDeviationBad J p0 p1 acceptance heads colors L trimming weightError
  have ch (test : NarrowingTest n q) :
      (independentTrials trials).mass (fun ω => bad test (A.statistic J (A.readNarrowingDraw ω) test)) ≤ failure := by
    have eq := A.expectation_coordinate_narrowing p0 p1 acceptance heads colors
      (fun ω => if bad test (A.statistic J ω test) then 1 else 0)
    change (independentTrials trials).mass _ = Q.mass _ at eq
    rw [eq]
    exact tail test
  obtain ⟨ω, good⟩ := A.exists_avoiding_narrowing_stats J trials bad failure dG dJ localLemma ch
  let sample := A.readNarrowingDraw ω
  exact ⟨sample, A.narrowingEstimates_of_deviations J p0 p1 acceptance heads colors size
    trimNonneg weightError0 det0 rhoLe headCap colorCap sR0 sP0 headAllowance
    colorAllowance headChance bothChance headCorrelation bothCorrelation tail sample good⟩

end

end WeakTotalColoring.OptionTable

