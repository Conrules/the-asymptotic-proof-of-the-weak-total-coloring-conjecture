import Mathlib.Data.Rat.BigOperators
import WeakTotalColoringMathlib.IndependentBoundedSums
import WeakTotalColoringMathlib.OptionProposalRound
import WeakTotalColoringMathlib.StarPieceWeights
import WeakTotalColoringMathlib.IndependentIndicatorCount
import WeakTotalColoringMathlib.FiniteUniformMass

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def proposalScoreAt (coeff : A.Id → ℚ) (x : Fin n) : Option (Fin (A.row x).length) → ℚ
  | none => 0
  | some i => coeff ⟨x,i⟩

def proposalWeightedScore (coeff : A.Id → ℚ) (ω : A.Outcome) : ℚ :=
  ∑ x : Fin n, A.proposalScoreAt coeff x (ω x)

def acceptedWeightedScore (J : Graph (Fin n)) (coeff : A.Id → ℚ)
    (ω : A.Outcome × (A.Id → Bool)) : ℚ :=
  ∑ e : A.Id, if A.accepted J e ω then coeff e else 0

private theorem proposalScoreAt_eq_sum (coeff : A.Id → ℚ) (x : Fin n)
    (offer : Option (Fin (A.row x).length)) :
    A.proposalScoreAt coeff x offer =
      ∑ i : Fin (A.row x).length, (if offer = some i then 1 else 0) * coeff ⟨x,i⟩ := by
  cases offer with
  | none => simp [proposalScoreAt]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [proposalScoreAt]
    · intro j _ diff
      simp [Ne.symm diff]
    · simp

private theorem row_score_expectation (coeff : A.Id → ℚ) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : Fin n) :
    (rowProposal (A.row x).length p p0 p1).expectation (A.proposalScoreAt coeff x) =
      p * ∑ i : Fin (A.row x).length, A.weight ⟨x,i⟩ * coeff ⟨x,i⟩ := by
  rw [funext (A.proposalScoreAt_eq_sum coeff x)]
  rw [expectation_finset_sum]
  simp_rw [expectation_mul_right]
  have point (i : Fin (A.row x).length) :
      (rowProposal (A.row x).length p p0 p1).expectation (fun x => if x = some i then 1 else 0) =
        p * A.weight ⟨x,i⟩ := by
    have layout : (fun x => if x = some i then (1:ℚ) else 0) =
        fun x => if decide (x = some i) then 1 else 0 := by funext z; simp
    rw [layout, expectation_indicator, rowProposal_mass]
    unfold weight
    ring
  simp_rw [point, mul_assoc]
  rw [Finset.mul_sum]

theorem weighted_accepted_le_proposal (J : Graph (Fin n)) (coeff : A.Id → ℚ)
    (nonnegative : ∀ e, 0 ≤ coeff e) (ω : A.Outcome × (A.Id → Bool)) :
    A.acceptedWeightedScore J coeff ω ≤ A.proposalWeightedScore coeff ω.1 := by
  unfold acceptedWeightedScore proposalWeightedScore
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro x _
  rw [A.proposalScoreAt_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  cases hit : A.accepted J ⟨x,i⟩ ω
  · by_cases c : ω.1 x = some i <;> simp [c, nonnegative]
  · have raw : ω.1 x = some i :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
    simp [raw]

/-- Weighted proposal scores are independent across sources and have a bounded-sum upper tail. -/
theorem weighted_proposal_upper_tail (coeff : A.Id → ℚ)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    {B μ z : ℝ} (positiveB : 0 < B) (positiveMeanBound : 0 < μ) (positiveError : 0 < z)
    (coeffBound : ∀ e, 0 ≤ coeff e ∧ (coeff e : ℝ) ≤ B)
    (massBound : ((p : ℝ)*(∑ e : A.Id, (A.weight e : ℝ) * (coeff e : ℝ))) ≤ μ) :
    (A.proposalLaw p p0 p1).toReal.mass
      (fun ω => μ+z ≤ (A.proposalWeightedScore coeff ω : ℝ)) ≤
        Real.exp (-(z^2)/(2*(B*μ+B*z))) := by
  let trials := fun x : Fin n => rowProposal (A.row x).length p p0 p1
  let score := fun i x => (A.proposalScoreAt coeff i x : ℝ)
  have bounds (i : Fin n) : (trials i).toReal.AlmostSure (fun x => 0 ≤ score i x ∧ score i x ≤ B) := by
    intro row _ _
    rcases row with ⟨a,w⟩
    cases a with
    | none => simpa [score, proposalScoreAt] using positiveB.le
    | some k =>
      have le := coeffBound ⟨i,k⟩
      change 0 ≤ (coeff ⟨i,k⟩ : ℝ) ∧ (coeff ⟨i,k⟩ : ℝ) ≤ B
      exact ⟨by exact_mod_cast le.1, le.2⟩
  have means : (∑ i : Fin n, (trials i).toReal.expectation (score i)) =
      (p : ℝ)*(∑ e : A.Id, (A.weight e : ℝ)*(coeff e : ℝ)) := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let F := A.proposalScoreAt coeff i
    change (trials i).toReal.expectation (fun x => (F x : ℝ)) =
      (p : ℝ)*∑ j : Fin (A.row i).length, (A.weight ⟨i,j⟩ : ℝ)*(coeff ⟨i,j⟩ : ℝ)
    rw [expectation_toReal, A.row_score_expectation coeff p0 p1 i]
    simp only [Rat.cast_mul, Rat.cast_sum]
  have raw := RealFiniteProbability.independent_bounded_sum_upper_tail
    (fun i => (trials i).toReal) score positiveB positiveMeanBound positiveError bounds (means.le.trans massBound)
  have event : (fun ω => μ+z ≤ (A.proposalWeightedScore coeff ω : ℝ)) =
      fun ω => μ+z ≤ ∑ i : Fin n, score i (ω i) := by
    funext ω
    apply propext
    unfold proposalWeightedScore score
    simp only [Rat.cast_sum]
  let pure := (A.proposalLaw p p0 p1).toReal
  have rawTail : pure.mass (fun ω => μ+z ≤ (A.proposalWeightedScore coeff ω : ℝ)) ≤
      Real.exp (-(z^2)/(2*(B*μ+B*z))) := by
    rw [event]
    exact (mass_toReal_independentTrials trials _).le.trans raw
  exact rawTail

/-- Weighted accepted options inherit the upper tail of bounded raw
proposal scores, summed independently by source. -/
theorem weighted_accepted_upper_tail (J : Graph (Fin n)) (coeff : A.Id → ℚ)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (coins : A.Id → FiniteProbability Bool)
    {B μ z : ℝ} (positiveB : 0 < B) (positiveMeanBound : 0 < μ) (positiveError : 0 < z)
    (coeffBound : ∀ e, 0 ≤ coeff e ∧ (coeff e : ℝ) ≤ B)
    (massBound : ((p : ℝ)*(∑ e : A.Id, (A.weight e : ℝ) * (coeff e : ℝ))) ≤ μ) :
    (A.acceptanceRound coins p p0 p1).toReal.mass
      (fun ω => μ+z ≤ (A.acceptedWeightedScore J coeff ω : ℝ)) ≤
        Real.exp (-(z^2)/(2*(B*μ+B*z))) := by
  let pure := (A.proposalLaw p p0 p1).toReal
  let R := A.acceptanceRound coins p p0 p1
  have subset : R.toReal.mass (fun ω => μ+z ≤ (A.acceptedWeightedScore J coeff ω : ℝ)) ≤
      R.toReal.mass (fun ω => μ+z ≤ (A.proposalWeightedScore coeff ω.1 : ℝ)) := by
    apply R.toReal.mass_mono_of_event_imp
    intro ω h
    exact h.trans (by exact_mod_cast A.weighted_accepted_le_proposal J coeff (fun e => (coeffBound e).1) ω)
  refine subset.trans ?_
  change ((A.proposalLaw p p0 p1).product (A.coinField coins)).toReal.mass _ ≤ _
  have eq : ((A.proposalLaw p p0 p1).product (A.coinField coins)).toReal.mass
      (fun ω => μ+z ≤ (A.proposalWeightedScore coeff ω.1 : ℝ)) =
    pure.mass (fun ω => μ+z ≤ (A.proposalWeightedScore coeff ω : ℝ)) := by
    rw [real_mass_as_rat, real_mass_as_rat]
    unfold FiniteProbability.mass
    rw [expectation_product]
    apply congrArg (fun z : ℚ => (z : ℝ))
    apply congrArg (A.proposalLaw p p0 p1).expectation
    funext ω
    by_cases h : μ+z ≤ (A.proposalWeightedScore coeff ω : ℝ) <;> simp [h]
  exact eq.le.trans (A.weighted_proposal_upper_tail coeff p0 p1 positiveB positiveMeanBound positiveError coeffBound massBound)

end

end WeakTotalColoring.OptionTable

