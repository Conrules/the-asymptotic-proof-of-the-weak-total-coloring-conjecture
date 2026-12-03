import WeakTotalColoringMathlib.OptionWeightedMass
import WeakTotalColoringMathlib.OptionWeightedPartition
import WeakTotalColoringMathlib.OptionNarrowingRecurrence

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem weightedKeptFlag_mass_le (J : Graph (Fin n)) (Q : FiniteProbability A.NarrowingDraw)
    {ρ sR δ : ℚ}
    (head : ∀ y, Q.mass (fun ω => A.headSurvives J ω y) = sR)
    (correlation : ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
      A.headSurvives J ω (A.head f)) - (1-ρ)*Q.mass (fun ω => A.headSurvives J ω (A.head f))| ≤ δ)
    (e : A.Id) : Q.mass (fun ω => A.weightedKeptFlag J ω e) ≤ (1-ρ)*sR+δ := by
  have h := (abs_le.mp (correlation e)).2
  rw [head] at h
  change Q.mass (fun ω => A.weightedKeptFlag J ω e) - (1-ρ)*sR ≤ δ at h
  linarith only [h]

/-- Combining the piece deviations bounds actual weighted old mass left
after accepted sources and unavailable heads have been removed. -/
theorem weightedKeptUpper_le_of_pieces (J : Graph (Fin n)) (Q : FiniteProbability A.NarrowingDraw)
    (sample : A.NarrowingDraw) (coeff : A.Id → ℚ) (coeff0 : ∀ e, 0 ≤ coeff e)
    {S : Finset A.Id} (supported : ∀ e, e ∉ S → coeff e = 0)
    {D : Nat} (P : A.WeightedPartition S D) (error : Fin P.count → ℚ)
    {v : ℚ} (keep : ∀ e ∈ S, Q.mass (fun ω => A.weightedKeptFlag J ω e) ≤ v)
    (pieceBound : ∀ j : Fin P.count, let X := A.weightedPieceStat J (P.piece A j) (fun e => coeff e*A.weight e)
      X sample - Q.expectation X ≤ error j) :
    A.weightedKeptUpper J coeff sample ≤ v*A.weightedOptionMass coeff + ∑ j : Fin P.count, error j := by
  let b := fun e : A.Id => coeff e*A.weight e
  have b0 (e : A.Id) : 0 ≤ b e := mul_nonneg (coeff0 e) (by unfold weight; positivity)
  let f := fun e => if A.weightedKeptFlag J sample e then b e else 0
  let X := fun j : Fin P.count => A.weightedPieceStat J (P.piece A j) b
  have fZero (e : A.Id) (notMem : e ∉ S) : f e = 0 := by simp [f,b,supported e notMem]
  have bZero (e : A.Id) (notMem : e ∉ S) : b e = 0 := by simp [b,supported e notMem]
  have keptEq : A.weightedKeptUpper J coeff sample = ∑ j : Fin P.count, X j sample := by
    change (∑ e : A.Id, f e) = _
    exact ((Finset.sum_subset (Finset.subset_univ _) (fun a _ hm => fZero a hm)).symm).trans
      (P.sum_pieces A f).symm
  have massEq : A.weightedOptionMass coeff =
      ∑ j : Fin P.count, ∑ e ∈ (P.piece A j).options, b e := by
    change (∑ e : A.Id, b e) = _
    rw [P.sum_pieces A b]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ hm => bZero a hm)).symm
  rw [keptEq, massEq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have μ := A.weightedPiece_expectation_le J Q (P.piece A j) b (fun e _ => b0 e)
    (fun e h => keep e (Finset.mem_filter.mp h).1)
  have h : X j sample - Q.expectation (X j) ≤ error j := pieceBound j
  change Q.expectation (X j) ≤ _ at μ
  linarith only [h,μ]

private theorem weighted_mass_arithmetic {L : Nat} {ρ r t penalty trimming δ deviation W : ℚ}
    (rho0 : 0 ≤ ρ) (r0 : 0 ≤ r) (t1 : t ≤ 1)
    (sR0 : 0 ≤ 1-ρ*r) (penalty0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming)
    (δ0 : 0 ≤ δ) (deviation0 : 0 ≤ deviation) (W0 : 0 ≤ W)
    (denLower : 1/8 ≤ narrowingFactor ρ r t penalty trimming - 1/(L : ℚ)) :
    (((1-ρ)*(1-ρ*r)+δ)*W+deviation)/(narrowingFactor ρ r t penalty trimming-1/(L : ℚ)) ≤
      (1+8*(δ+penalty+trimming+1/(L : ℚ)))*W+8*deviation := by
  let d := narrowingFactor ρ r t penalty trimming - 1/(L : ℚ)
  let sR := 1-ρ*r
  let sP := 1-ρ*t-penalty
  let k := δ+penalty+trimming+1/(L : ℚ)
  change (((1-ρ)*sR+δ)*W+deviation)/d ≤ (1+8*k)*W+8*deviation
  have dPos : 0 < d := lt_of_lt_of_le (by norm_num) denLower
  have sR1 : sR ≤ 1 := by dsimp [sR]; linarith only [mul_nonneg rho0 r0]
  have k0 : 0 ≤ k := by dsimp [k]; positivity
  have gap : ((1-ρ)*sR+δ) ≤ d+k := by
    have product : (1-ρ)*sR ≤ (sP+penalty)*sR := by
      apply mul_le_mul_of_nonneg_right _ sR0
      have h := mul_le_mul_of_nonneg_left t1 rho0
      dsimp [sP]
      linarith only [h]
    rw [add_mul, mul_comm sP sR, mul_comm penalty sR] at product
    have pen := mul_le_mul_of_nonneg_right sR1 penalty0
    change ((1-ρ)*sR+δ) ≤ sR*sP-trimming-1/(L : ℚ)+k
    dsimp only [k]
    linarith only [product,pen]
  have errorBound : (k*W+deviation)/d ≤ 8*(k*W+deviation) := by
    have z0 : 0 ≤ k*W+deviation := by positivity
    calc
      _ ≤ (k*W+deviation)/(1/8 : ℚ) :=
        div_le_div_of_nonneg_left z0 (by norm_num) denLower
      _ = _ := by ring
  have first : (((1-ρ)*sR+δ)*W+deviation)/d ≤ ((d+k)*W+deviation)/d :=
    div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right gap W0) le_rfl) dPos.le
  have rearrange : ((d+k)*W+deviation)/d = (W*d+(k*W+deviation))/d := by
    rw [add_mul, mul_comm d W, add_assoc]
  have divide : (W*d+(k*W+deviation))/d = W+(k*W+deviation)/d := by
    rw [add_div, mul_div_cancel_right₀ _ dPos.ne']
  rw [rearrange,divide] at first
  refine first.trans ((add_le_add (le_refl W) errorBound).trans_eq ?_)
  simp only [add_mul, one_mul, mul_add, mul_assoc, add_assoc]

/-- The common renormalization denominator preserves weighted mass up
to the explicitly budgeted multiplicative and additive errors. -/
theorem narrowed_weighted_mass_recurrence (J : Graph (Fin n)) (sample : A.NarrowingDraw)
    (coeff : A.Id → ℚ) (coeff0 : ∀ e, 0 ≤ coeff e)
    {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    {ρ r t penalty trimming error δ deviation : ℚ}
    (estimates : A.NarrowingEstimates J sample ρ r t penalty trimming error)
    (rho0 : 0 ≤ ρ) (r0 : 0 ≤ r) (t1 : t ≤ 1)
    (sR0 : 0 ≤ 1-ρ*r) (penalty0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming)
    (δ0 : 0 ≤ δ) (deviation0 : 0 ≤ deviation)
    (denLower : 1/8 ≤ narrowingFactor ρ r t penalty trimming - 1/(L : ℚ))
    (kept : A.weightedKeptUpper J coeff sample ≤
      ((1-ρ)*(1-ρ*r)+δ)*A.weightedOptionMass coeff + deviation) :
    let factor := narrowingFactor ρ r t penalty trimming
    let B := A.narrowed J sample factor
    B.weightedOptionMass (A.narrowedCoefficients J sample factor coeff) ≤
      (1+8*(δ+penalty+trimming+1/(L : ℚ)))*A.weightedOptionMass coeff + 8*deviation := by
  let factor := narrowingFactor ρ r t penalty trimming
  let d := factor - 1/(L : ℚ)
  let W := A.weightedOptionMass coeff
  have dPos : 0 < d := lt_of_lt_of_le (by norm_num) denLower
  have W0 : 0 ≤ W := Finset.sum_nonneg fun e _ => mul_nonneg (coeff0 e) (by unfold weight; positivity)
  have trimmed := A.narrowed_weightedOptionMass_le J sample factor coeff coeff0
    (L := L) Lpositive sizes dPos estimates.enough
  have scalar := weighted_mass_arithmetic (L := L) (ρ := ρ) (r := r) (t := t)
    (penalty := penalty) (trimming := trimming) (δ := δ) (deviation := deviation) (W := W)
    rho0 r0 t1 sR0 penalty0 trim0 δ0 deviation0 W0 denLower
  exact trimmed.trans ((div_le_div_of_nonneg_right kept dPos.le).trans scalar)

end

end WeakTotalColoring.OptionTable
