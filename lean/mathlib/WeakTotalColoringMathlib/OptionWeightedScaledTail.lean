import WeakTotalColoringMathlib.OptionWeightedPieceConcentration
import WeakTotalColoringMathlib.OptionTailScales

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- A weighted matching piece of at most D options has deviation of
order its maximum normalized weight times R^13 at the round's scale. -/
theorem weightedPiece_scaled_tail_at_power (J : Graph (Fin n)) (piece : A.WeightedPiece)
    (coeff : A.Id → ℚ) {R D : Nat} (power : Nat) (powerLarge : 16 ≤ power) (large : 8 ≤ R) (scale : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) (pieceSize : piece.options.card ≤ D)
    (headCap : ∀ y, A.headLoad y ≤ 1) (colorCap : ∀ x c, A.conflictLoad J x c ≤ 1)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) {β : ℚ} (β0 : 0 < β)
    (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance (1/8) (by norm_num) (by norm_num)) heads colors
    let X := A.weightedPieceStat J piece coeff
    Q.mass (fun ω => decide (β*(R : ℚ)^13 < |X ω - Q.expectation X|)) ≤ 3*(1/(R : ℚ)^power) := by
  let Q := A.narrowingLaw (A.acceptanceRound acceptance (1/8) (by norm_num) (by norm_num)) heads colors
  let X := A.weightedPieceStat J piece coeff
  let N := piece.options.card
  let V := (A.touchedCompetitors J (A.weightedPieceLayout piece).primary).card
  let z := (β : ℝ)*(R : ℝ)^12
  let u := 1/(R : ℝ)^power
  let P := A.proposalLaw (1/8) (by norm_num) (by norm_num)
  let bad := P.toReal.mass (fun ω => ¬A.ProposalReadCaps J piece.options A.weightedPieceReads R ω)
  have RR : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have βR0 : 0 < (β : ℝ) := by exact_mod_cast β0
  have nLe : (N : ℝ) ≤ D := by exact_mod_cast pieceSize
  have vLe : (V : ℝ) ≤ (D : ℝ)*(2*(D : ℝ))^2 := by
    exact_mod_cast (A.weightedPiece_competitor_count_le J piece dG dJ).trans (Nat.mul_le_mul_right _ pieceSize)
  have bad0 : 0 ≤ bad := P.toReal.mass_nonneg _
  have badSmall : bad ≤ 1/(R : ℝ)^(power+power) := by
    have raw := A.proposalReadCaps_exception_le J piece.options A.weightedPieceReads headCap colorCap
      (p := 1/8) (by norm_num) (by norm_num)
      (fun e _ => A.weightedPiece_term_weight_le headCap e) 1 zero_le_one R
    have applyScale := narrowing_cap_exponential_at_power (power+power)
      (by exact_mod_cast large : (8 : ℝ) ≤ R) (Nat.cast_nonneg D)
      (by exact_mod_cast scale : (D : ℝ) ≤ (R : ℝ)^16)
      ⟨Nat.cast_nonneg N,nLe⟩ ⟨Nat.cast_nonneg V,vLe⟩ expSmall
    apply raw.trans
    push_cast
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    simpa only [N,V,weightedPieceLayout,one_mul, show (1/8 : ℝ)*2=1/4 by norm_num] using applyScale
  have expForLocal := expSmall.trans (inverse_pow_antitone (show (1 : ℝ) ≤ R by linarith only [(show (8 : ℝ) ≤ R by exact_mod_cast large)]) (show power ≤ 49+(power+power) by omega))
  have shift := narrowing_local_tail_scales_at_power power powerLarge
    (by exact_mod_cast large : (8 : ℝ) ≤ R) (Nat.cast_nonneg N)
    (nLe.trans (by exact_mod_cast scale)) βR0 bad0 badSmall expForLocal
  dsimp only at shift
  have tail := A.weightedPiece_survival_tail J piece coeff (p := 1/8) (by norm_num) (by norm_num)
    acceptance heads colors (by norm_num) headCap colorCap R β0 weights z u
    (by dsimp [z]; positivity) (by dsimp [u]; positivity)
  dsimp only at tail
  let region := fun ω : A.NarrowingDraw =>
    z + 2*((β : ℝ)*(N : ℝ))*(bad+u) ≤ |(X ω : ℝ) - (Q.expectation X : ℝ)|
  have actual : Q.toReal.mass region ≤ 3*(1/(R : ℝ)^power) := tail.trans shift.2
  change Q.mass (fun ω => decide (β*(R : ℚ)^13 < |X ω - Q.expectation X|)) ≤ _
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← mass_toReal]
  push_cast
  apply (Q.toReal.mass_mono_of_event_imp (second := region) ?_).trans actual
  intro ω deviation
  have raw : β*(R : ℚ)^13 < |X ω - Q.expectation X| := of_decide_eq_true deviation
  have converted : (β : ℝ)*(R : ℝ)^13 < |(X ω : ℝ) - (Q.expectation X : ℝ)| := by exact_mod_cast raw
  exact shift.1.trans converted.le

theorem weightedPiece_scaled_tail (J : Graph (Fin n)) (piece : A.WeightedPiece)
    (coeff : A.Id → ℚ) {R D : Nat} (large : 8 ≤ R) (scale : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D) (pieceSize : piece.options.card ≤ D)
    (headCap : ∀ y, A.headLoad y ≤ 1) (colorCap : ∀ x c, A.conflictLoad J x c ≤ 1)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^649)
    (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
    (colors : A.Id → FiniteProbability Bool) {β : ℚ} (β0 : 0 < β)
    (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance (1/8) (by norm_num) (by norm_num)) heads colors
    let X := A.weightedPieceStat J piece coeff
    Q.mass (fun ω => decide (β*(R : ℚ)^13 < |X ω - Q.expectation X|)) ≤ 1/(R : ℚ)^192 := by
  have main := A.weightedPiece_scaled_tail_at_power J piece coeff 300 (by decide) large scale dG dJ pieceSize headCap colorCap expSmall acceptance heads colors β0 weights
  refine main.trans ?_
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact three_inverse_power_le (by exact_mod_cast large) (by decide)

end

end WeakTotalColoring.OptionTable
