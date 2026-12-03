import WeakTotalColoringMathlib.OptionWeightedPieces
import WeakTotalColoringMathlib.OptionExposureLipschitz

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n)) (piece : A.WeightedPiece) (coeff : A.Id → ℚ)

theorem weightedPiece_range (ω : A.NarrowingDraw) {β : ℚ} (β0 : 0 ≤ β)
    (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β) :
    0 ≤ A.weightedPieceStat J piece coeff ω ∧ A.weightedPieceStat J piece coeff ω ≤ β*(piece.options.card : ℚ) := by
  unfold weightedPieceStat
  constructor
  · exact Finset.sum_nonneg fun e mem => by split; exact (weights e mem).1; exact le_rfl
  · calc
      _ ≤ ∑ _e ∈ piece.options, β := by
        apply Finset.sum_le_sum
        intro e h
        split; exact (weights e h).2; exact β0
      _ = _ := by simp [mul_comm]

private theorem weightedPiece_directional (a b : A.RoundCoordinates) {cap : Nat} {β : ℚ} (β0 : 0 ≤ β)
    (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β)
    (good : A.ProposalReadCaps J piece.options A.weightedPieceReads cap (A.decodedOffers a)) :
    A.weightedPieceStat J piece coeff (A.readNarrowingDraw a) -
      A.weightedPieceStat J piece coeff (A.readNarrowingDraw b) ≤
        β*(4*(cap : ℚ)+8)*hammingDistance a b := by
  let x := A.readNarrowingDraw a
  let y := A.readNarrowingDraw b
  let D := hammingDistance a b
  let R := (A.changedSources x.proposals.1 y.proposals.1).card
  let C := (A.changedCoins x.proposals.2 y.proposals.2).card
  let H := (A.changedHeadCoins x y).card
  let F := (A.weightedPieceChanged J piece x y).card
  let S := (A.weightedPieceLayout piece).primary
  let T := (A.changedAcceptances J S x.proposals y.proposals).card
  have rLe : (R : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedSources x.proposals.1 y.proposals.1)
      (fun ω i => (A.readNarrowingDraw ω).proposals.1 i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.proposalSite A.proposalSite_inj (fun i e => by rw [A.read_proposal, A.read_proposal, e])
  have cLe : (C : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedCoins x.proposals.2 y.proposals.2)
      (fun ω i => (A.readNarrowingDraw ω).proposals.2 i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.acceptSite A.acceptSite_inj (fun i e => by rw [A.read_acceptance, A.read_acceptance, e])
  have hLe : (H : ℚ) ≤ D :=
    A.changes_le_distance a b (A.changedHeadCoins x y)
      (fun ω i => (A.readNarrowingDraw ω).headCoins i) (fun _ hm => (Finset.mem_filter.mp hm).2)
      A.headSite A.headSite_inj (fun i e => by rw [A.read_head, A.read_head, e])
  have accepts : T ≤ 2*(cap+1)*R+C :=
    A.changedAcceptances_card_le J S x.proposals y.proposals cap
      (A.proposalReadCaps_capped_reverse J piece.options A.weightedPieceReads good)
  have flags : F ≤ 2*T+H := A.weightedPieceChanged_card_le J piece x y
  have acceptR : (T : ℚ) ≤ 2*((cap : ℚ)+1)*R+C := by exact_mod_cast accepts
  have flagsR : (F : ℚ) ≤ 2*(T : ℚ)+H := by exact_mod_cast flags
  have accBound : (T : ℚ) ≤ 2*((cap : ℚ)+1)*D+D :=
    acceptR.trans (add_le_add (mul_le_mul_of_nonneg_left rLe (by positivity)) cLe)
  have flagBound : (F : ℚ) ≤ (4*(cap : ℚ)+8)*D := by
    have cap := flagsR.trans (add_le_add (mul_le_mul_of_nonneg_left accBound (by norm_num)) hLe)
    have D0 : 0 ≤ D := hammingDistance_nonneg a b
    linarith only [cap, D0]
  calc
    _ ≤ β * (F : ℚ) :=
      weighted_flag_sum_difference_le piece.options coeff (A.weightedKeptFlag J x) (A.weightedKeptFlag J y) β0 weights
    _ ≤ β*((4*(cap : ℚ)+8)*D) := mul_le_mul_of_nonneg_left flagBound β0
    _ = _ := by ring

theorem weightedPiece_lipschitz (a b : A.RoundCoordinates) {cap : Nat} {β : ℚ} (β0 : 0 ≤ β)
    (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β)
    (goodA : A.ProposalReadCaps J piece.options A.weightedPieceReads cap (A.decodedOffers a))
    (goodB : A.ProposalReadCaps J piece.options A.weightedPieceReads cap (A.decodedOffers b)) :
    |A.weightedPieceStat J piece coeff (A.readNarrowingDraw a) -
      A.weightedPieceStat J piece coeff (A.readNarrowingDraw b)| ≤
        β*(4*(cap : ℚ)+8)*hammingDistance a b := by
  have one := A.weightedPiece_directional J piece coeff a b β0 weights goodA
  have two := A.weightedPiece_directional J piece coeff b a β0 weights goodB
  rw [A.distance_comm b a] at two
  exact abs_le.mpr ⟨by linarith only [two],one⟩

variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

/-- Weighted old mass of a source/head matching piece has a local
finite adaptive-exposure tail in the actual narrowing experiment. -/
theorem weightedPiece_survival_tail
    (small : p ≤ 1/4) (headBound : ∀ y, A.headLoad y ≤ 1)
    (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)
    (cap : Nat) {β : ℚ} (βpos : 0 < β)
    (weights : ∀ e ∈ piece.options, 0 ≤ coeff e ∧ coeff e ≤ β)
    (z t : ℝ) (z0 : 0 < z) (t0 : 0 < t) :
    let Q := A.narrowingLaw (A.acceptanceRound acceptance p p0 p1) heads colors
    let X := A.weightedPieceStat J piece coeff
    let N := piece.options.card
    let M := (β : ℝ)*(N : ℝ)
    let K := (β : ℝ)*(4*(cap : ℝ)+8)
    let B := 4*((N : ℝ)+1)*((cap : ℝ)+1)
    let bad := (A.proposalLaw p p0 p1).toReal.mass (fun ω =>
      ¬A.ProposalReadCaps J piece.options A.weightedPieceReads cap ω)
    Q.toReal.mass (fun ω => z+2*M*(bad+t) ≤ |(X ω : ℝ)-(Q.expectation X : ℝ)|) ≤
      2*Real.exp (-(z^2)/(2*(K^2*B+K*z)))+bad/t+bad := by
  apply A.exposure_statistic_tail p0 p1 acceptance heads colors J (A.weightedPieceLayout piece)
    small headBound colorBound piece.options.card cap βpos _ _
    (fun ω => A.weightedPiece_range J piece coeff ω βpos.le weights)
    (A.proposalReadWeight_le piece.options A.weightedPieceReads
      (fun e _ => A.weightedPiece_term_weight_le headBound e))
    (fun _ valid => A.proposalReadCaps_primary_count J piece.options A.weightedPieceReads valid)
    Finset.card_image_le (by simp [weightedPieceLayout])
    (fun a b goodA goodB => A.weightedPiece_lipschitz J piece coeff a b βpos.le weights goodA goodB)
    (fun a b h k _ => A.weightedPiece_agrees J piece coeff a b h k) z t z0 t0

end

end WeakTotalColoring.OptionTable

