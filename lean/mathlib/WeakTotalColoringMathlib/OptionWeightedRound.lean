import WeakTotalColoringMathlib.OptionWeightedRoundTests

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

set_option maxHeartbeats 750000 in
/-- A simultaneous weighted narrowing round. Each test has a bounded
support and is partitioned into local matching pieces. -/
theorem exists_weighted_narrowing_draw {I : Type u} (T : Finset I)
    (coeff : I → A.Id → ℚ) (support : I → Finset A.Id) (threshold : I → ℚ)
    {D R rows multiplicity power : Nat} (partition : ∀ t, A.WeightedPartition (support t) D)
    (β : ∀ t, Fin (partition t).count → ℚ)
    (powerLarge : 300 ≤ power) (large : 8 ≤ R) (degree : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    {r : ℚ} (lower : 3/50 ≤ r) (top : r ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ r)
    (law : A.ScaledNarrowingCalibration J R r)
    (coeff0 : ∀ t ∈ T, ∀ e, 0 ≤ coeff t e)
    (supported : ∀ t ∈ T, ∀ e, e ∉ support t → coeff t e = 0)
    (rowLimit : ∀ t ∈ T, (support t).card ≤ rows)
    (uses : ∀ e, (T.filter (fun t => e ∈ support t)).card ≤ multiplicity)
    (β0 : ∀ t ∈ T, ∀ j, 0 < β t j)
    (βBound : ∀ t ∈ T, ∀ j, ∀ e ∈ ((partition t).piece A j).options, coeff t e*A.weight e ≤ β t j)
    (budget : 4*(3*(1/(R : ℚ)^power))*
      ((((max (10*(D+1)^3) rows)*
        ((2*D+1)^5*(q+2)+(D*multiplicity+(2*D+1)^4*D*multiplicity)) : Nat) : ℚ)+1) ≤ 1)
    (proposalTail : ∀ t ∈ T, (independentTrials (law.trials A)).mass (A.weightedProposalBad (coeff t) (threshold t)) ≤
      3*(1/(R : ℚ)^power)) :
    ∃ sample : A.NarrowingDraw,
      A.NarrowingEstimates J sample narrowingRate r r
        (narrowingSlackPenalty R) (narrowingTrim R) (narrowingLoadError R) ∧
      ∀ t ∈ T, A.acceptedWeightedScore J (coeff t) sample.proposals ≤ threshold t ∧
        A.weightedKeptUpper J (coeff t) sample ≤
          ((1-narrowingRate)*(1-narrowingRate*r)+scaledErrorCorrelation R)*A.weightedOptionMass (coeff t) +
            ∑ j : Fin (partition t).count, β t j*(R : ℚ)^13 := by
  let pieces := A.weightedPieceIndices T partition
  let piece := fun j : Σ t, Fin (partition t).count => (partition j.1).piece A j.2
  let pieceCoeff := fun j : Σ t, Fin (partition t).count => fun e => coeff j.1 e * A.weight e
  let all := T.disjSum pieces
  let scopes := Sum.elim (fun t => A.proposalScoreScope (support t)) (fun j => A.weightedPieceScope J (piece j))
  let bad := Sum.elim (fun t => A.weightedProposalBad (coeff t) (threshold t))
    (fun j => A.weightedPieceBad J law (piece j) (pieceCoeff j) (β j.1 j.2))
  have pieceMem (j : Σ t, Fin (partition t).count) (mem : j ∈ pieces) : j.1 ∈ T :=
    (Finset.mem_sigma.mp mem).1
  have scopeRows (t : I ⊕ (Σ t, Fin (partition t).count)) (mem : t ∈ all) :
      (scopes t).card ≤ max (10*(D+1)^3) rows := by
    cases t with
    | inl t =>
      exact ((A.proposalScore_scope_card_le (support t)).trans (rowLimit t (Finset.inl_mem_disjSum.mp mem))).trans
        (le_max_right _ _)
    | inr j =>
      exact (A.weightedPiece_scope_card_le J (piece j) dG dJ ((partition j.1).size j.2)).trans (le_max_left _ _)
  have scopeCols (i : Fin ((A.coinCount+n)+(A.coinCount+n))) :
      (all.filter (fun t => i ∈ scopes t)).card ≤ D*multiplicity+(2*D+1)^4*D*multiplicity := by
    have split : all.filter (fun t => i ∈ scopes t) =
        (T.filter (fun t => i ∈ A.proposalScoreScope (support t))).disjSum
          (pieces.filter (fun j => i ∈ A.weightedPieceScope J (piece j))) := by
      ext t
      cases t <;> simp [all, scopes, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    rw [split, Finset.card_disjSum]
    exact Nat.add_le_add (A.proposalScore_scope_column_le T support dG uses i)
      (A.weightedPiece_scope_column_le J pieces piece dG dJ
        (fun e => (A.weightedPieceIndices_incidence_le T partition e).trans (uses e)) i)
  have locality (t : I ⊕ (Σ t, Fin (partition t).count)) (mem : t ∈ all) :
      FiniteProbability.DependsOn (bad t) (fun i => i ∈ scopes t) := by
    cases t with
    | inl t =>
      exact A.weightedProposal_depends (support t) (coeff t) (threshold t)
        (supported t (Finset.inl_mem_disjSum.mp mem))
    | inr j => exact A.weightedPiece_bad_depends J law (piece j) (pieceCoeff j) (β j.1 j.2)
  have tails (t : I ⊕ (Σ t, Fin (partition t).count)) (mem : t ∈ all) :
      (independentTrials (law.trials A)).mass (bad t) ≤ 3*(1/(R : ℚ)^power) := by
    cases t with
    | inl t => exact proposalTail t (Finset.inl_mem_disjSum.mp mem)
    | inr j =>
      have tm := pieceMem j (Finset.inr_mem_disjSum.mp mem)
      exact A.weightedPiece_bad_mass_le J law (piece j) (pieceCoeff j) power (by omega) large degree dG dJ
        ((partition j.1).size j.2) (fun y => (headCap y).trans top) (fun x c => (colorCap x c).trans top)
        expSmall (β0 j.1 tm j.2) (fun e em =>
          ⟨mul_nonneg (coeff0 j.1 tm e) (by unfold weight; positivity), βBound j.1 tm j.2 e em⟩)
  have leCost := A.exists_scaled_narrowing_round_with_auxiliary J power powerLarge large degree dG dJ sizes
    expSmall lower top headCap colorCap law all scopes bad scopeRows scopeCols locality
    (by simpa only [max_eq_right (le_max_left (10*(D+1)^3) rows)] using budget) tails
  obtain ⟨ω,estimates,allGood⟩ := leCost
  let sample := A.readNarrowingDraw ω
  let Q := A.scaledNarrowingLaw law.acceptance law.heads law.colors
  have keep := A.weightedKeptFlag_mass_le J Q law.headChance law.headCorrelation
  refine ⟨sample,estimates,?_⟩
  intro t tm
  constructor
  · have okay := allGood (Sum.inl t) (Finset.inl_mem_disjSum.mpr tm)
    change decide (threshold t < A.proposalWeightedScore (coeff t) sample.proposals.1) = false at okay
    exact (A.weighted_accepted_le_proposal J (coeff t) (coeff0 t tm) sample.proposals).trans
      (le_of_not_gt (of_decide_eq_false okay))
  · refine A.weightedKeptUpper_le_of_pieces J Q sample (coeff t) (coeff0 t tm) (supported t tm)
      (partition t) (fun j => β t j*(R : ℚ)^13) (fun e _ => keep e) ?_
    intro j
    let idx : Σ t, Fin (partition t).count := ⟨t,j⟩
    have idxMem : idx ∈ pieces := Finset.mem_sigma.mpr ⟨tm,Finset.mem_univ _⟩
    have okay := allGood (Sum.inr idx) (Finset.inr_mem_disjSum.mpr idxMem)
    let X := A.weightedPieceStat J (piece idx) (pieceCoeff idx)
    change decide (β t j*(R : ℚ)^13 < |X sample-Q.expectation X|) = false at okay
    exact (abs_le.mp (le_of_not_gt (of_decide_eq_false okay))).2

end

end WeakTotalColoring.OptionTable
