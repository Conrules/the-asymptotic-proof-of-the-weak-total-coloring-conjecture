import WeakTotalColoringMathlib.OptionWeightedProposals
import WeakTotalColoringMathlib.OptionWeightedMass
import WeakTotalColoringMathlib.OptionScaledAuxiliaryRound

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def proposalScoreScope (support : Finset A.Id) :
    Finset (Fin ((A.coinCount+n)+(A.coinCount+n))) :=
  support.image (fun e => A.proposalSite (A.source e))

theorem proposalScore_scope_agrees (support : Finset A.Id) (coeff : A.Id → ℚ)
    (supported : ∀ e, e ∉ support → coeff e = 0) (a b : A.RoundCoordinates)
    (agree : ∀ i ∈ A.proposalScoreScope support, a i = b i) :
    A.proposalWeightedScore coeff (A.decodedOffers a) = A.proposalWeightedScore coeff (A.decodedOffers b) := by
  unfold proposalWeightedScore
  apply Finset.sum_congr rfl
  intro x _
  by_cases read : A.proposalSite x ∈ A.proposalScoreScope support
  · have same : A.decodedOffers a x = A.decodedOffers b x := by
      unfold decodedOffers
      rw [A.read_proposal, A.read_proposal, agree _ read]
    rw [same]
  · have zero (k : Option (Fin (A.row x).length)) : A.proposalScoreAt coeff x k = 0 := by
      cases k with
      | none => rfl
      | some i =>
        exact supported ⟨x,i⟩ fun mem => read (Finset.mem_image.mpr ⟨⟨x,i⟩,mem,rfl⟩)
    rw [zero,zero]

theorem proposalScore_scope_card_le (S : Finset A.Id) :
    (A.proposalScoreScope S).card ≤ S.card := Finset.card_image_le

theorem proposalScore_scope_column_le {I : Type*} (T : Finset I) (S : I → Finset A.Id)
    {D multiplicity : Nat} (dG : ∀ x, G.degree x ≤ D)
    (uses : ∀ e, (T.filter (fun t => e ∈ S t)).card ≤ multiplicity)
    (i : Fin ((A.coinCount+n)+(A.coinCount+n))) :
    (T.filter (fun t => i ∈ A.proposalScoreScope (S t))).card ≤ D*multiplicity := by
  let hit := T.filter (fun t => i ∈ A.proposalScoreScope (S t))
  by_cases mapped : ∃ x, A.proposalSite x = i
  · obtain ⟨x,maps⟩ := mapped
    let cover := (A.sourceOptions x).biUnion (fun e => T.filter (fun t => e ∈ S t))
    have sub : hit ⊆ cover := by
      intro t tm
      obtain ⟨mt,read⟩ := Finset.mem_filter.mp tm
      obtain ⟨e,em,eMaps⟩ := Finset.mem_image.mp read
      have root : A.source e = x := A.proposalSite_inj (eMaps.trans maps.symm)
      exact Finset.mem_biUnion.mpr ⟨e,A.mem_sourceOptions.mpr root,Finset.mem_filter.mpr ⟨mt,em⟩⟩
    exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => uses e)).trans
      (Nat.mul_le_mul_right _ ((A.sourceOptions_card_le_degree x).trans (dG x))))
  · have empty : hit = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t tm
      obtain ⟨e,_,eMaps⟩ := Finset.mem_image.mp (Finset.mem_filter.mp tm).2
      exact mapped ⟨A.source e,eMaps⟩
    change hit.card ≤ _
    simp [empty]

def weightedProposalBad (coeff : A.Id → ℚ) (threshold : ℚ) (ω : A.RoundCoordinates) : Bool :=
  decide (threshold < A.proposalWeightedScore coeff (A.decodedOffers ω))

theorem weightedProposal_depends (S : Finset A.Id) (coeff : A.Id → ℚ) (threshold : ℚ)
    (supported : ∀ e, e ∉ S → coeff e = 0) :
    FiniteProbability.DependsOn (A.weightedProposalBad coeff threshold) (fun i => i ∈ A.proposalScoreScope S) := by
  intro a b agree
  unfold weightedProposalBad
  rw [A.proposalScore_scope_agrees S coeff supported a b agree]

/-- Convert the raw-proposal Chernoff bound to the rational marginal in
the exact coordinates used for simultaneous narrowing. -/
theorem weightedProposal_bad_mass_le {J : Graph (Fin n)} {R : Nat} {r : ℚ}
    (law : A.ScaledNarrowingCalibration J R r) (coeff : A.Id → ℚ) (threshold : ℚ)
    {B μ z : ℝ} {failure : ℚ} (B0 : 0 < B) (μ0 : 0 < μ) (z0 : 0 < z)
    (coeffBound : ∀ e, 0 ≤ coeff e ∧ (coeff e : ℝ) ≤ B)
    (massBound : (scaledProposalRate : ℝ)*(A.weightedOptionMass coeff : ℝ) ≤ μ)
    (thresholdBound : μ+z ≤ (threshold : ℝ))
    (small : Real.exp (-(z^2)/(2*(B*μ+B*z))) ≤ (failure : ℝ)) :
    (independentTrials (law.trials A)).mass (A.weightedProposalBad coeff threshold) ≤ failure := by
  let trials := law.trials A
  let P := A.proposalLaw scaledProposalRate scaledProposalRate_nonneg scaledProposalRate_le_one
  let event := fun ω : A.Outcome => μ+z ≤ (A.proposalWeightedScore coeff ω : ℝ)
  have bound : ((scaledProposalRate : ℝ)*(∑ e : A.Id, (A.weight e : ℝ) * (coeff e : ℝ))) ≤ μ := by
    simpa only [weightedOptionMass,Rat.cast_sum,Rat.cast_mul,mul_comm] using massBound
  have raw := A.weighted_proposal_upper_tail coeff scaledProposalRate_nonneg scaledProposalRate_le_one
    B0 μ0 z0 coeffBound bound
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← mass_toReal]
  have bridge := A.coordinate_raw_proposal_mass scaledProposalRate_nonneg scaledProposalRate_le_one
    law.acceptance law.heads law.colors event
  suffices
      (independentTrials trials).toReal.mass (fun ω => A.weightedProposalBad coeff threshold ω = true) ≤
      (independentTrials trials).toReal.mass (fun ω => event (A.decodedOffers ω)) by
    exact this.trans (bridge.le.trans (raw.trans small))
  apply (independentTrials trials).toReal.mass_mono_of_event_imp
  intro ω h
  have raw : threshold < A.proposalWeightedScore coeff (A.decodedOffers ω) := of_decide_eq_true h
  exact thresholdBound.trans (by exact_mod_cast raw.le)

end

end WeakTotalColoring.OptionTable
