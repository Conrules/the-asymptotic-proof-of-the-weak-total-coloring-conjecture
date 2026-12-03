import WeakTotalColoringMathlib.OptionWeightedFamily
import WeakTotalColoringMathlib.OptionWeightedRound
import WeakTotalColoringMathlib.OptionSelection

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u
variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def scaledWeightedGrowth (R : Nat) : ℚ :=
  1+8*(scaledErrorCorrelation R+narrowingSlackPenalty R+narrowingTrim R+1/((R^14 : Nat) : ℚ))

theorem scaled_narrowing_denominator_ge_eighth {R : Nat} (large : 720 ≤ R) {r : ℚ} (top : r ≤ 1) :
    1/8 ≤ narrowingFactor narrowingRate r r (narrowingSlackPenalty R) (narrowingTrim R) - 1/((R^14 : Nat) : ℚ) := by
  have pen0 : 0 ≤ narrowingSlackPenalty R := by unfold narrowingSlackPenalty; positivity
  have trim0 : 0 ≤ narrowingTrim R := by unfold narrowingTrim; positivity
  have loss := narrowingLossUpper large
  have base := narrowingFactor_ge_quarter (ρ := narrowingRate) (z := r)
    (by norm_num [narrowingRate]) (by norm_num [narrowingRate]) top pen0 trim0 (by positivity) loss
  linarith only [base,loss,pen0,trim0]

theorem weightedProposal_half_threshold_tail {J : Graph (Fin n)} {R : Nat} {r : ℚ}
    (law : A.ScaledNarrowingCalibration J R r) (coeff : A.Id → Nat) (threshold : ℚ)
    {H : Nat} {failure : ℚ} (H0 : 0 < H) (threshold0 : 0 < threshold)
    (bounded : ∀ e, coeff e ≤ H)
    (mean : (scaledProposalRate : ℝ)*(A.weightedOptionMass (fun e => (coeff e : ℚ)) : ℝ) ≤ (threshold : ℝ)/2)
    (scale : Real.exp (-(threshold : ℝ)/(8*(H : ℝ))) ≤ (failure : ℝ)) :
    (independentTrials (law.trials A)).mass (A.weightedProposalBad (fun e => (coeff e : ℚ)) threshold) ≤ failure := by
  let T := (threshold : ℝ)
  have hT : 0 < T := by dsimp [T]; exact_mod_cast threshold0
  have hH : (0 : ℝ) < H := by exact_mod_cast H0
  refine A.weightedProposal_bad_mass_le law (fun e => (coeff e : ℚ)) threshold
    (B := H) (μ := T/2) (z := T/2) hH (by positivity) (by positivity)
    (fun e => ⟨Nat.cast_nonneg _,by exact_mod_cast bounded e⟩) mean (by linarith) ?_
  convert scale using 2
  field_simp [hT.ne',hH.ne']
  ring

set_option maxHeartbeats 550000 in
/-- One actual scaled round realizes the simultaneous proposal-score
caps and the explicit weighted mass recurrence. -/
theorem WeightedTestFamily.exists_scaled_round {I : Type u} {T : Finset I}
    {P : WeightedTestParameters I q} {coeff : I → A.Id → Nat}
    (family : A.WeightedTestFamily T P coeff) (J : Graph (Fin n))
    {D R rows power : Nat} (D0 : 0 < D) (large : 720 ≤ R)
    (powerLarge : 300 ≤ power) (degree : D ≤ R^16)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    {r : ℚ} (lower : 3/50 ≤ r) (top : r ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ r)
    (threshold : I → ℚ) (capPositive : ∀ t ∈ T, 0 < P.cap t)
    (rowLimit : ∀ t ∈ T, P.total t ≤ rows)
    (localBudget : 4*(3*(1/(R : ℚ)^power))*
      ((((max (10*(D+1)^3) rows)*
        ((2*D+1)^5*(q+2)+(D*P.multiplicity+(2*D+1)^4*D*P.multiplicity)) : Nat) : ℚ)+1) ≤ 1)
    (rawCheck : ∀ t ∈ T, 0 < threshold t ∧
      (scaledProposalRate : ℝ)*(A.weightedOptionMass (fun e => (coeff t e : ℚ)) : ℝ) ≤ (threshold t : ℝ)/2 ∧
      Real.exp (-(threshold t : ℝ)/(8*(P.cap t : ℝ))) ≤ (3*(1/(R : ℚ)^power) : ℚ)) :
    ∃ ω : A.NarrowingDraw,
      A.NarrowingEstimates J ω narrowingRate r r (narrowingSlackPenalty R) (narrowingTrim R) (narrowingLoadError R) ∧
      let factor := narrowingFactor narrowingRate r r (narrowingSlackPenalty R) (narrowingTrim R)
      let B := A.narrowed J ω factor
      let next := fun t (e : B.Id) => coeff t (A.narrowedEmbedding J ω factor e)
      B.WeightedTestFamily T P next ∧
      ∀ t ∈ T, A.acceptedWeightedScore J (fun e => (coeff t e : ℚ)) ω.proposals ≤ threshold t ∧
        B.weightedOptionMass (fun e => (next t e : ℚ)) ≤
          scaledWeightedGrowth R*A.weightedOptionMass (fun e => (coeff t e : ℚ))+8*P.deviationBudget D R t := by
  have eight : 8 ≤ R := by omega
  have L0 : 0 < R^14 := pow_pos (show 0 < R by omega) _
  obtain ⟨law⟩ := A.exists_scaled_narrowing_calibration J eight sizes lower top headCap colorCap
  obtain ⟨partition,β,β0,βBound,deviation⟩ :=
    family.exists_round_partitions A D0 (by omega : 0 < R) capPositive dG sizes
  let fn := fun t (e : A.Id) => (coeff t e : ℚ)
  let support := fun t => A.coefficientSupport (coeff t)
  have supportBound (t : I) (tm : t ∈ T) : (support t).card ≤ rows :=
    (A.coefficientSupport_card_le (coeff t)).trans ((family.total t tm).trans (rowLimit t tm))
  have supported (t : I) (_ : t ∈ T) (e : A.Id) (h : e ∉ support t) : fn t e = 0 := by
    simp [fn,A.coefficient_zero_of_not_supported (coeff t) e h]
  have times (e : A.Id) : (T.filter (fun t => e ∈ support t)).card ≤ P.multiplicity := by
    simpa only [support,coefficientSupport,Finset.mem_filter,Finset.mem_univ,true_and] using family.incidence e
  have proposal (t : I) (tm : t ∈ T) :
      (independentTrials (law.trials A)).mass (A.weightedProposalBad (fn t) (threshold t)) ≤ 3*(1/(R : ℚ)^power) :=
    A.weightedProposal_half_threshold_tail law (coeff t) (threshold t)
      (capPositive t tm) (rawCheck t tm).1 (family.cap t tm) (rawCheck t tm).2.1 (rawCheck t tm).2.2
  obtain ⟨draw,estimates,score⟩ := A.exists_weighted_narrowing_draw J T fn support threshold partition β
    powerLarge eight degree dG dJ sizes expSmall lower top headCap colorCap law
    (fun _ _ _ => Nat.cast_nonneg _) supported supportBound times β0 βBound localBudget proposal
  let factor := narrowingFactor narrowingRate r r (narrowingSlackPenalty R) (narrowingTrim R)
  let B := A.narrowed J draw factor
  refine ⟨draw,estimates,family.narrowed A J draw factor,?_⟩
  intro t tm
  refine ⟨(score t tm).1,?_⟩
  have Δ0 : 0 ≤ ∑ j : Fin (partition t).count, β t j*(R : ℚ)^13 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (β0 t tm j).le (by positivity)
  have pen0 : 0 ≤ narrowingSlackPenalty R := by unfold narrowingSlackPenalty; positivity
  have trim0 : 0 ≤ narrowingTrim R := by unfold narrowingTrim; positivity
  have corr0 : 0 ≤ scaledErrorCorrelation R := by unfold scaledErrorCorrelation narrowingRate; positivity
  have hc := (scaled_load_allowances eight lower top).1
  have update := A.narrowed_weighted_mass_recurrence J draw (fn t) (fun _ => Nat.cast_nonneg _) L0 sizes estimates
    (by norm_num [narrowingRate]) (by linarith only [lower]) top hc.le pen0 trim0 corr0 Δ0
      (scaled_narrowing_denominator_ge_eighth large top) (score t tm).2
  exact update.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (deviation t tm) (by norm_num)))

end

end WeakTotalColoring.OptionTable
