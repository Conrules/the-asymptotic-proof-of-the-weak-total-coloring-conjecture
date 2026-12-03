import WeakTotalColoringMathlib.OptionWeightedScaledRound
import WeakTotalColoringMathlib.OptionWeightedTerminalThresholds

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u
variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def weightedMassAllowance {I : Type u} (rounds : Nat) (initial increment : I → ℚ)
    (remaining : Nat) (t : I) : ℚ :=
  initial t + ((rounds-remaining : Nat) : ℚ)*increment t

theorem weightedMassAllowance_le {I : Type u} (rounds : Nat) (initial increment : I → ℚ)
    (remaining : Nat) (t : I) (nonnegative : 0 ≤ increment t) :
    weightedMassAllowance rounds initial increment remaining t ≤ weightedMassAllowance rounds initial increment 0 t := by
  unfold weightedMassAllowance
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (show rounds-remaining ≤ rounds-0 by omega)) nonnegative)

theorem weightedMassAllowance_step {I : Type u} (rounds : Nat) (initial increment : I → ℚ)
    (remaining : Nat) (t : I) (step : remaining+1 ≤ rounds) :
    weightedMassAllowance rounds initial increment (remaining+1) t + increment t =
      weightedMassAllowance rounds initial increment remaining t := by
  have natEq : rounds-remaining = (rounds-(remaining+1))+1 := by omega
  simp only [weightedMassAllowance, natEq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem scaledWeightedGrowth_ge_one (R : Nat) : 1 ≤ scaledWeightedGrowth R := by
  unfold scaledWeightedGrowth scaledErrorCorrelation narrowingRate narrowingSlackPenalty narrowingTrim
  have h : 0 ≤ 8*((3/32 : ℚ)*(45/(R : ℚ)^14)+88/(R : ℚ)^14+1/(R : ℚ)+1/((R^14 : Nat) : ℚ)) := by positivity
  linarith only [h]

set_option maxHeartbeats 600000 in
/-- A graph-uniform quantitative weighted selection criterion for
Section 6. Its hypotheses are scalar inequalities on the chosen scales. -/
theorem WeightedTestFamily.exists_selection_with_thresholds {I : Type u} {T : Finset I}
    {P : WeightedTestParameters I q} {coeff : I → A.Id → Nat}
    (family : A.WeightedTestFamily T P coeff) (J : Graph (Fin n))
    {D R rows power rounds atomSize : Nat} (D0 : 0 < D) (large : 720 ≤ R)
    (powerLarge : 300 ≤ power) (degree : D ≤ R^16) (atomPositive : 0 < atomSize)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → 8^rounds * R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^(49+(power+power)))
    {s : ℚ} (s0 : 0 < s) (s1 : s ≤ 1)
    (heads : ∀ y, A.headLoad y ≤ 1-s) (colors : ∀ x c, A.conflictLoad J x c ≤ 1-s)
    (loadBudget : 8*narrowingLoadError R+32*(narrowingSlackPenalty R+narrowingTrim R+1/((R^14 : Nat) : ℚ)) ≤
      ((1/(1-narrowingRate*(3/50))-1)/2)*s)
    (fuel : 1-(3/50 : ℚ) < (slackMultiplier narrowingRate (3/50))^rounds*s)
    (initial increment threshold : I → ℚ)
    (capPositive : ∀ t ∈ T, 0 < P.cap t)
    (rowLimit : ∀ t ∈ T, P.total t ≤ rows)
    (inc0 : ∀ t ∈ T, 0 ≤ increment t)
    (massInitial : ∀ t ∈ T, A.weightedOptionMass (fun e => (coeff t e : ℚ)) ≤ initial t)
    (growth : ∀ t ∈ T, (scaledWeightedGrowth R-1)*
      weightedMassAllowance rounds initial increment 0 t + 8*P.deviationBudget D R t ≤ increment t)
    (localBudget : 4*(3*(1/(R : ℚ)^power))*
      ((((max (10*(D+1)^3) rows)*
        ((2*D+1)^5*(q+2)+(D*P.multiplicity+(2*D+1)^4*D*P.multiplicity)) : Nat) : ℚ)+1) ≤ 1)
    (atomBudget : (D : ℝ)*P.multiplicity*(2*(1/2 : ℝ)^atomSize) ≤ 1/100)
    (thresholdSize : ∀ t ∈ T, 2*(((P.cap t).log2 : ℚ)+1)*(P.cap t : ℚ)*((atomSize : ℚ)+1) ≤ threshold t)
    (thresholdMean : ∀ t ∈ T, 48*(((P.cap t).log2 : ℚ)+1)*
      weightedMassAllowance rounds initial increment 0 t ≤ threshold t)
    (proposalExp : ∀ t ∈ T,
      Real.exp (-(threshold t : ℝ)/(8*(P.cap t : ℝ))) ≤ (3*(1/(R : ℚ)^power) : ℚ)) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ t ∈ T, (A.selectedScore choice (coeff t) : ℚ) ≤ ((rounds : ℚ)+1)*threshold t := by
  let M := weightedMassAllowance rounds initial increment
  let valid := fun (B : OptionTable old) (cf : I → B.Id → Nat) => B.WeightedTestFamily T P cf
  have rawPositive (t : I) (tm : t ∈ T) : 0 < threshold t := by
    have h : (0 : ℚ) < P.cap t := by exact_mod_cast capPositive t tm
    exact (by positivity : 0 < 2*(((P.cap t).log2 : ℚ)+1)*(P.cap t : ℚ)*((atomSize : ℚ)+1)).trans_le
      (thresholdSize t tm)
  have capR : 8 ≤ R^14 := by
    have r8 : 8 ≤ R := by omega
    exact r8.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 1 ≤ 14))
  have pen0 : 0 ≤ narrowingSlackPenalty R := by unfold narrowingSlackPenalty; positivity
  have trim0 : 0 ≤ narrowingTrim R := by unfold narrowingTrim; positivity
  have error0 : 0 ≤ narrowingLoadError R := by unfold narrowingLoadError; positivity
  have startMass : ∀ t ∈ T, A.weightedOptionMass (fun e => (coeff t e : ℚ)) ≤ M rounds t := by
    intro t tm
    simpa only [M,weightedMassAllowance,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero] using massInitial t tm
  have fuel' : 1-(3/50 : ℚ) < (slackMultiplier narrowingRate (3/50))^rounds*(1-(1-s)) := by
    simpa only [sub_sub_cancel] using fuel
  let start : A.WeightedNarrowingState T (M rounds) (valid A) := ⟨coeff,family,startMass⟩
  suffices chosen : ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ t ∈ T, (A.selectedScore choice (coeff t) : ℚ) ≤ (rounds : ℚ)*threshold t+threshold t by
    obtain ⟨choice,compat,score⟩ := chosen
    exact ⟨choice,compat,fun t tm => (score t tm).trans_eq (by rw [add_mul,one_mul])⟩
  refine A.exists_selection_of_weighted_narrowing_rounds J T rounds M threshold threshold valid
    (fun t tm => (rawPositive t tm).le) (by norm_num [narrowingRate]) (by norm_num [narrowingRate])
    s0 pen0 trim0 error0 capR (narrowingLossUpper large) loadBudget ?_ ?_
    (load := 1-s) (sub_nonneg.mpr s1) le_rfl heads colors sizes fuel' start
  · intro B k _ state headCap colorCap
    refine state.valid.exists_terminal_thresholds B J headCap colorCap atomPositive dG threshold capPositive
      thresholdSize ?_ atomBudget
    intro t tm
    have mass := (state.mass t tm).trans (weightedMassAllowance_le rounds initial increment k t (inc0 t tm))
    exact (mul_le_mul_of_nonneg_left mass (by positivity)).trans (thresholdMean t tm)
  · intro B r lower top headCap colorCap rowSizes k step state
    have r1 : r ≤ 1 := by linarith only [top,s0]
    have maxMass (t : I) (tm : t ∈ T) :
        B.weightedOptionMass (fun e => (state.coeff t e : ℚ)) ≤ M 0 t :=
      (state.mass t tm).trans (weightedMassAllowance_le rounds initial increment (k+1) t (inc0 t tm))
    have rawCheck (t : I) (tm : t ∈ T) :
        0 < threshold t ∧ (scaledProposalRate : ℝ)*
          (B.weightedOptionMass (fun e => (state.coeff t e : ℚ)) : ℝ) ≤ (threshold t : ℝ)/2 ∧
        Real.exp (-(threshold t : ℝ)/(8*(P.cap t : ℝ))) ≤ (3*(1/(R : ℚ)^power) : ℚ) := by
      refine ⟨rawPositive t tm,?_,proposalExp t tm⟩
      have upper := (mul_le_mul_of_nonneg_left (maxMass t tm)
        (show 0 ≤ 48*(((P.cap t).log2 : ℚ)+1) by positivity)).trans (thresholdMean t tm)
      let W := B.weightedOptionMass (fun e => (state.coeff t e : ℚ))
      have W0 : 0 ≤ W := Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (by unfold weight; positivity)
      have h : (0 : ℚ) ≤ ((P.cap t).log2 : ℚ)*W := by positivity
      have bound : scaledProposalRate*W ≤ threshold t/2 := by
        unfold scaledProposalRate
        change 48*(((P.cap t).log2 : ℚ)+1)*W ≤ threshold t at upper
        nlinarith only [upper,W0,h]
      exact_mod_cast bound
    obtain ⟨draw,stats,familyNext,test⟩ := state.valid.exists_scaled_round B J D0 large powerLarge degree dG dJ
      rowSizes expSmall lower.le r1 headCap colorCap threshold capPositive rowLimit localBudget rawCheck
    refine ⟨draw,stats,familyNext,fun t tm => (test t tm).1,?_⟩
    intro t tm
    let W := B.weightedOptionMass (fun e => (state.coeff t e : ℚ))
    let g := scaledWeightedGrowth R-1
    have g0 : 0 ≤ g := sub_nonneg.mpr (scaledWeightedGrowth_ge_one R)
    have δ : g*W+8*P.deviationBudget D R t ≤ increment t :=
      (add_le_add (mul_le_mul_of_nonneg_left (maxMass t tm) g0) le_rfl).trans (growth t tm)
    refine (test t tm).2.trans ?_
    have nextMass : M (k+1) t+increment t = M k t :=
      weightedMassAllowance_step rounds initial increment k t step
    rw [← nextMass]
    have total := add_le_add (state.mass t tm) δ
    change W+(g*W+8*P.deviationBudget D R t) ≤ M (k+1) t+increment t at total
    change scaledWeightedGrowth R*W+8*P.deviationBudget D R t ≤ _
    have split : scaledWeightedGrowth R*W+8*P.deviationBudget D R t =
        W+(g*W+8*P.deviationBudget D R t) := by
      dsimp only [g]
      rw [sub_mul, one_mul]
      abel
    exact split.le.trans total

end

end WeakTotalColoring.OptionTable
