import WeakTotalColoringMathlib.Theorem18StartupRowRates
import WeakTotalColoringMathlib.Theorem18SparsePlanConstruction
import WeakTotalColoringMathlib.Theorem18StartupMargins

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets VirtualColoring ColorCut FiniteProbability PointChoices
open scoped Classical BigOperators
noncomputable section

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1300000 in
/-- The row branch of the canonical sparse startup test has the
required graph-uniform failure bound. The virtual quiet marginal and
the neutral thinning calibration are its probabilistic inputs. -/
theorem eventually_prefixStartup_row_tail (scale J slackPower : Nat) (largeScale : 6560 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff, ∀ {n M P : Nat} {G : Graph (Fin n)}
      (partition : DenseDecomposition G D scale 400) {regular : G.Regular D} {timePositive : 0 < M}
      {ε : Rat} {light : Nat} (setup : BalancedPartitionCut partition regular timePositive ε light)
      (geometry : PrefixStartupGeometry partition setup.coloring J)
      (timeLarge : D ≤ M)
      (nonempty : ∀ i, 0 < (crossingHeads G setup.bits i).length) (priorityPositive : 0 < P),
      let R := denseSparseRestrictions partition setup.coloring J
      let missing := setup.coloring.missingColor regular
      (∀ x ∈ R.sparse, ∀ c, |(proposalLaw setup.bits nonempty timePositive).mass
        (neighborColorQuiet setup.coloring setup.bits x c)-prefixAuxiliaryOccupancy (D := D) G x| ≤
          rootRate (dyadicDegreeRoot D scale) 550) →
      (∀ u ∈ R.sparse, R.heavyBlocks u = ∅ → prefixNeutralTarget D scale ≤
        beforeThinningMass setup.coloring R missing setup.bits nonempty timePositive priorityPositive u) →
      ∀ x, (independentTrials (prefixStartupTrials partition setup.coloring regular J setup.bits nonempty
        timePositive priorityPositive (prefixExtraTrials D scale))).mass
        (prefixStartupInitialBad (M := M) (P := P) partition setup.coloring regular J setup.bits
          (prefixStartupQuota partition setup.coloring J) slackPower (x,none)) ≤ prefixStartupFailure D := by
  obtain ⟨rootCut,rootPos,rootLarge⟩ := eventually_dyadicDegreeRoot_ge scale 10000 (by omega)
  obtain ⟨deviationCut,_,deviations⟩ := eventually_startup_row_deviations.{0} scale (by omega)
  refine ⟨max rootCut deviationCut,rootPos.trans_le (Nat.le_max_left _ _),?_⟩
  intro D large n M P G partition regular timePositive ε light setup geometry timeLarge nonempty priorityPositive
  dsimp only
  intro quiet calibrated x
  let r := dyadicDegreeRoot D scale
  let old := setup.coloring
  let bits := setup.bits
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let rate := prefixExtraRate D scale
  let quota := prefixStartupQuota partition old J
  let margin := prefixNarrowMargin partition
  let law := independentTrials (prefixStartupTrials partition old regular J bits nonempty timePositive priorityPositive
    (prefixExtraTrials D scale))
  let loss : ℝ := (margin x : ℝ)/(D : ℝ)
  let room := prefixExteriorFraction partition x
  let p := prefixAuxiliaryOccupancy (D := D) G x
  let F := prefixFailureLimit
  let τ : ℝ := prefixNeutralTarget D scale
  let δ := prefixRowError D scale
  let z := startupRowDeviationError D scale
  let drop := prefixDropBudget D scale
  let failure := prefixStartupInitialBad (M := M) (P := P) partition old regular J bits quota slackPower (x,none)
  change law.mass failure ≤ prefixStartupFailure D
  by_cases sparse : x ∈ R.sparse
  · have bigRoot := rootLarge D ((Nat.le_max_left _ _).trans large)
    have Dpos : 0 < D := by have := setup.degree; omega
    have numeric := prefix_startup_margins partition old J geometry Dpos largeScale
      ((by decide : 400 ≤ 10000).trans bigRoot)
    have moments := prefixStartup_row_rates partition setup geometry largeScale bigRoot timeLarge
      nonempty priorityPositive x sparse (quiet x sparse) calibrated
    have tails : RowDeviation old R missing bits partition.cutTag x rate law z (1/(D : ℝ)^50) :=
      deviations D ((Nat.le_max_right _ _).trans large) old R missing bits partition.cutTag
        nonempty timePositive priorityPositive (prefixNeutralTarget D scale) (by unfold prefixNeutralTarget; positivity)
        (fun _ => rate) (fun _ => prefixExtraRate_nonneg D scale) (fun _ => prefixExtraRate_le_one D scale)
        regular setup.missingNeighbor moments.crossing x
    have r0 : 0 < r := dyadicDegreeRoot_pos D scale
    have τEq : τ = rootRate r 60 := by dsimp only [τ]; unfold prefixNeutralTarget rootRate; push_cast; rfl
    have τ0 : 0 ≤ τ := by rw [τEq]; exact rootRate_nonneg _ _
    have δsmall : δ ≤ τ := by
      rw [τEq]
      exact rootRate_antitone r0 (by decide : 60 ≤ 530)
    have d0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by have := setup.degree; omega)
    have loss0 : 0 ≤ loss := div_nonneg (Nat.cast_nonneg _) d0.le
    have pLower : F ≤ p :=
      (le_add_of_nonneg_right (mul_nonneg (rootRate_nonneg _ _) (add_nonneg (rootRate_nonneg _ _)
        (geometry.exterior x).1))).trans (geometry.occupancy x sparse)
    have p0 : 0 ≤ p := (by linarith only [prefixFailureLimit_half_le] : 0 ≤ F).trans pLower
    have F0 : 0 ≤ F := by linarith only [prefixFailureLimit_half_le]
    have positive (_ : R.heavyBlocks x = ∅) : 0 ≤ (D : ℝ)/2*(F*(p-τ)-2*loss-δ) :=
      numeric.nonheavyQuotaBase x sparse
    have rare (heavy : (R.heavyBlocks x).Nonempty) : τ ≤ room/50 :=
      numeric.rareTarget x sparse (Finset.nonempty_iff_ne_empty.mp heavy)
    have rateRoom (heavy : (R.heavyBlocks x).Nonempty) : 50*(τ+drop+loss) ≤ (rate : ℝ)*room :=
      numeric.extraScale x sparse (Finset.nonempty_iff_ne_empty.mp heavy)
    have other (_ : (R.heavyBlocks x).Nonempty) :
        ((R.forbidden x).card : ℝ)+((R.artificialNeighbors (G := G) x).card : ℝ) ≤ (D : ℝ)*drop := by
      have score := geometry.forbiddenAndAdded x
      have available : 0 ≤ (D : ℝ)*drop := mul_nonneg d0.le (rootRate_nonneg _ _)
      linarith only [score,available]
    have marginCap : (margin x : ℝ) ≤ (D : ℝ)*loss := by
      dsimp only [loss]
      field_simp
      exact le_rfl
    have lowerRow (ω : OptionSample G bits D M P)
        (checks : RowChecks old R missing bits partition.cutTag law x rate z ω)
        (sparseHere : x ∈ R.sparse)
        (openRow : ¬ (startupSelection old R missing bits ω (old.missingColor_isMissing regular)).Domain x) :
        quota x+margin x ≤ ((initialTable old R missing bits partition.cutTag ω
          (old.missingColor_isMissing regular)).row x).length := by
      change (if R.heavyBlocks x=∅ then nonheavyQuota F p τ loss δ D else heavyQuota F p τ drop D)+margin x ≤ _
      have lower := rowChecks_quota_lower old R missing bits partition.cutTag law x
        (old.missingColor_isMissing regular) (margin x) checks sparseHere openRow
        (prefixExtraRate_nonneg _ _) (prefixExtraRate_le_one _ _) (by unfold z startupRowDeviationError; positivity)
        F0 prefixFailureLimit_le_one p0 τ0 (show 0 ≤ drop from rootRate_nonneg _ _) loss0 δsmall moments.ordinary positive
        (fun h => moments.extra (Finset.nonempty_iff_ne_empty.mp h)) moments.neutral moments.extraError
        rare rateRoom other marginCap
      by_cases nonheavy : R.heavyBlocks x=∅
      · simpa only [if_pos nonheavy] using lower
      · simpa only [if_neg nonheavy] using lower
    have emitted := initialBad_row_mass_le_of_checks old R missing bits partition.cutTag law x tails
      (by positivity) (old.missingColor_isMissing regular) quota margin (prefixStartupSlack D scale slackPower) lowerRow
    have degreeTwo : (2 : ℝ) ≤ D := by exact_mod_cast setup.degree
    have powerTen : 6 ≤ (D : ℝ)^10 :=
      (by norm_num : (6 : ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) degreeTwo _)
    apply (Rat.cast_le (K := ℝ)).mp
    unfold prefixStartupFailure
    push_cast
    refine emitted.trans ?_
    calc
      _ = 6/(D : ℝ)^50 := by rw [← mul_div_assoc,mul_one]
      _ ≤ (D : ℝ)^10/(D : ℝ)^50 := div_le_div_of_nonneg_right powerTen (pow_nonneg d0.le _)
      _ = _ := by
        rw [← show (D : ℝ)^40*(D : ℝ)^10 = (D : ℝ)^50 by rw [← pow_add]]
        field_simp
  · have eq : failure = fun _ => false := by
      funext ω
      apply Bool.eq_false_iff.mpr
      intro bad
      have hit : x ∈ R.sparse ∧ ¬ (startupSelection old R missing bits ω
            (old.missingColor_isMissing regular)).Domain x ∧
          ((initialTable old R missing bits partition.cutTag ω
            (old.missingColor_isMissing regular)).row x).length < quota x+margin x :=
        of_decide_eq_true bad
      exact sparse hit.1
    rw [eq,mass_const]
    simp [prefixStartupFailure]

end
end WeakTotalColoring
