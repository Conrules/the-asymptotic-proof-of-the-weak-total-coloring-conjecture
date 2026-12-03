import WeakTotalColoringMathlib.Theorem18SparsePlanScales
import WeakTotalColoringMathlib.Theorem18SparseRawLoss
import WeakTotalColoringMathlib.Theorem18SparseFootprintScales

namespace WeakTotalColoring

open DenseAssignments SparseStartup NarrowCells ColorCut GraphFinsets VirtualColoring FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n D scale M P : Nat} {G : Graph (Fin n)}
    (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1)))
    (regular : G.Regular D) (J : Nat) (bits : Fin n → Bool)

def prefixStartupInitialBad (quota : Fin n → Nat) (slackPower : Nat) (test : InitialTest n D)
    (ω : (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x) : Bool :=
  initialBad old (denseSparseRestrictions partition old J) (old.missingColor regular) bits
    (old.missingColor_isMissing regular) partition.cutTag quota (prefixNarrowMargin partition)
      (prefixStartupSlack D scale slackPower) test ω

set_option maxRecDepth 1400 in
set_option maxHeartbeats 650000 in
/-- All deterministic and narrow/footprint checks for the canonical
startup law follow at a common degree cutoff. The remaining experiment
inputs are eligibility and the initial row and load tail estimates. -/
theorem eventually_sparse_prefix_startup_plan (scale J slackPower : Nat) (scaleLarge : 6560 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D M P : Nat} {G : Graph (Fin n)},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400)
        (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
        (prepared : NarrowPartition partition old regular) (bits : Fin n → Bool)
        (live : ∀ x, 0 < (crossingHeads G bits x).length)
        (timePositive : 0 < M) (priorityPositive : 0 < P)
        (quota : Fin n → Nat) (extra : ∀ _x : Fin n, FiniteProbability (Fin (D+1) → Bool)),
      Section5CutGood old regular partition.cutTag (prefixMissingCap D) (cutError D) bits →
      (∀ x c, ((neighbors G x).filter (fun y => old.missingColor regular y = c)).card ≤ prefixMissingCap D) →
      4*(prefixMissingCap D+1) ≤ P →
      (∀ x ∈ partition.sparse, D ≤ 10*quota x) →
      (∀ x ∈ partition.sparse, (denseSparseRestrictions partition old J).heavyBlocks x = ∅ →
        (1/8 : ℝ) ≤ ((independentTrials (rowTrials bits live timePositive)).mass
          (neutralEligibleEvent old (denseSparseRestrictions partition old J) (old.missingColor regular) bits x) : ℝ)) →
      (∀ test : InitialTest n D,
        (independentTrials (prefixStartupTrials partition old regular J bits live timePositive priorityPositive extra)).mass
          (prefixStartupInitialBad (M := M) (P := P) partition old regular J bits quota slackPower test) ≤
            prefixStartupFailure D) →
      Nonempty (SparsePrefixStartupPlan partition old regular prepared bits J M P slackPower) := by
  have s0 : 0 < scale := by omega
  obtain ⟨rawCut,raw0,rawLoss⟩ := eventually_prefix_rawLoss_tails.{0} scale 40 scaleLarge
  obtain ⟨footCut,_,footprint⟩ := eventually_prefix_footprint_tails.{0} scale 40 scaleLarge
  obtain ⟨degreeCut,_,degree⟩ := eventually_prefix_augmented_degree scale J scaleLarge
  obtain ⟨rootCut,_,poly⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000016 4 s0
  let cutoff := max (max rawCut footCut) (max (max degreeCut rootCut) (2^40))
  refine ⟨cutoff,raw0.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n D M P G enough partition old regular prepared bits live timePositive priorityPositive quota extra cut
    missingBound grid quotaLower eligible initialTail
  let R := denseSparseRestrictions partition old J
  let L := prepared.layout partition old regular
  let missing := old.missingColor regular
  let neutral := prefixNeutralTarget D scale
  let p := thinningProbability old R missing bits live timePositive priorityPositive neutral
  have neutral0 : 0 ≤ neutral := by dsimp [neutral,prefixNeutralTarget]; positivity
  let p0 := thinningProbability_nonneg old R missing bits live timePositive priorityPositive neutral0
  let p1 := thinningProbability_le_one old R missing bits live timePositive priorityPositive neutral
  let more (x : Fin n) := (uniformFin P priorityPositive).product (extra x)
  let r := dyadicDegreeRoot D scale
  have enoughRaw : rawCut ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans enough)
  have enoughFoot : footCut ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans enough)
  have enoughDegree : degreeCut ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans enough))
  have enoughRoot : rootCut ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans enough))
  have dLarge : 2^40 ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans enough)
  have D8 : 8 ≤ D := (by decide : 8 ≤ (2 : Nat)^40).trans dLarge
  have r0 : 0 < r := dyadicDegreeRoot_pos _ _
  have r1 : 1 ≤ r := Nat.succ_le_of_lt r0
  have room : prefixMissingCap D ≤ r := poly D enoughRoot
  have rLarge : 128 ≤ r := by
    have pow : 1 ≤ (D.log2+1)^4 := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_left 12000016 pow
    change 12000016*1 ≤ prefixMissingCap D at h
    exact (by decide : 128 ≤ 12000016*1).trans (h.trans room)
  have Θ (x : Fin n) : (p x : ℝ) ≤ 1/(r : ℝ)^55 := by
    have pRoot : (128 : ℝ) ≤ r := by exact_mod_cast rLarge
    have r1R : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have power : (r : ℝ)^1 ≤ (r : ℝ)^4 := pow_le_pow_right₀ r1R (by decide)
    have range : (16 : ℝ)/(1/8) ≤ (r : ℝ)^4 := by
      norm_num
      exact pRoot.trans (by simpa only [pow_one] using power)
    exact thinningProbability_le_inverse_root_power old R missing bits live timePositive priorityPositive
      r1 room grid neutral neutral0
      (by simp [neutral,prefixNeutralTarget,r]) (1/8) (by norm_num) range missingBound eligible x
  have cross (x : Fin n) : D ≤ 4*(crossingHeads G bits x).length := by
    have h := (sparse_raw_cut_bounds partition old regular bits cut (cutError_le_degree_over_thousand dLarge)).1 x
    have raw : (D : ℚ) ≤ 4*(crossingHeads G bits x).length := by
      linarith only [h,Nat.cast_nonneg (α := ℚ) D]
    exact_mod_cast raw
  have slack1 : prefixStartupSlack D scale slackPower ≤ 1 := by
    have positive : (0 : ℚ) < r := by exact_mod_cast r0
    have one : (1 : ℚ) ≤ r := by exact_mod_cast r1
    exact (div_le_one (pow_pos positive _)).mpr (one_le_pow₀ one)
  have raw := rawLoss enoughRaw partition old regular prepared bits live timePositive p p0 p1 more cut Θ
  have footprint := footprint enoughFoot partition old bits missing live timePositive p p0 p1 more cross Θ missingBound
  have lawEq : prefixStartupTrials partition old regular J bits live timePositive priorityPositive extra =
      (fun x => (narrowTrials bits live timePositive p p0 p1 x).product (more x)) := by
    funext x
    rfl
  refine ⟨{
    owner := partition.cutTag
    quota := quota
    margin := prefixNarrowMargin partition
    slack := prefixStartupSlack D scale slackPower
    blockCap := 2*D
    augmentedDegreeCap := 2*D
    mass := prefixStartupFailure D
    trials := prefixStartupTrials partition old regular J bits live timePositive priorityPositive extra
    ownerSparse := fun x hx => (partition.cutTag_none x).mpr hx
    quotaLower := quotaLower
    slackLower := le_rfl
    slackUpper := slack1
    augmentedDegree := degree enoughDegree partition old regular
    blockSize := fun b => (partition.blocks_size_linear (by omega) b).2
    scoreMargin := ?_
    rawLossTail := raw
    initialTail := initialTail
    footprintTail := fun b score => by
      rw [lawEq]
      simpa only [NarrowPartition.layout_block,prefixStartupFailure,missing] using footprint b score
    localBudget := prefixStartupLocalBudget D8 }⟩
  intro x _
  simpa only [prefixNarrowMarginCharge,Layout.degreeInto,NarrowPartition.layout_block] using
    (prefixNarrowMargin_bounds partition x).1

end

end WeakTotalColoring
