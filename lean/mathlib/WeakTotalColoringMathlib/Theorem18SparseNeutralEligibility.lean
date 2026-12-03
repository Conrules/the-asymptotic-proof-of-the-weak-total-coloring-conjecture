import WeakTotalColoringMathlib.SparseNeutralEligibilityLower
import WeakTotalColoringMathlib.Theorem18StartupParameters
import WeakTotalColoringMathlib.Theorem18SparsePlanScales
import WeakTotalColoringMathlib.SparseStartupPriority

namespace WeakTotalColoring

open scoped Classical
open DenseAssignments ColorCut VirtualColoring VirtualAuxiliary SparseStartup FiniteProbability

noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)}

def prefixCutBalanceError (D : Nat) : ℝ :=
  (cutError D : ℝ) + (cutMissingCap 12000016 D : ℝ)/2

def prefixNeutralEligibilityCutoff : Nat := 256*1000^4

theorem prefixCutBalanceError_small_of_fourth (large : prefixNeutralEligibilityCutoff ≤ D)
    (fourth : (cutError D + (cutMissingCap 12000016 D : ℚ)/2)^4 ≤ 256*(D:ℚ)^3) :
    prefixCutBalanceError D ≤ (D : ℝ)/1000 := by
  have d : (256*1000^4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast large
  have d0 : (0 : ℝ) ≤ D := by positivity
  have h := (Rat.cast_le (K := ℝ)).mpr fourth
  push_cast at h
  have comparison : (256 : ℝ)*(D:ℝ)^3 ≤ ((D:ℝ)/1000)^4 := by
    calc
      _ = ((256*1000^4 : ℝ)*(D:ℝ)^3)/1000^4 := by ring
      _ ≤ ((D:ℝ)*(D:ℝ)^3)/1000^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right d (by positivity)) (by positivity)
      _ = _ := by ring
  unfold prefixCutBalanceError
  exact le_of_pow_le_pow_left₀ (by decide : (4:Nat) ≠ 0) (by positivity) (h.trans comparison)

/-- The fixed proposal clock and actual balanced cut supply the neutral
eligibility input of the canonical sparse startup plan. -/
theorem prefix_neutral_eligibility_of_balancedCut
    {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
    {m : 0 < virtualProposalClock D} {ε : Rat} {light : Nat}
    (initial : BalancedPartitionCut partition regular m ε light)
    (large : prefixNeutralEligibilityCutoff ≤ D)
    (live : ∀ x, 0 < (crossingHeads G initial.bits x).length) (J : Nat) :
    ∀ x ∈ partition.sparse, (denseSparseRestrictions partition initial.coloring J).heavyBlocks x = ∅ →
      (1/8 : ℝ) ≤ ((independentTrials (rowTrials initial.bits live m)).mass
        (neutralEligibleEvent initial.coloring (denseSparseRestrictions partition initial.coloring J)
          (initial.coloring.missingColor regular) initial.bits x) : ℝ) := by
  let E := prefixCutBalanceError D
  have balance : CutBalance initial.coloring initial.bits E :=
    cutBalance_of_section5CutGood initial.coloring initial.bits partition.cutTag regular initial.cut
  have slack : E ≤ (D : ℝ)/1000 := prefixCutBalanceError_small_of_fourth large initial.cutoff
  have d : 1000000 ≤ D := (by decide : 1000000 ≤ prefixNeutralEligibilityCutoff).trans large
  have grid : D ≤ virtualProposalClock D := by
    unfold virtualProposalClock
    exact ((pow_one D).ge.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 4))).trans (Nat.le_add_right _ _)
  intro x sparse nonheavy
  exact neutralEligible_mass_lower_of_cutBalance initial.coloring
    (denseSparseRestrictions partition initial.coloring J) (initial.coloring.missingColor regular)
    initial.bits live m regular balance d grid slack sparse nonheavy

/-- The canonical neutral target can be attained by its actual thinning
coin at every eligible sparse nonheavy source. -/
theorem eventually_prefix_neutral_calibrates (scale : Nat) (positive : 0 < scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n P : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400}
        {regular : G.Regular D} {m : 0 < virtualProposalClock D} {ε : Rat} {light : Nat}
        (initial : BalancedPartitionCut partition regular m ε light)
        (live : ∀ x, 0 < (crossingHeads G initial.bits x).length) (priority : 0 < P)
        (grid : 4*(prefixMissingCap D+1) ≤ P) (J : Nat),
        let R := denseSparseRestrictions partition initial.coloring J
        ∀ x ∈ R.sparse, R.heavyBlocks x = ∅ →
          prefixNeutralTarget D scale ≤ beforeThinningMass initial.coloring R
            (initial.coloring.missingColor regular) initial.bits live m priority x := by
  obtain ⟨capCut, cap0, cap⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000016 4 positive
  obtain ⟨rootCut, _, root⟩ := eventually_dyadicDegreeRoot_ge scale 128 positive
  let cutoff := max prefixNeutralEligibilityCutoff (max capCut rootCut)
  have positiveCut : 0 < cutoff := cap0.trans_le ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  refine ⟨cutoff, positiveCut, ?_⟩
  intro D large n P G partition regular m ε light initial live priority grid J
  dsimp only
  intro x sparse nonheavy
  let R := denseSparseRestrictions partition initial.coloring J
  let K := prefixMissingCap D
  let r := dyadicDegreeRoot D scale
  have r0 : 0 < r := dyadicDegreeRoot_pos _ _
  have Ksmall : K ≤ r := cap D ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans large))
  have r128 : 128 ≤ r := root D ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans large))
  have rR : (128 : ℝ) ≤ r := by exact_mod_cast r128
  have KsmallR : (K : ℝ) ≤ r := by exact_mod_cast Ksmall
  have eligible := prefix_neutral_eligibility_of_balancedCut initial
    ((Nat.le_max_left _ _).trans large) live J x sparse nonheavy
  have lower := beforeThinningMass_lower_of_eligible (initial.coloring.missingColor regular) priority
    initial.coloring R initial.bits live m x K (1/8) (by norm_num)
    (initial.missingNeighbor x (initial.coloring.missingColor regular x)) grid eligible
  have denominator : (64 : ℝ)*((K : ℝ)+1) ≤ (r : ℝ)^60 := by
    calc
      _ ≤ 128*(r : ℝ) := by linarith only [KsmallR,rR]
      _ ≤ (r : ℝ)*(r : ℝ) := mul_le_mul_of_nonneg_right rR (by positivity)
      _ = (r : ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [rR]) (by decide)
  apply (Rat.cast_le (K := ℝ)).mp
  calc
    _ = 1/(r : ℝ)^60 := by unfold prefixNeutralTarget; push_cast; rfl
    _ ≤ 1/(64*((K : ℝ)+1)) := div_le_div_of_nonneg_left zero_le_one (by positivity) denominator
    _ = (1/8 : ℝ)/(8*((K : ℝ)+1)) := by
      rw [div_div]
      congr 1
      ring
    _ ≤ _ := lower

end

end WeakTotalColoring
