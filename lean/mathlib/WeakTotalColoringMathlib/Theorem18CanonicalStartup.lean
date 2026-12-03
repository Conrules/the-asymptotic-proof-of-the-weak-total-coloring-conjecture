import WeakTotalColoringMathlib.Theorem18StartupLoadProof
import WeakTotalColoringMathlib.Theorem18StartupBridge

namespace WeakTotalColoring

open DenseAssignments SparseStartup ColorCut GraphFinsets VirtualColoring VirtualAuxiliary
  FiniteProbability Rainbow.PaletteSampling
open scoped Classical BigOperators
noncomputable section

def prefixPriorityClock (D : Nat) : Nat := 4*(prefixMissingCap D+1)

theorem prefixPriorityClock_positive (D : Nat) : 0<prefixPriorityClock D := by
  unfold prefixPriorityClock
  positivity

variable {n D scale : Nat} {G : Graph (Fin n)}
variable {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
variable (initial : BalancedPartitionCut partition regular (virtualProposalClock_positive D) 1
  (denseHeavyThreshold D scale+1)) (J : Nat)

theorem prefix_crossing_positive (Dpos : 0<D) (large : 2^40≤D) :
    ∀ x, 0<(crossingHeads G initial.bits x).length := by
  intro x
  have h := (sparse_raw_cut_bounds partition initial.coloring regular initial.bits initial.cut
    (cutError_le_degree_over_thousand large)).1 x
  have positive : (0:Rat)<(499/1000:Rat)*(D:Rat) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Dpos)
  exact_mod_cast positive.trans_le h

/-- The remaining initial probability comparisons for the specified
finite experiment on an actual Section 5 cut. -/
structure CanonicalStartupEstimates (live : ∀ x, 0<(crossingHeads G initial.bits x).length) : Prop where
  eligible : ∀ x ∈ partition.sparse, (denseSparseRestrictions partition initial.coloring J).heavyBlocks x=∅ →
    (1/8:ℝ)≤((independentTrials (rowTrials initial.bits live (virtualProposalClock_positive D))).mass
      (neutralEligibleEvent initial.coloring (denseSparseRestrictions partition initial.coloring J)
        (initial.coloring.missingColor regular) initial.bits x):ℝ)
  loads : PrefixLoadChargeMeans partition initial.coloring regular J initial.bits live
    (virtualProposalClock_positive D) (prefixPriorityClock_positive D)
  rows : ∀ x,
    (independentTrials (prefixStartupTrials partition initial.coloring regular J initial.bits live
      (virtualProposalClock_positive D) (prefixPriorityClock_positive D) (prefixExtraTrials D scale))).mass
      (prefixStartupInitialBad partition initial.coloring regular J initial.bits
        (prefixStartupQuota partition initial.coloring J) 500 (x,none))≤prefixStartupFailure D

set_option maxRecDepth 1700 in
set_option maxHeartbeats 1000000 in
theorem theorem_1_8_of_canonical_startup (scale J : Nat)
    (largeScale : 32768*500≤scale) (deep : 2≤J) (degreeErrors : degreeErrorExponent 8≤8*J)
    (estimates : ∃ cutoff : Nat, ∀ D≥cutoff,
      ∀ {n : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
        (initial : BalancedPartitionCut partition regular (virtualProposalClock_positive D) 1
          (denseHeavyThreshold D scale+1))
        (live : ∀ x, 0<(crossingHeads G initial.bits x).length),
      PrefixStartupGeometry partition initial.coloring J → PrefixStartupMargins partition initial.coloring J →
      CanonicalStartupEstimates initial J live) : Theorem18.{u} := by
  have scaleLarge : 6560≤scale := by omega
  have scalePositive : 0<scale := by omega
  obtain ⟨aCut,aPos,aux⟩ := eventually_prefix_startup_geometry scale J scaleLarge
  obtain ⟨pCut,_,plan⟩ := eventually_sparse_prefix_startup_plan scale J 500 scaleLarge
  obtain ⟨lCut,_,loads⟩ := eventually_prefix_load_tests scale scaleLarge
  obtain ⟨rCut,_,root⟩ := eventually_dyadicDegreeRoot_ge scale 400 scalePositive
  obtain ⟨eCut,valid⟩ := estimates
  apply theorem_1_8_of_startup_plan scale J 500 scaleLarge largeScale deep degreeErrors 1 (by norm_num) le_rfl
  let cutoff := max (max (max aCut pCut) (max lCut rCut)) (max eCut (2^40))
  refine ⟨cutoff,?_⟩
  intro D large n G partition regular initial prepared
  have aBig : aCut≤D := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans large))
  have pBig : pCut≤D := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans large))
  have lBig : lCut≤D := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans large))
  have rBig : rCut≤D := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans large))
  have eBig : eCut≤D := (le_max_left _ _).trans ((le_max_right _ _).trans large)
  have dBig : 2^40≤D := (le_max_right _ _).trans ((le_max_right _ _).trans large)
  have Dpos : 0<D := aPos.trans_le aBig
  let live := prefix_crossing_positive initial Dpos dBig
  have geo := aux aBig partition initial.coloring regular
  have margins := prefix_startup_margins partition initial.coloring J geo Dpos scaleLarge (root D rBig)
  have h := valid D eBig initial live geo margins
  let time := virtualProposalClock_positive D
  let priority := prefixPriorityClock_positive D
  let extra := prefixExtraTrials (n := n) D scale
  let quota := prefixStartupQuota partition initial.coloring J
  refine ⟨prefixPriorityClock D,plan pBig partition initial.coloring regular prepared initial.bits live time priority
    quota extra initial.cut initial.missingNeighbor le_rfl margins.quotaLower h.eligible ?_⟩
  rintro ⟨x,_ | kind⟩
  · exact h.rows x
  · exact loads lBig partition initial.coloring regular J initial.bits live time priority geo margins initial.cut
      initial.missingNeighbor h.loads x kind

end
end WeakTotalColoring
