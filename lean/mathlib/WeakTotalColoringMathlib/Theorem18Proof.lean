import WeakTotalColoringMathlib.Theorem18CanonicalStartup
import WeakTotalColoringMathlib.Theorem18PrefixNeutralQuiet
import WeakTotalColoringMathlib.Theorem18StartupRowTail
import WeakTotalColoringMathlib.Theorem18SparseNeutralEligibility
import WeakTotalColoringMathlib.Theorem18QuietRates
import WeakTotalColoringMathlib.VirtualQuietPairProbability
import WeakTotalColoringMathlib.Theorem19Proof

namespace WeakTotalColoring

open DenseAssignments SparseStartup ColorCut VirtualColoring VirtualAuxiliary Rainbow.PaletteSampling
open scoped Classical BigOperators
noncomputable section

universe u

/-- The stochastic inputs are selected on the actual balanced cut and
the exact finite startup experiment. -/
theorem theorem_1_8_from_quiet_pair_bound (scale J : Nat) (scaleLarge : 32768*500≤scale) (deep : 2≤J)
    (degreeErrors : degreeErrorExponent 8≤8*J)
    (pairs : ∀ {n D : Nat} {G : Graph (Fin n)}
      {partition : DenseDecomposition G D scale 400} {regular : G.Regular D}
      (initial : BalancedPartitionCut partition regular (virtualProposalClock_positive D) 1
        (denseHeavyThreshold D scale+1))
      (live : ∀ x, 0<(crossingHeads G initial.bits x).length),
      PrefixStartupGeometry partition initial.coloring J → 40000≤dyadicDegreeRoot D scale →
      ∀ x (c d : Fin (D+1)), c≠d →
        jointError initial.bits live (virtualProposalClock_positive D)
          (neighborColorQuiet initial.coloring initial.bits x c)
          (neighborColorQuiet initial.coloring initial.bits x d)≤30000/(D:ℝ)) :
    Theorem18.{u} := by
  have sLarge : 6560≤scale := by omega
  have scalePos : 0<scale := by omega
  obtain ⟨qCut,_,quiet⟩ := eventually_prefix_colorQuiet_error scale (by omega)
  obtain ⟨rCut,_,roots⟩ := eventually_dyadicDegreeRoot_ge scale 40000 scalePos
  obtain ⟨cCut,_,calibration⟩ := eventually_prefix_neutral_calibrates scale scalePos
  obtain ⟨tCut,_,row⟩ := eventually_prefixStartup_row_tail scale J 500 sLarge
  apply theorem_1_8_of_canonical_startup scale J scaleLarge deep degreeErrors
  let cutoff := max (max qCut rCut) (max (max cCut tCut) prefixNeutralEligibilityCutoff)
  refine ⟨cutoff,?_⟩
  intro D big n G partition regular initial live geo margins
  have qBig : qCut≤D := (le_max_left _ _).trans ((le_max_left _ _).trans big)
  have rBig : rCut≤D := (le_max_right _ _).trans ((le_max_left _ _).trans big)
  have cBig : cCut≤D := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans big))
  have tBig : tCut≤D := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans big))
  have eligBig : prefixNeutralEligibilityCutoff≤D := (le_max_right _ _).trans ((le_max_right _ _).trans big)
  have enoughD : 2^40≤D := (by decide : 2^40≤prefixNeutralEligibilityCutoff).trans eligBig
  have dPos : 0<D := by have := initial.degree; omega
  have dClock : D≤virtualProposalClock D := by
    have h : D≤D^4 := by simpa only [pow_one] using Nat.pow_le_pow_right dPos (by decide : 1≤4)
    exact h.trans (Nat.le_add_right _ _)
  let priority := prefixPriorityClock_positive D
  have grid : 4*(prefixMissingCap D+1)≤prefixPriorityClock D := le_rfl
  have qb (x : Fin n) (_ : x∈partition.sparse) (c : Fin (D+1)) := quiet D qBig initial live x c
  have calibrated := calibration D cBig initial live priority grid J
  have rootLarge := roots D rBig
  have neutral := prefix_neutral_quiet_lower partition initial live priority geo sLarge rootLarge qb calibrated
    (pairs initial live geo rootLarge)
  have joint := prefix_load_joint_bounds partition initial live priority geo sLarge
    ((by decide : 10000≤40000).trans rootLarge) dClock qb calibrated neutral
  have crossing (x : Fin n) : D≤4*(crossingHeads G initial.bits x).length := by
    have h := (sparse_raw_cut_bounds partition initial.coloring regular initial.bits initial.cut
      (cutError_le_degree_over_thousand enoughD)).1 x
    have w : (D:Rat)≤4*(crossingHeads G initial.bits x).length := by
      linarith only [h,Nat.cast_nonneg (α := Rat) D]
    exact_mod_cast w
  have palette := startupTrial_inverse_palette_bound initial.bits dPos crossing
  exact ⟨prefix_neutral_eligibility_of_balancedCut initial eligBig live J,
    prefix_load_charge_means partition initial.coloring regular J initial.bits live
      (virtualProposalClock_positive D) priority geo dPos palette joint,
    row D tBig partition initial geo dClock live priority qb calibrated⟩

/-- The asymptotic weak total coloring theorem, with a graph-uniform
maximum-degree cutoff. -/
theorem theorem_1_8 : Theorem18.{u} := by
  let scale : Nat := 32768*500
  let J := degreeErrorExponent 8+2
  have depth : 2≤J := Nat.le_add_left _ _
  have errors : degreeErrorExponent 8≤8*J := by dsimp only [J]; omega
  refine theorem_1_8_from_quiet_pair_bound scale J le_rfl depth errors ?_
  intro n D G partition regular initial live geo root x c d distinct
  let e : ℝ := ((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ)/2
  let r := dyadicDegreeRoot D scale
  have rpos : 0<r := dyadicDegreeRoot_pos D scale
  have dpos : 0<D := by have h := initial.degree; omega
  have d0 : (0:ℝ)<D := Nat.cast_pos.mpr dpos
  have rr : (40000:ℝ)≤r := by exact_mod_cast root
  have small : e≤(D:ℝ)/4 := by
    have h := geo.cutError
    push_cast at h
    have eq : (2*((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ))/(D:ℝ)=2*(e/(D:ℝ)) := by unfold e; ring
    rw [eq] at h
    have inv := rootRate_coefficient rpos (by linarith only [rr] : (4:ℝ)≤r) (by decide : 0<600)
    have unit : rootRate r 0=1 := by simp [rootRate]
    have limit : e/(D:ℝ)≤1/4 := by linarith only [h,inv,unit]
    exact ((div_le_iff₀ d0).mp limit).trans_eq (by ring)
  have balance : CutBalance initial.coloring initial.bits e :=
    cutBalance_of_section5CutGood initial.coloring initial.bits partition.cutTag regular initial.cut
  have cov := colorQuiet_pair_covariance_bound initial.coloring initial.bits live (virtualProposalClock_positive D)
    regular balance dpos small x distinct
  exact cov.trans (div_le_div_of_nonneg_right (by norm_num) d0.le)

/-- The two main results use one positive absolute threshold, with the
small-codegree parameter stated as a real constant. -/
theorem theorem_1_8_and_1_9 :
    ∃ D₀ : Nat, 0<D₀ ∧
      (∀ {V : Type u} (G : Graph V), D₀≤G.maxDegree → TotalColorable G (G.maxDegree+3)) ∧
      (∃ μ : ℝ, 0<μ ∧ ∀ {V : Type u} (G : Graph V), D₀≤G.maxDegree →
        (G.maxCodegree:ℝ)≤μ*(G.maxDegree:ℝ) → TotalColorable G (G.maxDegree+2)) := by
  obtain ⟨a,a0,first⟩ := theorem_1_8.{u}
  obtain ⟨μ,b,μ0,_,second⟩ := theorem_1_9.{u}
  refine ⟨max a b,a0.trans_le (le_max_left _ _),?_,⟨(μ:ℝ),by exact_mod_cast μ0,?_⟩⟩
  · intro V G degree
    exact first G ((le_max_left _ _).trans degree)
  · intro V G degree codegree
    classical
    exact second G ((le_max_right _ _).trans degree) (by exact_mod_cast codegree)

end
end WeakTotalColoring
