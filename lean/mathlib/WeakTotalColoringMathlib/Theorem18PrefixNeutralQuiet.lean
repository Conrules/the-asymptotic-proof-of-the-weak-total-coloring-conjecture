import WeakTotalColoringMathlib.Theorem18StartupJointBounds
import WeakTotalColoringMathlib.SparseNeutralQuietColor

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets VirtualColoring ColorCut FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n D scale J M P : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale 400) {regular : G.Regular D}
variable {timePositive : 0<M} {ε : Rat} {light : Nat}
variable (setup : BalancedPartitionCut partition regular timePositive ε light)
variable (live : ∀ x, 0<(crossingHeads G setup.bits x).length) (priority : 0<P)

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1000000 in
theorem prefix_neutral_quiet_lower (geo : PrefixStartupGeometry partition setup.coloring J)
    (scaleLarge : 6560≤scale) (rootLarge : 40000≤dyadicDegreeRoot D scale)
    (quietApprox : ∀ x ∈ partition.sparse, ∀ c,
      |(proposalLaw setup.bits live timePositive).mass (neighborColorQuiet setup.coloring setup.bits x c)-
        prefixAuxiliaryOccupancy (D := D) G x|≤rootRate (dyadicDegreeRoot D scale) 550)
    (calibrates : ∀ x ∈ (denseSparseRestrictions partition setup.coloring J).sparse,
      (denseSparseRestrictions partition setup.coloring J).heavyBlocks x=∅ →
      prefixNeutralTarget D scale≤beforeThinningMass setup.coloring (denseSparseRestrictions partition setup.coloring J)
        (setup.coloring.missingColor regular) setup.bits live timePositive priority x)
    (quietPair : ∀ x (c d : Fin (D+1)), c≠d →
      jointError setup.bits live timePositive (neighborColorQuiet setup.coloring setup.bits x c)
        (neighborColorQuiet setup.coloring setup.bits x d)≤30000/(D:ℝ)) :
    PrefixNeutralQuietLower (J := J) partition setup live priority := by
  let r := dyadicDegreeRoot D scale
  let old := setup.coloring
  let bits := setup.bits
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let τ := prefixNeutralTarget D scale
  let η := prefixJointError D scale
  let e : ℝ := ((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ)/2
  let law := proposalLaw bits live timePositive
  let actual := (independentTrials (prefixStartupTrials partition old regular J bits live timePositive priority
    (prefixExtraTrials D scale))).toReal
  have D0 : 0<D := by have := setup.degree; omega
  have d0 : (0:ℝ)<D := Nat.cast_pos.mpr D0
  have r0 : 0<r := dyadicDegreeRoot_pos _ _
  have rr : (40000:ℝ)≤r := by exact_mod_cast rootLarge
  have degree := (dyadicDegreeRoot_power_bounds D0 (by omega : 0<scale)).1
  change r^scale≤D at degree
  have rD : r≤D := (show r≤r^scale by simpa only [pow_one] using Nat.pow_le_pow_right r0 (by omega : 1≤scale)).trans degree
  have enoughD : 16≤D := (show 16≤40000 by decide).trans (rootLarge.trans rD)
  have Edivide : e/(D:ℝ)≤rootRate r 600 := by
    have h := geo.cutError
    push_cast at h
    have eq : (2*((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ))/(D:ℝ)=2*(e/(D:ℝ)) := by unfold e; ring
    rw [eq] at h
    have h0 : 0≤e/(D:ℝ) := by unfold e cutError; positivity
    linarith only [h,h0]
  have eSmall : e≤(D:ℝ)/4 := by
    have rSmall := rootRate_coefficient r0 (by linarith only [rr] : (4:ℝ)≤r) (by decide : 0<600)
    have rootZero : rootRate r 0=1 := by simp [rootRate]
    have ee : e/(D:ℝ)≤1/4 := by linarith only [Edivide,rSmall,rootZero]
    exact ((div_le_iff₀ d0).mp ee).trans_eq (by ring)
  have balance : CutBalance old bits e := cutBalance_of_section5CutGood old bits partition.cutTag regular setup.cut
  have τ0 : 0≤τ := by unfold τ prefixNeutralTarget; positivity
  have τ1 : (τ:ℝ)≤1 := by
    have q : (τ:ℝ)=rootRate r 60 := by unfold τ prefixNeutralTarget rootRate; push_cast; rfl
    rw [q]
    simpa [rootRate] using rootRate_antitone r0 (show 0≤60 by decide)
  have small : (30000:ℝ)/(D:ℝ)+3516/(D:ℝ)≤rootRate r 550 := by
    have inv := inverse_degree_le_rootRate r0 degree (show 551≤scale by omega)
    have m := mul_le_mul_of_nonneg_left inv (show 0≤(33516:ℝ) by norm_num)
    have p := rootRate_coefficient r0 (by linarith only [rr] : (33516:ℝ)≤r) (by decide : 550<551)
    calc
      _ = (33516:ℝ)*(1/(D:ℝ)) := by ring
      _ ≤ _ := m.trans p
  have small2 : 2*rootRate r 550≤η/2 := by
    change 2*rootRate r 550≤rootRate r 540/2
    linarith only [rootRate_coefficient r0 (by linarith only [rr] : (4:ℝ)≤r) (by decide : 540<550)]
  intro x sparse nonheavy c y cell
  have distinct : missing x≠c := by
    intro same
    obtain ⟨edge,label⟩ := cell
    exact (old.missingColor_isMissing regular x y edge) (label.trans same.symm)
  have correlation := assignedNeutral_colorQuiet_joint_error old R missing bits live timePositive priority
    (prefixExtraTrials D scale) τ τ0 sparse nonheavy c (calibrates x sparse nonheavy) regular balance enoughD eSmall
    (quietPair x (missing x) c distinct)
  let Qc := law.mass (neighborColorQuiet old bits x c)
  let p := prefixAuxiliaryOccupancy (D := D) G x
  let mass := actual.mass (fun ω => neutralUsed old R missing bits x ω ∧ colorQuiet old bits x c ω)
  change (τ:ℝ)*p-η/2≤mass
  change |mass-(τ:ℝ)*Qc|≤_ at correlation
  have absP := quietApprox x sparse c
  change |Qc-p|≤rootRate r 550 at absP
  have normP := mul_le_mul_of_nonneg_left (abs_le.mp absP).1 (show (0:ℝ)≤τ by exact_mod_cast τ0)
  have smallT := mul_le_mul_of_nonneg_right τ1 (rootRate_nonneg r 550)
  have definitely := (abs_le.mp (correlation.trans small)).1
  linarith only [normP,smallT,definitely,small2]

end
end WeakTotalColoring
