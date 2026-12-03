import WeakTotalColoringMathlib.Theorem18StartupLoadMeans
import WeakTotalColoringMathlib.SparseNeutralEmptyHead
import WeakTotalColoringMathlib.SparseStartupRowCaps

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets VirtualColoring ColorCut FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n D scale J M P : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale 400) {regular : G.Regular D}
variable {timePositive : 0 < M} {ε : Rat} {light : Nat}
variable (setup : BalancedPartitionCut partition regular timePositive ε light)
variable (live : ∀ x, 0 < (crossingHeads G setup.bits x).length) (priorityPositive : 0 < P)

set_option hygiene false in
local notation "old" => setup.coloring
set_option hygiene false in
local notation "bits" => setup.bits
set_option hygiene false in
local notation "R" => denseSparseRestrictions partition old J
set_option hygiene false in
local notation "missing" => (old).missingColor regular
set_option hygiene false in
local notation "rawLaw" => proposalLaw bits live timePositive
set_option hygiene false in
local notation "law" => (independentTrials (prefixStartupTrials partition old regular J bits live timePositive
  priorityPositive (prefixExtraTrials D scale))).toReal
set_option hygiene false in
local notation "τ" => prefixNeutralTarget D scale
set_option hygiene false in
local notation "F" => prefixFailureLimit
set_option hygiene false in
local notation "targetQuiet" => prefixAuxiliaryOccupancy (D := D) G
set_option hygiene false in
local notation "r" => dyadicDegreeRoot D scale

/-- The only remaining correlation using two tested colors. -/
def PrefixNeutralQuietLower : Prop :=
  ∀ x ∈ partition.sparse, (R).heavyBlocks x = ∅ → ∀ c y, (old).HeadCell x c y →
    (τ : ℝ)*targetQuiet x-prefixJointError D scale/2 ≤
      (law).mass (fun ω => neutralUsed old R missing bits x ω ∧ colorQuiet old bits x c ω)

private theorem small_rate {root k : Nat} (large : 10000 ≤ root) (k0 : 0 < k) :
    rootRate root k ≤ 1/10000 := by
  have r0 : 0 < root := by omega
  have one := rootRate_antitone r0 (show 1 ≤ k by omega)
  have denom : (10000 : ℝ) ≤ root := by exact_mod_cast large
  refine one.trans ?_
  unfold rootRate
  rw [pow_one]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) denom

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
/-- Actual failure and empty-head correlations, projected from the proposal
law to the full startup experiment, supply three of the four bounds. The
neutral and quiet correlation is passed in at its calibrated scale. -/
theorem prefix_load_joint_bounds (geometry : PrefixStartupGeometry partition old J)
    (largeScale : 6560 ≤ scale) (largeRoot : 10000 ≤ r) (timeLarge : D ≤ M)
    (quietApprox : ∀ x ∈ partition.sparse, ∀ c,
      |(rawLaw).mass (neighborColorQuiet old bits x c)-targetQuiet x| ≤ rootRate r 550)
    (calibrates : ∀ x ∈ (R).sparse, (R).heavyBlocks x = ∅ →
      τ ≤ beforeThinningMass old R missing bits live timePositive priorityPositive x)
    (neutralQuiet : PrefixNeutralQuietLower (J := J) partition setup live priorityPositive) :
    PrefixLoadJointBounds partition old regular J bits live timePositive priorityPositive := by
  let K := prefixMissingCap D
  let E := (cutError D : ℝ)+(K : ℝ)/2
  let ρ : ℝ := 4/(D : ℝ)
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have s0 : 0 < scale := by omega
  have D0 : 0 < D := by have := setup.degree; omega
  have d0 : (0 : ℝ)<D := Nat.cast_pos.mpr D0
  have lower := (dyadicDegreeRoot_power_bounds D0 s0).1
  have rD : r ≤ D := ((pow_one _).symm.trans_le
    (Nat.pow_le_pow_right r0 (show 1 ≤ scale by omega))).trans lower
  have Dlarge : 10000 ≤ D := largeRoot.trans rD
  have dLarge : (10000 : ℝ) ≤ D := Nat.cast_le.mpr Dlarge
  have largeD : 8 ≤ D := (by decide : 8 ≤ 10000).trans Dlarge
  have largeM : 4 ≤ M := (by omega : 4 ≤ D).trans timeLarge
  have rLarge : (10000 : ℝ) ≤ r := Nat.cast_le.mpr largeRoot
  have rate600 := small_rate (k := 600) largeRoot (by decide)
  have invD : 1/(D : ℝ) ≤ rootRate r 600 := inverse_degree_le_rootRate r0 lower (by omega)
  have invM : 1/(M : ℝ) ≤ rootRate r 600 := (div_le_div_of_nonneg_left zero_le_one d0
    (Nat.cast_le.mpr timeLarge)).trans invD
  have cut0 : 0 ≤ (cutError D : ℝ) := by unfold cutError; positivity
  have E0 : 0 ≤ E := add_nonneg cut0 (by positivity)
  have cutNormalized := geometry.cutError
  push_cast at cutNormalized
  change (2*(cutError D : ℝ)+(K : ℝ))/(D : ℝ) ≤ rootRate r 600 at cutNormalized
  have Ediv : E/(D : ℝ) ≤ rootRate r 600 := by
    dsimp only [E]
    simp only [add_div,mul_div_assoc] at cutNormalized
    rw [add_div,show (K : ℝ)/2/(D : ℝ)=((K : ℝ)/(D : ℝ))/2 by ring]
    have h : 0 ≤ (cutError D : ℝ)/(D : ℝ) := div_nonneg cut0 d0.le
    have k0 : 0 ≤ (K : ℝ)/(D : ℝ) := div_nonneg (Nat.cast_nonneg _) d0.le
    linarith only [cutNormalized,h,k0]
  have Esmall : E ≤ (D : ℝ)/4 := by
    have comp := Ediv.trans (rate600.trans (by norm_num : (1/10000 : ℝ) ≤ 1/4))
    have h := (div_le_iff₀ d0).mp comp
    linarith only [h]
  have balance : CutBalance old bits E :=
    cutBalance_of_section5CutGood old bits partition.cutTag regular setup.cut
  have marginal (w : Fin n) : 1/((crossingHeads G bits w).length : ℝ) ≤ ρ :=
    (reciprocal_palette_bounds d0 Esmall (balance.crossing w)).2.1
  have ρ0 : 0 ≤ ρ := div_nonneg (by norm_num) d0.le
  have ρsmall : 2*ρ ≤ 1/2 := by
    have h : 8/(D : ℝ) ≤ 1/2 := (div_le_iff₀ d0).mpr (by linarith only [dLarge])
    rw [show 2*ρ = 8/(D : ℝ) by dsimp only [ρ]; ring]
    exact h
  have degrees : ∀ x, G.degree x ≤ D := fun x => (regular x).le
  have τ0 : 0 ≤ τ := by unfold prefixNeutralTarget; positivity
  have τ1 : (τ : ℝ) ≤ 1 := by
    have identity : (τ : ℝ) = rootRate r 60 := by unfold prefixNeutralTarget rootRate; push_cast; rfl
    rw [identity]
    exact (small_rate largeRoot (by decide : 0 < 60)).trans (by norm_num)
  have F0 : 0 ≤ F := (by norm_num : (0:ℝ) ≤ 1/2).trans prefixFailureLimit_half_le
  have rateLo := rootRate_antitone r0 (by decide : 550 ≤ 599)
  have ηFit : 3*rootRate r 550 ≤ prefixJointError D scale/2 := by
    have h := rootRate_coefficient r0 (show (6 : ℝ) ≤ r by linarith only [rLarge])
      (by decide : 540 < 550)
    unfold prefixJointError
    linarith only [h]
  have absorb (C : ℝ) (h : C ≤ 10000) : C*rootRate r 600 ≤ rootRate r 599 :=
    rootRate_coefficient r0 (h.trans rLarge) (by decide)
  let fail (x : Fin n) (raw : (w : Fin n) → RawDraw G bits M w) := ¬retainedAt old bits raw x
  let empty (y : Fin n) (raw : (w : Fin n) → RawDraw G bits M w) := ¬headUsed old bits raw y
  have compl (event : ((w : Fin n) → RawDraw G bits M w) → Prop) :
      (rawLaw).mass (fun raw => ¬ event raw) = 1-(rawLaw).mass event := by
    rw [proposalLaw_mass_eq_toReal,proposalLaw_mass_eq_toReal]
    exact real_mass_compl _ _
  have failureRate (x : Fin n) : |(rawLaw).mass (fail x)-F| ≤ rootRate r 599 := by
    have h := retainedAt_marginal_error old bits live timePositive regular balance largeD largeM E0 Esmall x
    dsimp only [fail]
    rw [compl,prefixFailureLimit,show 1-(rawLaw).mass (retainedAt old bits · x)-(1-retentionLimit) =
      -((rawLaw).mass (retainedAt old bits · x)-retentionLimit) by ring,abs_neg]
    refine h.trans (le_trans ?_ (absorb 96 (by norm_num)))
    rw [mul_div_assoc,show 66/(D : ℝ)=66*(1/(D : ℝ)) by ring,show 10/(M : ℝ)=10*(1/(M : ℝ)) by ring]
    linarith only [mul_le_mul_of_nonneg_left Ediv (by norm_num : (0:ℝ) ≤ 20),
      mul_le_mul_of_nonneg_left invD (by norm_num : (0:ℝ) ≤ 66),
      mul_le_mul_of_nonneg_left invM (by norm_num : (0:ℝ) ≤ 10)]
  have emptyRate (y : Fin n) : |(rawLaw).mass (empty y)-F| ≤ rootRate r 599 := by
    have h := headUsed_marginal_error old bits live timePositive regular balance largeD largeM E0 Esmall y
    dsimp only [empty]
    rw [compl,prefixFailureLimit,show 1-(rawLaw).mass (headUsed old bits · y)-(1-retentionLimit) =
      -((rawLaw).mass (headUsed old bits · y)-retentionLimit) by ring,abs_neg]
    refine h.trans (le_trans ?_ (absorb 389 (by norm_num)))
    rw [mul_div_assoc,show 264/(D : ℝ)=264*(1/(D : ℝ)) by ring,show 40/(M : ℝ)=40*(1/(M : ℝ)) by ring]
    linarith only [mul_le_mul_of_nonneg_left Ediv (by norm_num : (0:ℝ) ≤ 85),
      mul_le_mul_of_nonneg_left invD (by norm_num : (0:ℝ) ≤ 264),
      mul_le_mul_of_nonneg_left invM (by norm_num : (0:ℝ) ≤ 40)]
  have failureQuietError : quietCouplingError D ρ+ρ ≤ rootRate r 599 := by
    have eq : quietCouplingError D ρ+ρ = 1172/(D : ℝ) := by
      dsimp only [ρ,quietCouplingError]
      field_simp [d0.ne']
      <;> ring
    rw [eq,show 1172/(D : ℝ) = 1172*(1/(D : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left invD (by norm_num)).trans (absorb 1172 (by norm_num))
  have neutralEmptyError : 2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ ≤ rootRate r 599 := by
    have eq : 2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ = 5800/(D : ℝ) := by
      dsimp only [ρ,quietCouplingError,failureQuietCouplingError]
      field_simp [d0.ne']
      <;> ring
    rw [eq,show 5800/(D : ℝ) = 5800*(1/(D : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left invD (by norm_num)).trans (absorb 5800 (by norm_num))
  have rawProjection (event : ((w : Fin n) → RawDraw G bits M w) → Prop) :
      (law).mass (fun ω => event (rawOf bits ω)) = (rawLaw).mass event :=
    startupTrials_mass_raw_event_eq_proposalLaw old R missing bits live timePositive priorityPositive
      (prefixExtraTrials D scale) τ τ0 event
  intro x sparse c y cell
  have originalSparse : x ∈ (R).sparse := sparse
  have failures := (abs_le.mp (failureRate x)).2
  have qNear := (abs_le.mp (quietApprox x sparse c)).2
  have q0 := ((rawLaw).mass_interval (neighborColorQuiet old bits x c)).1
  have q1 := ((rawLaw).mass_interval (neighborColorQuiet old bits x c)).2
  have upperProduct :
      (rawLaw).mass (fail x)*(rawLaw).mass (neighborColorQuiet old bits x c) ≤
        F*targetQuiet x+rootRate r 599+rootRate r 550 := by
    have a := mul_le_mul_of_nonneg_right (show (rawLaw).mass (fail x) ≤ F+rootRate r 599 by
      linarith only [failures]) q0
    have b := mul_le_mul_of_nonneg_left (show (rawLaw).mass (neighborColorQuiet old bits x c) ≤
      targetQuiet x+rootRate r 550 by linarith only [qNear]) F0
    have c := mul_le_mul_of_nonneg_left q1 (rootRate_nonneg r 599)
    have d := mul_le_mul_of_nonneg_right prefixFailureLimit_le_one (rootRate_nonneg r 550)
    linarith only [a,b,c,d]
  refine ⟨?_,?_,?_⟩
  · change (law).mass (fun ω => ¬retainedAt old bits (rawOf bits ω) x ∧
      neighborColorQuiet old bits x c (rawOf bits ω)) ≤ _
    have project := rawProjection (fun raw => fail x raw ∧ neighborColorQuiet old bits x c raw)
    change (law).mass (fun ω => ¬retainedAt old bits (rawOf bits ω) x ∧
      neighborColorQuiet old bits x c (rawOf bits ω)) = _ at project
    rw [project]
    have h := colorQuiet_failure_joint_error old bits live timePositive degrees ρ0 ρsmall marginal x x c
    unfold jointError at h
    have event : (fun raw => neighborColorQuiet old bits x c raw ∧ ¬retainedAt old bits raw x) =
        (fun raw => fail x raw ∧ neighborColorQuiet old bits x c raw) := by
      funext raw
      exact propext and_comm
    rw [event,mul_comm] at h
    have add := (abs_le.mp (h.trans failureQuietError)).2
    linarith only [add,upperProduct,rateLo,ηFit]
  · change (law).mass (fun ω => ¬retainedAt old bits (rawOf bits ω) x ∧ ¬headUsed old bits (rawOf bits ω) y) ≤ _
    have project := rawProjection (fun raw => fail x raw ∧ empty y raw)
    change (law).mass (fun ω => ¬retainedAt old bits (rawOf bits ω) x ∧ ¬headUsed old bits (rawOf bits ω) y) =
      _ at project
    rw [project]
    have h := failure_empty_joint_limit_error old bits live timePositive regular balance largeD largeM E0 Esmall x y
    have arithmetic : 105*E/(D : ℝ)+974/(D : ℝ)+50/(M : ℝ) ≤ rootRate r 599 := by
      refine le_trans ?_ (absorb 1129 (by norm_num))
      rw [mul_div_assoc,show 974/(D : ℝ)=974*(1/(D : ℝ)) by ring,show 50/(M : ℝ)=50*(1/(M : ℝ)) by ring]
      linarith only [mul_le_mul_of_nonneg_left Ediv (by norm_num : (0:ℝ) ≤ 105),
        mul_le_mul_of_nonneg_left invD (by norm_num : (0:ℝ) ≤ 974),
        mul_le_mul_of_nonneg_left invM (by norm_num : (0:ℝ) ≤ 50)]
    have add := (abs_le.mp (h.trans arithmetic)).2
    have F_eq : failureLimit = F := rfl
    rw [F_eq] at add
    linarith only [add,rateLo,ηFit,rootRate_nonneg r 550]
  · intro nonheavy
    refine ⟨neutralQuiet x sparse nonheavy c y cell,?_⟩
    have h := assignedNeutral_emptyHead_joint_error old R missing bits live timePositive priorityPositive
      (prefixExtraTrials D scale) τ τ0 originalSparse nonheavy y (calibrates x originalSparse nonheavy)
      degrees ρ0 ρsmall marginal
    have add := (abs_le.mp (h.trans neutralEmptyError)).1
    have b := mul_le_mul_of_nonneg_left (show F-(rawLaw).mass (empty y) ≤ rootRate r 599 by
      linarith only [(abs_le.mp (emptyRate y)).1]) (Rat.cast_nonneg.mpr τ0)
    have c := mul_le_mul_of_nonneg_right τ1 (rootRate_nonneg r 599)
    change (τ : ℝ)*F-prefixJointError D scale/2 ≤
      (law).mass (fun ω => assignedNeutral old R missing bits x ω=true ∧ empty y (rawOf bits ω))
    change -rootRate r 599 ≤
      (law).mass (fun ω => assignedNeutral old R missing bits x ω=true ∧ empty y (rawOf bits ω))
        -(τ : ℝ)*(rawLaw).mass (empty y) at add
    linarith only [add,b,c,rateLo,ηFit,rootRate_nonneg r 550]

end
end WeakTotalColoring
