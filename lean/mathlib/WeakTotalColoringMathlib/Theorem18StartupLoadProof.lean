import WeakTotalColoringMathlib.Theorem18StartupMargins
import WeakTotalColoringMathlib.SparseLoadStartupTests
import WeakTotalColoringMathlib.StartupTrialMarginals
import WeakTotalColoringMathlib.SparseStartupRowCaps

namespace WeakTotalColoring

open DenseAssignments SparseStartup ColorCut GraphFinsets VirtualColoring FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n D scale M P : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1)))
variable (regular : G.Regular D) (J : Nat) (bits : Fin n → Bool)
variable (live : ∀ x, 0<(crossingHeads G bits x).length) (mPos : 0<M) (pPos : 0<P)

def PrefixLoadChargeMeans : Prop :=
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let Q := (independentTrials (prefixStartupTrials partition old regular J bits live mPos pPos
    (prefixExtraTrials D scale))).toReal
  let F := prefixFailureLimit
  let p (x : Fin n) := prefixAuxiliaryOccupancy (D := D) G x
  let τ : ℝ := prefixNeutralTarget D scale
  let e := prefixDropBudget D scale
  let η := prefixJointError D scale
  let q : ℝ := prefixExtraRate D scale
  ∀ x ∈ partition.sparse, ∀ c y, old.HeadCell x c y →
    if R.heavyBlocks x=∅ then
      Q.expectation (fun a => (sparseHeadCharge old R missing bits a x c:ℝ))≤p x*(F-τ)+η ∧
      Q.expectation (fun a => (colorCharge old R missing bits a x c y:ℝ))≤F*(F-τ)+η
    else
      Q.expectation (fun a => (sparseHeadCharge old R missing bits a x c:ℝ))≤F*p x+e+η ∧
      Q.expectation (fun a => (colorCharge old R missing bits a x c y:ℝ))≤F^2+e+q+η

set_option maxRecDepth 1700 in
set_option maxHeartbeats 900000 in
theorem prefix_load_charge_ratios (geo : PrefixStartupGeometry partition old J)
    (margins : PrefixStartupMargins partition old J) (Dpos : 0<D)
    (means : PrefixLoadChargeMeans partition old regular J bits live mPos pPos) :
    let R := denseSparseRestrictions partition old J
    let missing := old.missingColor regular
    let Q := (independentTrials (prefixStartupTrials partition old regular J bits live mPos pPos
      (prefixExtraTrials D scale))).toReal
    let quota := prefixStartupQuota partition old J
    ∀ x ∈ partition.sparse, ∀ c y, old.HeadCell x c y →
      Q.expectation (fun a => (sparseHeadCharge old R missing bits a x c:ℝ))/(2*(quota x:ℝ)/(D:ℝ))≤
        1-prefixLoadDeficit D scale ∧
      Q.expectation (fun a => (colorCharge old R missing bits a x c y:ℝ))/(2*(quota x:ℝ)/(D:ℝ))≤
        1-prefixLoadDeficit D scale := by
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let Q := (independentTrials (prefixStartupTrials partition old regular J bits live mPos pPos
    (prefixExtraTrials D scale))).toReal
  let quota := prefixStartupQuota partition old J
  change ∀ x ∈ partition.sparse, ∀ c y, old.HeadCell x c y → _
  intro x sparse c y cell
  let F := prefixFailureLimit
  let p := prefixAuxiliaryOccupancy (D := D) G x
  let τ : ℝ := prefixNeutralTarget D scale
  let e := prefixDropBudget D scale
  let η := prefixJointError D scale
  let q : ℝ := prefixExtraRate D scale
  let ℓ := (prefixNarrowMargin partition x:ℝ)/(D:ℝ)
  let length := 2*(quota x:ℝ)/(D:ℝ)
  let s := Q.expectation (fun a => (sparseHeadCharge old R missing bits a x c:ℝ))
  let t := Q.expectation (fun a => (colorCharge old R missing bits a x c y:ℝ))
  change s/length≤_ ∧ t/length≤_
  have D0 : (0:ℝ)<D := Nat.cast_pos.mpr Dpos
  have qposNat : 0<quota x := by
    have h := margins.quotaLower x sparse
    change D≤10*quota x at h
    omega
  have lengthPos : 0<length := div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr qposNat)) D0
  have lengthCap : length≤2 := margins.quotaUpper x sparse
  have h := means x sparse c y cell
  have occ := geo.occupancy x sparse
  have pLo : F≤p := (le_add_of_nonneg_right
    (mul_nonneg (rootRate_nonneg _ _) (add_nonneg (rootRate_nonneg _ _) (geo.exterior x).1))).trans occ
  have τ0 : 0≤τ := by unfold τ prefixNeutralTarget; push_cast; positivity
  by_cases nonheavy : R.heavyBlocks x=∅
  · rw [if_pos nonheavy] at h
    have sized : F*(p-τ)-(2*ℓ+prefixRowError D scale+2/(D:ℝ))≤length := by
      have s := nonheavyQuota_normalized_lb F p τ ℓ (prefixRowError D scale) Dpos
      have eq : quota x=nonheavyQuota F p τ ℓ (prefixRowError D scale) D := if_pos nonheavy
      unfold length
      rw [eq]
      linarith only [s]
    have fits := margins.lossBudget x sparse
    have r := nonheavy_load_ratios τ0 margins.targetLeFailure pLo lengthPos lengthCap sized h.1 h.2 fits fits
    have δ := margins.gapOrdinary x sparse
    exact ⟨r.1.trans (sub_le_sub_left δ _),r.2.trans (sub_le_sub_left δ _)⟩
  · rw [if_neg nonheavy] at h
    have sized : F*p+F*τ+2*e≤length := by
      have eq : quota x=heavyQuota F p τ e D := if_neg nonheavy
      unfold length
      rw [eq]
      exact heavyQuota_normalized_lb F p τ e Dpos
    have F0 : 0≤F := (by norm_num : (0:ℝ)≤1/2).trans prefixFailureLimit_half_le
    have r := heavy_load_ratios F0 τ0 pLo (rootRate_nonneg (dyadicDegreeRoot D scale) 330)
      lengthPos lengthCap sized h.1 h.2 margins.headBudget (margins.colorBudget x sparse nonheavy)
    exact ⟨r.1.trans (sub_le_sub_left margins.gapHeavyHead _),r.2.trans (sub_le_sub_left (margins.gapHeavyColor x sparse) _)⟩

set_option maxRecDepth 1700 in
set_option maxHeartbeats 1100000 in
/-- At a common large degree, both load tests in the canonical startup
experiment meet the local-lemma budget once the pointwise means are supplied. -/
theorem eventually_prefix_load_tests (scale : Nat) (sLarge : 6560≤scale) :
    ∃ D₀ : Nat, 0<D₀ ∧ ∀ {n D M P : Nat} {G : Graph (Fin n)}, D₀≤D →
      ∀ (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1)))
        (regular : G.Regular D) (J : Nat) (bits : Fin n → Bool)
        (live : ∀ x, 0<(crossingHeads G bits x).length) (mPos : 0<M) (pPos : 0<P),
      PrefixStartupGeometry partition old J → PrefixStartupMargins partition old J →
      Section5CutGood old regular partition.cutTag (prefixMissingCap D) (cutError D) bits →
      (∀ x c, ((neighbors G x).filter (fun z => old.missingColor regular z=c)).card≤prefixMissingCap D) →
      PrefixLoadChargeMeans partition old regular J bits live mPos pPos →
      ∀ y (k : Option (Fin (D+1))),
        (independentTrials (prefixStartupTrials partition old regular J bits live mPos pPos (prefixExtraTrials D scale))).mass
          (prefixStartupInitialBad partition old regular J bits (prefixStartupQuota partition old J) 500 (y,some k))≤
            prefixStartupFailure D := by
  obtain ⟨cut,dCut,tail⟩ := eventually_loadStatistic_abs_tail.{0} scale (by omega)
  refine ⟨max cut (2^40),dCut.trans_le (le_max_left _ _),?_⟩
  intro n D M P G big partition old regular J bits live mPos pPos geo margins sectionCut cap means y kind
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let trials := prefixStartupTrials partition old regular J bits live mPos pPos (prefixExtraTrials D scale)
  let Q := independentTrials trials
  let quota := prefixStartupQuota partition old J
  let δ := prefixLoadDeficit D scale
  let z : ℝ := (dyadicDegreeRoot D scale:ℝ)^(scale-550)
  have dBig : 2^40≤D := (le_max_right _ _).trans big
  have d0 : 0<D := dCut.trans_le ((le_max_left _ _).trans big)
  have dPos : (0:ℝ)<D := Nat.cast_pos.mpr d0
  have dOne : (1:ℝ)≤D := by exact_mod_cast Nat.succ_le_of_lt d0
  have cross (x : Fin n) : D≤4*(crossingHeads G bits x).length := by
    have low := (sparse_raw_cut_bounds partition old regular bits sectionCut (cutError_le_degree_over_thousand dBig)).1 x
    have real : (D:ℚ)≤4*(crossingHeads G bits x).length := by linarith only [low,Nat.cast_nonneg (α := ℚ) D]
    exact_mod_cast real
  have palette (i : Fin n) : 1/((crossingHeads G bits i).length:ℝ)≤((4/(D:Rat):Rat):ℝ) := by
    have eq : ((4/(D:Rat):Rat):ℝ)=4/(D:ℝ) := by push_cast; rfl
    rw [eq]
    exact startupTrial_inverse_palette_bound bits d0 cross i
  obtain ⟨hd,cl⟩ := startupTrials_exposure_marginals old R missing bits live mPos pPos (prefixExtraTrials D scale)
    (prefixNeutralTarget D scale) (by unfold prefixNeutralTarget; positivity) palette
  have fullTail (k : LoadStatistic n D) :=
    tail ((le_max_left _ _).trans big) old R missing bits trials k quota regular geo.sourceDegree geo.addedDegree
      margins.quotaLower cap hd cl
  have ratios := prefix_load_charge_ratios partition old regular J bits live mPos pPos geo margins d0 means
  have cardRoom : 2*((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ)≤(D:ℝ)*δ/4 := by
    have hh := margins.cutRoom
    have scaleD := mul_le_mul_of_nonneg_right hh dPos.le
    have eq : ((((2*(cutError D:Rat)+prefixMissingCap D:Rat):ℝ)/(D:ℝ))*(D:ℝ)) =
        (2*((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ)) := by rw [div_mul_cancel₀ _ dPos.ne']; push_cast; rfl
    rw [mul_assoc,eq] at scaleD
    linarith only [scaleD]
  have powerBound : 1/(D:ℝ)^50≤(prefixStartupFailure D:ℝ) := by
    unfold prefixStartupFailure
    push_cast
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ dOne (by decide))
  apply (Rat.cast_le (K := ℝ)).mp
  refine le_trans ?_ powerBound
  cases kind with
  | none =>
    have count := prefix_headSites_cut_bound partition old J bits regular sectionCut y
    have countR : ((headSites old R bits y).card:ℝ)≤(D:ℝ)/2+((cutError D:Rat):ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr count
      push_cast at h
      exact h
    have card : 2*((headSites old R bits y).card:ℝ)≤(D:ℝ)*(1+δ/4) :=
      by nlinarith only [countR,cardRoom,Nat.cast_nonneg (α := ℝ) (prefixMissingCap D)]
    have expectation := headLoad_mean_le old R missing bits Q quota y d0 margins.deficitNonneg margins.deficitLeOne
      margins.quotaLower card (fun t ht => by
        obtain ⟨sparse,cell,_⟩ := (Finset.mem_filter.mp ht).2
        exact (ratios t.1 sparse t.2 y cell).1)
    exact initialHeadLoad_mass_of_deviation old R missing bits Q quota (old.missingColor_isMissing regular)
      partition.cutTag (prefixNarrowMargin partition) y margins.slackRoom margins.deviationRoom expectation
      (fullTail (.head y))
  | some c =>
    have count := prefix_colorSites_cut_bound partition old J bits regular sectionCut y c
    have countR : ((colorSites old R bits y c).card:ℝ)≤((D:ℝ)-prefixDenseNeighbors partition y)/2+
        ((cutError D:Rat):ℝ)+(prefixMissingCap D:ℝ)/2+(R.artificialNeighbors (G := G) y).card := by
      have h := (Rat.cast_le (K := ℝ)).mpr count
      push_cast at h
      exact h
    have add := geo.artificialShare y
    unfold prefixExteriorFraction at add
    have eq : (D:ℝ)*((prefixDenseNeighbors partition y:ℝ)/(D:ℝ))=prefixDenseNeighbors partition y := by field_simp
    rw [eq] at add
    have card : 2*((colorSites old R bits y c).card:ℝ)≤(D:ℝ)*(1+δ/4) :=
      by nlinarith only [countR,cardRoom,add]
    have expectation := colorLoad_mean_le old R missing bits Q quota y c d0 margins.deficitNonneg margins.deficitLeOne
      margins.quotaLower card (fun t ht => by
        obtain ⟨sparse,_,cell,_⟩ := (Finset.mem_filter.mp ht).2
        exact (ratios t.1 sparse c t.2 cell).2)
    exact initialColorLoad_mass_of_deviation old R missing bits Q quota (old.missingColor_isMissing regular)
      partition.cutTag (prefixNarrowMargin partition) y c margins.slackRoom margins.deviationRoom expectation
      (fullTail (.color y c))

end
end WeakTotalColoring
