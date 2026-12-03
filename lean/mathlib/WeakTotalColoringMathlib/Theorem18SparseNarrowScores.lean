import WeakTotalColoringMathlib.Theorem18SparsePrefixCompletion

namespace WeakTotalColoring

open NarrowCells OptionTable DenseAssignments
open scoped Classical BigOperators
noncomputable section

theorem prefixNarrowWitness_bound {D C A : Nat} (D0 : 0 < D)
    (size : A ≤ 4*C*D^2) (large : 32*(16*C+1) ≤ D) :
    Layout.scoreWitnessSize (A*(4*D))+1 ≤ 5*(D.log2+1) := by
  let W := 32*(A*(4*D)+1)
  let L := D.log2+1
  have W0 : 0 < W := by dsimp [W]; positivity
  have a : A*(4*D) ≤ 16*C*D^3 := by
    exact (Nat.mul_le_mul_right (4*D) size).trans_eq (by ring)
  have D3 : 1 ≤ D^3 := Nat.one_le_pow _ _ D0
  have witness : W ≤ D^4 := by
    calc
      _ ≤ 32*(16*C*D^3+1) := Nat.mul_le_mul_left 32 (Nat.add_le_add a le_rfl)
      _ ≤ 32*((16*C+1)*D^3) := by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add le_rfl D3
      _ = (32*(16*C+1))*D^3 := by ring
      _ ≤ D*D^3 := Nat.mul_le_mul_right _ large
      _ = _ := by ring
  have upper : D < 2^L := (Nat.log2_lt D0.ne').mp (Nat.lt_succ_self _)
  have seen : W < 2^(4*L) := by
    refine witness.trans_lt ?_
    rw [Nat.mul_comm 4 L, pow_mul]
    exact Nat.pow_lt_pow_left upper (by decide : 4 ≠ 0)
  have logs := (Nat.log2_lt W0.ne').mpr seen
  change W.log2+1+1 ≤ 5*L
  have L1 : 1 ≤ L := by dsimp [L]; omega
  omega

theorem prefixNarrowOptionCap_le {D scale : Nat} (D0 : 0 < D) (s0 : 0 < scale) :
    prefixNarrowOptionCap D scale ≤ 4*denseBoundaryConstant scale*D^2 := by
  let r := dyadicDegreeRoot D scale
  let C := denseBoundaryConstant scale
  have r0 : 0 < r := dyadicDegreeRoot_pos _ _
  have rD : r^scale ≤ D := (dyadicDegreeRoot_power_bounds D0 s0).1
  change 4*C*r^(scale-400)*r^(scale-1) ≤ _
  have left := (Nat.pow_le_pow_right r0 (show scale-400 ≤ scale by omega)).trans rD
  have right := (Nat.pow_le_pow_right r0 (show scale-1 ≤ scale by omega)).trans rD
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ left) right).trans_eq (by ring)

theorem prefixNarrowWitness_le_log {D scale : Nat} (D0 : 0 < D) (s0 : 0 < scale)
    (large : 32*(16*denseBoundaryConstant scale+1) ≤ D) :
    Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D))+1 ≤ 5*(D.log2+1) :=
  prefixNarrowWitness_bound D0 (prefixNarrowOptionCap_le D0 s0) large

set_option maxRecDepth 1200 in
theorem prefixNarrowScore_le_root {D scale boundary cap : Nat} (s : 400 ≤ scale) (D8 : 8 ≤ D)
    (room : 384*denseBoundaryConstant scale ≤ dyadicDegreeRoot D scale)
    (r4 : 4 ≤ dyadicDegreeRoot D scale)
    (boundaryBound : boundary ≤ denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(2*scale-400))
    (capBound : cap ≤ (dyadicDegreeRoot D scale)^(scale-199))
    (witness : Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D))+1 ≤ dyadicDegreeRoot D scale) :
    narrowPrefixScoreBound D scale boundary cap ≤ (finalReplayBudget D scale : ℝ) := by
  let r := (dyadicDegreeRoot D scale : ℝ)
  let c := (denseBoundaryConstant scale : ℝ)
  let d := (D : ℝ)
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < D by omega)
  have rL : 4 ≤ r := by dsimp [r]; exact_mod_cast r4
  have r0 : 0 < r := by linarith only [rL]
  have r1 : 1 ≤ r := by linarith only [rL]
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have NatDen : 0 < D/4 := by omega
  have den : (0 : ℝ) < ((D/4 : Nat) : ℝ) := by exact_mod_cast NatDen
  let ratio := ((2/((D/4 : Nat) : ℚ) : ℚ) : ℝ)
  have ratio0 : 0 ≤ ratio := by
    dsimp [ratio]
    exact_mod_cast div_nonneg (by norm_num : (0 : ℚ) ≤ 2) (Nat.cast_nonneg (α := ℚ) (D/4))
  have ratioLe : ratio ≤ 16/d := by
    dsimp [ratio]
    push_cast
    apply (div_le_div_iff₀ den d0).mpr
    have h : d ≤ 8*((D/4 : Nat) : ℝ) := by dsimp [d]; exact_mod_cast (show D ≤ 8*(D/4) by omega)
    linarith only [h]
  have coreBoundary : (boundary : ℝ) ≤ c*r^(2*scale-400) := by
    dsimp [c,r]
    exact_mod_cast boundaryBound
  have rootDegree : r^scale ≤ d := by
    dsimp [r,d]
    exact_mod_cast (dyadicDegreeRoot_power_bounds (show 0 < D by omega) (show 0 < scale by omega)).1
  have stripped : (boundary : ℝ)/d ≤ c*r^(scale-400) := by
    apply (div_le_iff₀ d0).mpr
    calc
      _ ≤ c*r^(2*scale-400) := coreBoundary
      _ = (c*r^(scale-400))*r^scale := by
        have exponent : (scale-400)+scale = 2*scale-400 := by omega
        rw [← exponent, pow_add r (scale-400) scale, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left rootDegree (mul_nonneg c0 (pow_nonneg r0.le _))
  have first : 8*Real.exp 1*ratio*(boundary : ℝ) ≤ r^(scale-3) := by
    have enough : 384*c ≤ r := by dsimp [c,r]; exact_mod_cast room
    calc
      _ ≤ 8*3*(16/d)*(boundary : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left option_exp_one_le_three (by norm_num)) ratioLe ratio0 (by norm_num))
        (Nat.cast_nonneg _)
      _ = 384*((boundary : ℝ)/d) := by ring
      _ ≤ 384*(c*r^(scale-400)) := mul_le_mul_of_nonneg_left stripped (by norm_num)
      _ = (384*c)*r^(scale-400) := by ring
      _ ≤ r*r^(scale-400) := mul_le_mul_of_nonneg_right enough (pow_nonneg r0.le _)
      _ ≤ _ := by rw [mul_comm r,← pow_succ]; exact pow_le_pow_right₀ r1 (by omega)
  let m := Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D))
  have mLe : (m : ℝ)+1 ≤ r := by dsimp [m,r]; exact_mod_cast witness
  have KLe : (cap : ℝ) ≤ r^(scale-199) := by dsimp [r]; exact_mod_cast capBound
  have m0 : (0 : ℝ) ≤ (m : ℝ)+1 := add_nonneg (Nat.cast_nonneg m) zero_le_one
  have second : 4*((m : ℝ)+1)*(cap : ℝ) ≤ r^(scale-3) := by
    calc
      _ ≤ (r*r)*r^(scale-199) :=
        mul_le_mul (mul_le_mul rL mLe m0 r0.le) KLe (Nat.cast_nonneg _) (mul_nonneg r0.le r0.le)
      _ = r^2*r^(scale-199) := congrArg (fun z : ℝ => z*r^(scale-199)) (pow_two r).symm
      _ = r^(2+(scale-199)) := (pow_add r 2 (scale-199)).symm
      _ ≤ _ := pow_le_pow_right₀ r1 (by omega)
  have accumulated : 8*Real.exp 1*ratio*(boundary : ℝ)+4*((m : ℝ)+1)*(cap : ℝ) ≤ r^(scale-3)+r^(scale-3) :=
    add_le_add first second
  have count : dyadicDegreeRoot D scale^(scale-3)+dyadicDegreeRoot D scale^(scale-3) ≤
      dyadicDegreeRoot D scale^(scale-2) := replayBudget_ge_two_early_scores (by omega) (by omega)
  have realCount : r^(scale-3)+r^(scale-3) ≤ (finalReplayBudget D scale : ℝ) := by
    dsimp [r,finalReplayBudget]
    exact_mod_cast count
  exact accumulated.trans realCount

set_option maxRecDepth 1000 in
theorem eventually_narrow_prefix_score_inputs (scale : Nat) (scaleLarge : 6560 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D : Nat} {G : Graph (Fin n)},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400), NarrowPrefixScoreInputs partition := by
  let C := denseBoundaryConstant scale
  have scale0 : 0 < scale := by omega
  obtain ⟨rCut,rPos,rEnough⟩ := eventually_dyadicDegreeRoot_ge scale (max 4 (384*(C+1))) scale0
  obtain ⟨pCut,_,pEnough⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000016 4 scale0
  let cutoff := max (max rCut pCut) (max 8 (32*(16*C+1)))
  refine ⟨cutoff,rPos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n D G Dlarge partition b
  let r := dyadicDegreeRoot D scale
  have D8 : 8 ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans Dlarge)
  have D0 : 0 < D := by omega
  have rLe : max 4 (384*(C+1)) ≤ r := rEnough D ((le_max_left _ _).trans ((le_max_left _ _).trans Dlarge))
  have r4 : 4 ≤ r := (le_max_left _ _).trans rLe
  have r0 : 0 < r := by omega
  have Croom : 384*C ≤ r := (Nat.mul_le_mul_left _ (Nat.le_succ C)).trans ((le_max_right _ _).trans rLe)
  have Cplus : C+1 ≤ r := (by omega : C+1 ≤ 384*(C+1)).trans ((le_max_right _ _).trans rLe)
  have poly : 12000016*(D.log2+1)^4 ≤ r := pEnough D ((le_max_right _ _).trans ((le_max_left _ _).trans Dlarge))
  have witness : Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D))+1 ≤ r := by
    have h := prefixNarrowWitness_le_log D0 scale0 ((le_max_right _ _).trans ((le_max_right _ _).trans Dlarge))
    have follow : 5*(D.log2+1) ≤ 12000016*(D.log2+1)^4 := by
      have p := Nat.pow_le_pow_right (show 0 < D.log2+1 by omega) (show 1 ≤ 4 by decide)
      simpa only [pow_one] using Nat.mul_le_mul (by decide : (5 : Nat) ≤ 12000016) p
    exact h.trans (follow.trans poly)
  have boundary := partition_exteriorBoundary_scaled partition D0 (by omega) b
  have K : prefixNarrowDegreeCap D scale ≤ r^(scale-199) := by
    change C*r^(scale-400)+r^(scale-200) ≤ _
    calc
      _ ≤ C*r^(scale-200)+r^(scale-200) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right r0 (by omega))) le_rfl
      _ = (C+1)*r^(scale-200) := by ring
      _ ≤ r*r^(scale-200) := Nat.mul_le_mul_right _ Cplus
      _ = _ := by rw [mul_comm r,← pow_succ,show scale-200+1=scale-199 by omega]
  have Kmiss : prefixMissingCap D ≤ r^(scale-199) := by
    apply poly.trans
    simpa only [pow_one] using Nat.pow_le_pow_right r0 (show 1 ≤ scale-199 by omega)
  exact ⟨prefixNarrowScore_le_root (by omega) D8 Croom r4 boundary K witness,
    prefixNarrowScore_le_root (by omega) D8 Croom r4 boundary Kmiss witness⟩

/-- The startup plan itself suffices for the complete sparse prefix once
the common dyadic degree exceeds the fixed cutoffs. -/
theorem eventually_completed_sparse_prefix_of_plan (scale J slackPower : Nat)
    (scaleLarge : 6560 ≤ scale) (slackScale : 32768*slackPower ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D : Nat} {G : Graph (Fin n)},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400)
        (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
        (prepared : NarrowPartition partition old regular) (bits : Fin n → Bool)
        {M P : Nat} (_plan : SparsePrefixStartupPlan partition old regular prepared bits J M P slackPower),
      (∀ x c, ((GraphFinsets.neighbors G x).filter (fun y => old.missingColor regular y = c)).card ≤ prefixMissingCap D) →
      Nonempty (CompletedSparsePrefix partition old regular prepared bits J) := by
  obtain ⟨selection,positive,complete⟩ := eventually_completed_sparse_prefix scale J slackPower scaleLarge slackScale
  obtain ⟨numeric,_,bounds⟩ := eventually_narrow_prefix_score_inputs scale scaleLarge
  refine ⟨max selection numeric,positive.trans_le (le_max_left _ _),?_⟩
  intro n D G enough partition old regular prepared bits M P plan missingBound
  exact complete ((le_max_left _ _).trans enough) partition old regular prepared bits plan missingBound
    (bounds ((le_max_right _ _).trans enough) partition)

end

end WeakTotalColoring
