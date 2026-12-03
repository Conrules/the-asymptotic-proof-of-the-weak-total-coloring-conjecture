import WeakTotalColoringMathlib.FractionalStarOccupancy

namespace WeakTotalColoring.StarSegmentation.StarArcSystem

universe u
variable {V : Type u} {G : Graph V} [Fintype V] {D : Nat}
variable {old : EdgeColoring G (Fin (D+1))} {missing : V → Fin (D+1)}

noncomputable section
open scoped Classical BigOperators

/-- With sufficient total arc weight at every vertex after removing
reserve-colored tails, the short stars satisfy the fractional target
and shared-slot requirements. -/
theorem exists_fractional_star_trials (reserve : Finset (Fin (D+1)))
    (d : StarArcSystem old missing (· ∉ reserve))
    (regular : G.Regular D) (large : 10000 ≤ D)
    (few : (reserve.card : Rat) ≤ (D : Rat)/10000)
    (raw : ∀ x, (1.010392 : Rat)*(D : Rat) ≤ ((d.arcCenters x).card + (d.arcTails x).card : Nat)*(99:Rat)/100) :
    let D0 := Nat.lt_of_lt_of_le (by decide : 0 < 10000) large
    let family := d.fractionalStars reserve regular D0 few
    ∃ trials : StarRoleTrials V,
      (∀ v x, family.positionWeight v x ≤ 2) ∧
      (∀ x b, ((family.targetRow x b).map family.weight).sum = trials.roleRate x b*(D : Rat)) ∧
      (∀ x, ((family.host.incident (family.sharedSlot x)).map family.weight).sum ≤
        (trials.roleProbability x-(8:Rat)/1000)*(D : Rat)) ∧
      ∀ i (j : Fin (family.operations i).size), ¬ ((family.operations i).labelAt j).2 ∈ reserve ↔
        (family.operations i).isTarget j := by
  let D0 : 0 < D := Nat.lt_of_lt_of_le (by decide : 0 < 10000) large
  let family := d.fractionalStars reserve regular D0 few
  let I (x : V) := family.internalLeafWeight x
  have positive : 0 < (D : Rat) := by exact_mod_cast D0
  have range : (10000 : Rat) ≤ D := by exact_mod_cast large
  have upper (x : V) : I x ≤ ((99:Rat)/100)*(D : Rat) :=
    d.weightedStars_internalLeaf_upper (base := 99/100) (target := targetOccupancy old reserve)
      (by norm_num) (targetOccupancy_ge_base (old := old) reserve regular D0 few) regular x
  have shared (x : V) : family.pathCenterWeight x+family.auxiliaryLeafWeight x ≤ I x-(8:Rat)/1000*(D : Rat) := by
    have iLower := d.weightedStars_internalLeaf_lower (by norm_num : (0 : Rat) ≤ 99/100)
      (targetOccupancy_ge_base (old := old) reserve regular D0 few) x
    have tLower := d.weightedStars_arcCenter_lower (by norm_num : (0 : Rat) ≤ 99/100)
      (targetOccupancy_ge_base (old := old) reserve regular D0 few) x
    have iL : ((d.arcCenters x).card : Rat)*(99/100)*(1-2/(2000 : Rat)) ≤ I x := iLower
    have tL : ((d.arcTails x).card : Rat)*(99/100)*(1-2/(2000 : Rat)) ≤ family.arcCenterWeight x := tLower
    have combined := mul_le_mul_of_nonneg_right (raw x) (show (0:Rat) ≤ 1-2/(2000:Rat) by norm_num)
    push_cast at combined
    have total : (1.009381608:Rat)*(D : Rat) ≤ I x+family.arcCenterWeight x := by
      nlinarith only [iL,tL,combined]
    have center := d.fractionalStars_centerOccupancy_le reserve regular D0 few x
    have aux := d.fractionalStars_auxiliary_le reserve regular D0 few x
    have ratio := (targetOccupancy_bounds (old := old) reserve regular D0 few x).2.2
    change family.arcCenterWeight x+family.pathCenterWeight x ≤ _ at center
    change family.auxiliaryLeafWeight x ≤ _ at aux
    linarith only [total, center, aux, ratio, range, few]
  let trials : StarRoleTrials V :=
    { roleProbability := fun x => I x/(D : Rat)
      role_lower := by
        intro x
        apply (le_div_iff₀ positive).mpr
        have hC : 0 ≤ family.pathCenterWeight x := Finset.sum_nonneg (fun i _ => family.weight_nonneg i)
        have hB : 0 ≤ family.auxiliaryLeafWeight x := Finset.sum_nonneg (fun i _ => family.weight_nonneg i)
        linarith only [shared x, hC, hB]
      role_upper := fun x => (div_le_iff₀ positive).mpr (upper x) }
  have roleMass (x : V) : trials.roleProbability x*(D : Rat) = I x := by
    change I x/(D : Rat)*(D : Rat) = I x
    field_simp
  change ∃ trials : StarRoleTrials V, _
  refine ⟨trials, d.fractionalStars_positionWeight reserve regular D0 few, ?_, ?_, ?_⟩
  · intro x b
    have internalEq := family.internalWeight_eq_targetRow x
    cases b
    · have covers := d.fractionalStars_totalTarget reserve regular D0 few x
      let rTrue := ((family.targetRow x true).map family.weight).sum
      let rFalse := ((family.targetRow x false).map family.weight).sum
      have parts : ((family.host.incident (family.targetSlot x)).map family.weight).sum = rTrue+rFalse := by
        have h := ((family.targetRow_perm x true).map family.weight).sum_eq
        simpa only [Bool.not_true, List.map_append, List.sum_append, rTrue, rFalse] using h
      change rFalse = (1-trials.roleProbability x)*(D : Rat)
      change ((family.host.incident (family.targetSlot x)).map family.weight).sum = (D : Rat) at covers
      change I x = rTrue at internalEq
      linarith only [covers, parts, internalEq, roleMass x]
    · change ((family.targetRow x true).map family.weight).sum = trials.roleProbability x*(D : Rat)
      exact internalEq.symm.trans (roleMass x).symm
  · intro x
    rw [family.sharedWeight_eq_path_plus_auxiliary]
    linarith only [shared x, roleMass x]
  · intro i j
    exact (d.weightedStars_target_is_ordinary (99/100) (targetOccupancy old reserve) (by norm_num)
      (targetOccupancy_ge_base (old := old) reserve regular D0 few) i j).symm

end
end WeakTotalColoring.StarSegmentation.StarArcSystem
