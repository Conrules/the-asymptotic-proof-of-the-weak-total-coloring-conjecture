import WeakTotalColoringMathlib.PaletteDepthBudget
import WeakTotalColoringMathlib.PaletteDepthScores

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open PaletteAveraging GraphFinsets

universe u

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (regular : G.Regular D) (groups : PaletteGroups (D+1))

private theorem parentPairMass_nonneg {d : ℕ} (parent : V → groups.Parent d)
    (active : groups.Parent d → Prop) (x : V) :
    0 ≤ parentPairMass G D parent active (parentSizeAt groups d) x := by
  unfold parentPairMass
  exact Finset.sum_nonneg (fun _ _ => by unfold parentSizeAt; positivity)

private theorem exists_depth_step_of_inactive (S : ℕ) (hS : 3 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (d : ℕ)
    (noActive : ¬ (groups.activeSizes d).Nonempty)
    (current : EdgeColoring G (Fin (D+1))) (error : ℝ) (bounded : DepthBounds regular groups current d error) :
    DepthBounds regular groups current (d+1) (error + groups.depthBudget d) := by
  let parent := parentVertex current regular (groups.parentOf d)
  let plan : DepthAverages groups d 0 := DepthAverages.choose (fun p => by
    have h := parentSizeAt_pos p S (by omega) sizes
    unfold parentSizeAt at h
    exact_mod_cast h)
  have stable (x : V) : groups.parentOf d (current.missingColor regular x) = parent x := rfl
  have inactive (p : groups.Parent d) : ¬ groups.parentActive d p := fun hp =>
    noActive ⟨(groups.parentPalette d p).card, (groups.mem_activeSizes_iff d _).mpr ⟨p,hp,rfl⟩⟩
  have hLin (b : Bool) (x : V) : normalizedLinearAt regular groups current (d+1) b x =
      normalizedLinearAt regular groups current d b x :=
    DepthAverages.inactive_linear_same regular current parent stable b x (inactive (parent x))
  have hEmpty (x : V) : splitPairs G parent (groups.parentActive d) x = ∅ := by
    ext p
    exact ⟨fun hp => (inactive (parent p.1) ((mem_splitPairs parent _ _ p).mp hp).2.2.2.2).elim,
      fun hp => (Finset.notMem_empty _ hp).elim⟩
  have hPair (x : V) : normalizedPairsAt regular groups current (d+1) x =
      normalizedPairsAt regular groups current d x := by
    rw [plan.pairForecast_final_eq regular current parent stable S hS sizes x]
    unfold normalizedPairsAt
    change _ = parentPairMass G D parent (fun _ => True) (parentSizeAt groups d) x
    rw [DepthAverages.parentPairMass_partition (G := G) parent x]
    simp [DepthAverages.pairForecast, parentPairMass, hEmpty]
  rw [depthBudget, if_neg noActive, add_zero]
  exact ⟨fun x => by rw [hLin]; exact bounded.codegree_lower x,
    fun b x => by rw [hLin]; exact bounded.linear_upper b x,
    fun x => by rw [hPair]; exact bounded.pairs_upper x⟩

private theorem at_least_four_hundred (S : ℕ) (large : 2^160 ≤ S)
    {s : ℕ} (small : S ≤ s) : (400 : ℝ) ≤ s := by
  exact_mod_cast (show (400 : ℕ) ≤ s from (by decide : 400 ≤ 2^160).trans (large.trans small))

private theorem inverse_le_inverse_sqrt {s : ℝ} (hS : 1 ≤ s) :
    1 / s ≤ 1 / Real.sqrt s := by
  have hSqrt : 1 ≤ Real.sqrt s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS
  have hSq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith only [hS])
  have hCompare : Real.sqrt s ≤ s := by
    nlinarith only [hSq, mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr hSqrt)]
  exact one_div_le_one_div_of_le (by linarith only [hSqrt]) hCompare

/-- One complete split depth, including the reverse execution of its
averaging schedule and the deterministic error charged to that depth. -/
theorem exists_depth_step (S : ℕ) (large : 2^160 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (hD : 0 < D) (d : ℕ)
    (current : EdgeColoring G (Fin (D+1))) (error : ℝ) (hErr : error ≤ 1)
    (bounded : DepthBounds regular groups current d error) :
    ∃ final : EdgeColoring G (Fin (D+1)),
      DepthBounds regular groups final (d+1) (error + groups.depthBudget d) := by
  have hS : 3 ≤ S := (by decide : 3 ≤ 2^160).trans large
  by_cases active : (groups.activeSizes d).Nonempty
  · let s := groups.minimumActiveSize d
    let j := groups.activeBand d
    let R := (3*s).log2+1
    let E := DyadicLayers.unconditionedThreshold 10000 (100 / (s : ℝ))
    let parent := parentVertex current regular (groups.parentOf d)
    let side := sideSizeAt groups d
    let big := parentSizeAt groups d
    have hPSize (a : groups.Parent d) : 0 < big a := parentSizeAt_pos a S (by omega) sizes
    have hPosCard (a : groups.Parent d) : 0 < (groups.parentPalette d a).card := by
      have h := hPSize a
      change 0 < ((groups.parentPalette d a).card : ℝ) at h
      exact_mod_cast h
    let plan : DepthAverages groups d R := DepthAverages.choose hPosCard
    have hsS : S ≤ s := (groups.minimumActiveSize_bounds S (by omega) sizes active).1
    have hLarge : (400 : ℝ) ≤ s := at_least_four_hundred S large hsS
    have sPos : 0 < (s : ℝ) := by linarith only [hLarge]
    have hBand : 2^(160+j) ≤ s ∧ s < 2^(161+j) := groups.activeBand_bounds (large.trans hsS)
    have hRounds : R ≤ j+164 := by
      have h3s : 3*s ≠ 0 := by dsimp [s] at hsS ⊢; omega
      have hPow : 3*s < 2^(j+163) := by
        rw [show j+163 = (161+j)+2 by omega, pow_add]
        have hpos := Nat.pow_pos (a := 2) (n := 161+j) (by decide)
        norm_num at hpos ⊢
        have hUpper := hBand.2
        omega
      have hLog := (Nat.log2_lt h3s).mpr hPow
      dsimp only [R]
      omega
    have hRoundError : 1 / (2 : ℝ)^R ≤ 1 / (s : ℝ) := by
      have hPow : s ≤ 2^R := (by omega : s ≤ 3*s).trans (Nat.le_of_lt Nat.lt_log2_self)
      exact one_div_le_one_div_of_le sPos (by exact_mod_cast hPow)
    have hE : 0 ≤ E := by unfold E DyadicLayers.unconditionedThreshold; positivity
    have hBudget : (R : ℝ) * (E+2/(s:ℝ)) + 40/(s:ℝ) ≤ groups.depthBudget d := by
      have hR : (R : ℝ) ≤ (j : ℝ)+164 := by exact_mod_cast hRounds
      have hSqrt : 40/(s:ℝ) ≤ 40/Real.sqrt (s:ℝ) := by
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
          (inverse_le_inverse_sqrt (show (1 : ℝ) ≤ s by linarith only [hLarge]))
          (show 0 ≤ (40 : ℝ) by norm_num)
      have hTwo : (2 : ℝ)/(s:ℝ) ≤ 8/(s:ℝ) := div_le_div_of_nonneg_right (by norm_num) sPos.le
      have hLeft : 0 ≤ E+2/(s:ℝ) := add_nonneg hE (div_nonneg (by norm_num) sPos.le)
      have hRight : 0 ≤ (j : ℝ)+164 := add_nonneg (Nat.cast_nonneg j) (by norm_num)
      rw [depthBudget, if_pos active]
      calc
        _ ≤ ((j : ℝ)+164) * (E+8/(s:ℝ)) + 40/Real.sqrt (s:ℝ) :=
          add_le_add (mul_le_mul hR (add_le_add (le_refl E) hTwo) hLeft hRight) hSqrt
        _ ≤ _ := splitDepth_error_le j s (by exact_mod_cast hBand.1) (by exact_mod_cast hBand.2)
    have hLinBudget : (R : ℝ) * E + 8 / (s:ℝ) ≤ groups.depthBudget d := by
      refine le_trans ?_ hBudget
      have hR : 0 ≤ (R : ℝ) := by positivity
      have hp : 0 ≤ (R : ℝ) * (2/(s:ℝ)) := mul_nonneg hR (by positivity)
      have hu : (8 : ℝ)/(s:ℝ) ≤ 40/(s:ℝ) := div_le_div_of_nonneg_right (by norm_num) sPos.le
      nlinarith only [hp,hu]
    have rowMass (b : Bool) (x : V) (_ : groups.parentActive d (parent x)) :
        (∑ y ∈ sameParent G parent x, splitWeights G D b x y) ≤ 2 * big (parent x) := by
      have h := (bounded.linear_upper b x).trans (show 1+error ≤ 2 by linarith only [hErr])
      change (∑ y ∈ sameParent G parent x, splitWeights G D b x y) / big (parent x) ≤ 2 at h
      exact (div_le_iff₀ (hPSize _)).mp h
    have codegreeMass (x : V) (act : groups.parentActive d (parent x)) :
        (∑ v ∈ neighbors G x, ((otherLeaves G parent v x).card : ℝ)) ≤ 2 * (D : ℝ) * big (parent x) := by
      have h := rowMass false x act
      have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
      change (∑ y ∈ sameParent G parent x, codegreeWeight G D x y) ≤ _ at h
      dsimp only [parent] at h ⊢
      rw [codegreeWeight_mass_eq] at h
      rw [otherLeaves_mass_eq]
      have hm := (div_le_iff₀ hDR).mp h
      exact hm.trans_eq (by ring)
    have pairMass (x : V) : parentPairMass G D parent (groups.parentActive d) big x ≤ 2 := by
      have h := (bounded.pairs_upper x).trans (show 1+error ≤ 2 by linarith only [hErr])
      change parentPairMass G D parent (fun _ => True) big x ≤ 2 at h
      rw [DepthAverages.parentPairMass_partition parent x] at h
      linarith only [h, parentPairMass_nonneg (G := G) groups parent (fun a => ¬ groups.parentActive d a) x]
    have largeParent (p : groups.Parent d) (hp : groups.parentActive d p) : (s : ℝ) ≤ big p := by
      change (groups.minimumActiveSize d : ℝ) ≤ ((groups.parentPalette d p).card : ℝ)
      exact_mod_cast groups.minimumActiveSize_le
        ((groups.mem_activeSizes_iff d _).mpr ⟨p,hp,rfl⟩)
    obtain ⟨final,stable,hLin,hPair⟩ := plan.exists_coloring_after_depth regular parent big side hD s hLarge
      (fun a b => sideSizeAt_pos a b) largeParent
      (fun a ha b => parentSizeAt_le_four_side a b S hS sizes ha) rowMass codegreeMass pairMass R le_rfl
      current (fun _ => rfl)
    have hLinear (b : Bool) (x : V) :
        |normalizedLinearAt regular groups final (d+1) b x -
          normalizedLinearAt regular groups current d b x| ≤ groups.depthBudget d := by
      by_cases act : groups.parentActive d (parent x)
      · let r := (x, DepthAverages.childSide regular final groups d x)
        have hStep := hLin b r act
        have hStart := plan.linearForecast_initial_le_error regular current S hS sizes hD (1/(s:ℝ))
          (by positivity) hRoundError b r act (rowMass b x act)
        have hEnd := plan.linearForecast_final_eq regular final parent stable S hS sizes b x act
        change normalizedLinearAt regular groups final (d+1) b x =
          plan.linearForecast regular parent side final 0 b r at hEnd
        change |plan.linearForecast regular parent side final 0 b r -
          plan.linearForecast regular parent side current R b r| ≤ (R : ℝ)*E at hStep
        rw [← hEnd] at hStep
        have hTri := abs_sub_le (normalizedLinearAt regular groups final (d+1) b x)
          (plan.linearForecast regular parent side current R b r) (normalizedLinearAt regular groups current d b x)
        change |plan.linearForecast regular parent side current R b r - normalizedLinearAt regular groups current d b x|
          ≤ 8*(1/(s:ℝ)) at hStart
        rw [← mul_div_assoc, mul_one] at hStart
        linarith only [hStart, hStep, hTri, hLinBudget]
      · rw [DepthAverages.inactive_linear_same regular final parent stable b x act]
        change |normalizedLinearAt regular groups current d b x - normalizedLinearAt regular groups current d b x| ≤ _
        simpa only [sub_self, abs_zero] using groups.depthBudget_nonneg d
    have hPairs (x : V) : normalizedPairsAt regular groups final (d+1) x ≤ 1 + (error + groups.depthBudget d) := by
      have hDelta : 1/(s:ℝ) ≤ 1 := by
        apply (div_le_iff₀ sPos).mpr
        linarith only [hLarge]
      have hStart := plan.pairForecast_initial_le regular current S hS sizes hD (1/(s:ℝ))
        (by positivity) hDelta hRoundError x (pairMass x)
      have hEnd := plan.pairForecast_final_eq regular final parent stable S hS sizes x
      have hPrev := bounded.pairs_upper x
      change parentPairMass G D parent (fun _ => True) big x ≤ _ at hPrev
      rw [DepthAverages.parentPairMass_partition parent x] at hPrev
      have hStep := (abs_le.mp (hPair x)).2
      change plan.pairForecast regular parent side final 0 x - plan.pairForecast regular parent side current R x ≤
        (R : ℝ)*(E+2/(s:ℝ)) at hStep
      change normalizedPairsAt regular groups final (d+1) x = plan.pairForecast regular parent side final 0 x +
        parentPairMass G D parent (fun a => ¬groups.parentActive d a) big x at hEnd
      change plan.pairForecast regular parent side current R x ≤
        parentPairMass G D parent (groups.parentActive d) big x + 40 * (1/(s:ℝ)) at hStart
      rw [← mul_div_assoc, mul_one] at hStart
      linarith only [hBudget,hStart,hEnd,hPrev,hStep]
    refine ⟨final, ⟨?_, ?_, hPairs⟩⟩
    · intro x
      linarith only [(abs_le.mp (hLinear false x)).1, bounded.codegree_lower x]
    · intro b x
      linarith only [(abs_le.mp (hLinear b x)).2, bounded.linear_upper b x]
  · exact ⟨current, exists_depth_step_of_inactive regular groups S hS sizes d active current error bounded⟩

end
end WeakTotalColoring.PaletteGroups
