import WeakTotalColoring.StarCut
import WeakTotalColoringMathlib.ExponentialPowerTails
import WeakTotalColoringMathlib.FiniteProductConcentration

namespace WeakTotalColoring
namespace StarCut

universe v

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

variable {n : ℕ} {G : Graph (Fin n)} {C : Type v} {old : EdgeColoring G C} {center : Fin n}

private def withCenter (center : Fin n) (value : Bool) (bits : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = center then value else bits i

private theorem withCenter_eq (center : Fin n) (value : Bool) (bits : Fin n → Bool) (h : bits center = value) :
    withCenter center value bits = bits := by
  funext i
  by_cases hi : i = center
  · subst i; simp [withCenter, h]
  · simp [withCenter, hi]

private def fixedCount (row : List (Request old center)) (value : Bool) (bits : Fin n → Bool) : ℕ :=
  eligibleCount row (withCenter center value bits)

private theorem fair_opposite (value : Bool) : RandomCut.fairBit.mass (fun b => value != b) = 1 / 2 := by
  have hf : RandomCut.fairBit.mass id = 1 / 2 := mass_bernoulli_true _ _ _
  cases value with
  | false =>
    have heq : (fun b : Bool => false != b) = id := by funext b; cases b <;> rfl
    rw [heq, hf]
  | true =>
    have heq : (fun b : Bool => true != b) = (fun b => !id b) := by funext b; cases b <;> rfl
    rw [heq, RandomCut.fairBit.mass_not, hf]
    norm_num

private theorem fixedCount_mean (row : List (Request old center)) (value : Bool) :
    (RandomCut.law n).expectation (fun bits => (fixedCount row value bits : Rat)) = (row.length : Rat) / 2 := by
  induction row with
  | nil => simp [fixedCount, eligibleCount, expectation_const]
  | cons r row ih =>
    have hr (bits : Fin n → Bool) : r.eligible (withCenter center value bits) = (value != bits r.head) := by
      unfold Request.eligible crossing
      simp [withCenter, r.head_ne_center]
    have exp : (fun bits => (fixedCount (r :: row) value bits : Rat)) =
        (fun bits => (if value != bits r.head then (1 : Rat) else 0) + (fixedCount row value bits : Rat)) := by
      funext bits
      unfold fixedCount eligibleCount
      simp only [List.filter_cons, hr]
      cases hb : (value != bits r.head) <;> simp [Nat.cast_succ, add_comm]
    rw [exp, expectation_add, expectation_indicator, ih]
    have hm : (RandomCut.law n).mass (fun ω => value != ω r.head) = 1 / 2 :=
      (mass_coordinate (fun _ : Fin n => RandomCut.fairBit) r.head (fun b => value != b)).trans (fair_opposite value)
    rw [hm, List.length_cons, Nat.cast_succ]
    ring

private def headIndices (row : List (Request old center)) : Finset ℕ :=
  (row.map fun r => r.head.1).toFinset

private theorem mem_headIndices (row : List (Request old center)) (i : ℕ) :
    i ∈ headIndices row ↔ ∃ r ∈ row, r.head.1 = i := by
  simp [headIndices]

private theorem headIndices_subset_range (row : List (Request old center)) : headIndices row ⊆ Finset.range n := by
  intro i hm
  obtain ⟨r, _, rfl⟩ := (mem_headIndices row i).mp hm
  exact Finset.mem_range.mpr r.head.isLt

private def oscillation (row : List (Request old center)) (K i : ℕ) : ℝ :=
  if i ∈ headIndices row then (K : ℝ) else 0

private theorem fixedCount_oscillation (row : List (Request old center)) (K : ℕ) (hK : ColorMultiplicity row K)
    (value : Bool) (i : Fin n) (bits bits' : Fin n → Bool) (same : ∀ j, j ≠ i → bits j = bits' j) :
    (fixedCount row value bits : ℝ) ≤ (fixedCount row value bits' : ℝ) + oscillation row K i.1 := by
  by_cases h : i.1 ∈ headIndices row
  · rw [oscillation, if_pos h]
    have same' (j : Fin n) (hj : j ≠ i) :
        withCenter center value bits j = withCenter center value bits' j := by
      by_cases hcenter : j = center <;> simp [withCenter, hcenter, same j hj]
    have hcenter : withCenter center value bits center = withCenter center value bits' center := by simp [withCenter]
    exact_mod_cast (coordinate_oscillation row K hK i _ _ hcenter same').1
  · have unchanged (r : Request old center) (hr : r ∈ row) :
        r.eligible (withCenter center value bits) = r.eligible (withCenter center value bits') := by
      have hAway : r.head ≠ i := fun he => h ((mem_headIndices row i.1).mpr ⟨r, hr, congrArg Fin.val he⟩)
      unfold Request.eligible crossing
      simp [withCenter, r.head_ne_center, same r.head hAway]
    rw [oscillation, if_neg h, add_zero, fixedCount, fixedCount, eligibleCount, eligibleCount, List.filter_congr unchanged]

private theorem sum_oscillation_sq (row : List (Request old center)) (K : ℕ) :
    (∑ i ∈ Finset.range n, oscillation row K i ^ 2) = (K : ℝ) ^ 2 * (headIndices row).card := by
  have hfilter : (Finset.range n).filter (fun j => j ∈ headIndices row) = headIndices row := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨headIndices_subset_range row h, h⟩⟩
  have hsq (j : ℕ) : oscillation row K j ^ 2 = if j ∈ headIndices row then (K : ℝ) ^ 2 else 0 := by
    by_cases h : j ∈ headIndices row <;> simp [oscillation, h]
  simp_rw [hsq]
  rw [← Finset.sum_filter, hfilter]
  simp [mul_comm]

private theorem fixedCount_tail (row : List (Request old center)) (K : ℕ) (hK : ColorMultiplicity row K)
    (hKpos : 0 < K) (hRow : 0 < row.length) (value : Bool) {z : ℝ} (hz : 0 < z) :
    (RandomCut.law n).toReal.mass (fun bits => z ≤ |(fixedCount row value bits : ℝ) - (row.length : ℝ) / 2|) ≤
      2 * Real.exp (-(2 * z ^ 2) / ((K : ℝ) ^ 2 * (row.length : ℝ))) := by
  have hHeads : 0 < (headIndices row).card := by
    cases row with
    | nil => simp at hRow
    | cons r row => exact Finset.card_pos.mpr ⟨r.head.1, (mem_headIndices (r :: row) r.head.1).mpr
        ⟨r, List.mem_cons_self, rfl⟩⟩
  have hVar : 0 < ∑ i ∈ Finset.range n, oscillation row K i ^ 2 := by
    rw [sum_oscillation_sq]
    exact mul_pos (pow_pos (by exact_mod_cast hKpos) _) (by exact_mod_cast hHeads)
  have hUpper : (∑ i ∈ Finset.range n, oscillation row K i ^ 2) ≤ (K : ℝ) ^ 2 * (row.length : ℝ) := by
    rw [sum_oscillation_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (K : ℝ))
    have hcap : (headIndices row).card ≤ row.length := by
      unfold headIndices
      simpa using List.toFinset_card_le (row.map fun r : Request old center => r.head.1)
    exact_mod_cast hcap
  have hMean : (RandomCut.law n).toReal.expectation (fun bits => (fixedCount row value bits : ℝ)) =
      (row.length : ℝ) / 2 := by
    calc
      _ = ((RandomCut.law n).expectation (fun bits => (fixedCount row value bits : Rat)) : ℝ) := by
        simpa only [Rat.cast_natCast] using expectation_toReal (RandomCut.law n) (fun bits => (fixedCount row value bits : Rat))
      _ = _ := by rw [fixedCount_mean, Rat.cast_div]; norm_num
  have hTail := finite_mcdiarmid_independentTrials (fun _ => RandomCut.fairBit) n false
    (fun bits => (fixedCount row value bits : ℝ)) (oscillation row K) (fixedCount_oscillation row K hK value)
    (fun i _ => by unfold oscillation; split <;> positivity) hVar hz
  change (RandomCut.law n).toReal.mass (fun bits => z ≤ |(fixedCount row value bits : ℝ) -
    (RandomCut.law n).toReal.expectation (fun x => (fixedCount row value x : ℝ))|) ≤ _ at hTail
  rw [hMean] at hTail
  refine hTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (a := 2 * z ^ 2) (by positivity) hVar hUpper)

/-- The rational test for a deviation from half the total weight of the row. -/
def countDeviation (row : List (Request old center)) (z : Rat) (bits : Fin n → Bool) : Bool :=
  decide (z ≤ |(eligibleCount row bits : Rat) - (row.length : Rat) / 2|)

private def fixedDeviation (row : List (Request old center)) (z : Rat) (value : Bool) (bits : Fin n → Bool) : Bool :=
  countDeviation row z (withCenter center value bits)

private theorem fixedDeviation_depends (row : List (Request old center)) (z : Rat) (value : Bool) :
    FiniteProbability.DependsOn (fixedDeviation row z value) (fun i => i ≠ center) := by
  intro a b heq
  have hf : withCenter center value a = withCenter center value b := by
    funext i
    by_cases hi : i = center <;> simp [withCenter, hi, heq]
  rw [fixedDeviation, fixedDeviation, hf]

private theorem centerEvent_depends (value : Bool) :
    FiniteProbability.DependsOn (centerEvent center value) (fun i => i = center) := by
  intro a b same
  change (a center == value) = (b center == value)
  rw [same center rfl]

private theorem center_branch_mass (row : List (Request old center)) (z : Rat) (value : Bool) :
    (RandomCut.law n).mass (fun bits => centerEvent center value bits && fixedDeviation row z value bits) =
      (1 / 2 : Rat) * (RandomCut.law n).mass (fixedDeviation row z value) := by
  have hf := mass_and_of_disjoint_coordinates (domain := fun _ : Fin n => Bool)
    (fun _ => RandomCut.fairBit) (centerEvent center value) (fixedDeviation row z value)
    (fun i => i = center) (fun i => i ≠ center) (centerEvent_depends value)
    (fixedDeviation_depends row z value) (fun i hi hne => hne hi)
  change (RandomCut.law n).mass (fun bits => centerEvent center value bits && fixedDeviation row z value bits) =
    (RandomCut.law n).mass (centerEvent center value) * (RandomCut.law n).mass (fixedDeviation row z value) at hf
  rw [centerEvent_mass] at hf
  exact hf

private theorem deviation_mass_partition (row : List (Request old center)) (z : Rat) :
    (RandomCut.law n).mass (countDeviation row z) =
      (1 / 2 : Rat) * (RandomCut.law n).mass (fixedDeviation row z false) +
        (1 / 2 : Rat) * (RandomCut.law n).mass (fixedDeviation row z true) := by
  have hfalse : (fun bits => !bits center && countDeviation row z bits) =
      fun bits => centerEvent center false bits && fixedDeviation row z false bits := by
    funext bits
    change (!bits center && countDeviation row z bits) = ((bits center == false) && fixedDeviation row z false bits)
    cases hb : bits center <;> simp [fixedDeviation, withCenter_eq, *]
  have htrue : (fun bits => bits center && countDeviation row z bits) =
      fun bits => centerEvent center true bits && fixedDeviation row z true bits := by
    funext bits
    change (bits center && countDeviation row z bits) = ((bits center == true) && fixedDeviation row z true bits)
    cases hb : bits center <;> simp [fixedDeviation, withCenter_eq, *]
  have hp := (RandomCut.law n).mass_partition (countDeviation row z) (fun bits => bits center)
  rw [hfalse, htrue, center_branch_mass, center_branch_mass] at hp
  exact hp.symm

private theorem fixedDeviation_tail_cast (row : List (Request old center)) (K : ℕ) (hK : ColorMultiplicity row K)
    (hKpos : 0 < K) (hRow : 0 < row.length) (value : Bool) {z : Rat} (hz : 0 < z) :
    ((RandomCut.law n).mass (fixedDeviation row z value) : ℝ) ≤
      2 * Real.exp (-(2 * (z : ℝ) ^ 2) / ((K : ℝ) ^ 2 * (row.length : ℝ))) := by
  rw [← mass_toReal]
  have hevent : (fun bits => fixedDeviation row z value bits = true) =
      fun bits => (z : ℝ) ≤ |(fixedCount row value bits : ℝ) - (row.length : ℝ) / 2| := by
    funext bits
    apply propext
    rw [fixedDeviation, countDeviation, decide_eq_true_eq]
    change (z ≤ |(fixedCount row value bits : Rat) - (row.length : Rat) / 2|) ↔ _
    have hcast : ((|(fixedCount row value bits : Rat) - (row.length : Rat) / 2| : Rat) : ℝ) =
        |(fixedCount row value bits : ℝ) - (row.length : ℝ) / 2| := by push_cast; rfl
    rw [← hcast, Rat.cast_le]
  rw [hevent]
  exact fixedCount_tail row K hK hKpos hRow value (by exact_mod_cast hz)

/-- The star test concentrates under the original rational cut law. The shared center bit does
not contribute to the sum of squared oscillations. -/
theorem countDeviation_mass_cast_le (row : List (Request old center)) (K : ℕ) (hK : ColorMultiplicity row K)
    (hKpos : 0 < K) (hRow : 0 < row.length) {z : Rat} (hz : 0 < z) :
    ((RandomCut.law n).mass (countDeviation row z) : ℝ) ≤
      2 * Real.exp (-(2 * (z : ℝ) ^ 2) / ((K : ℝ) ^ 2 * (row.length : ℝ))) := by
  have hfalse := fixedDeviation_tail_cast row K hK hKpos hRow false hz
  have htrue := fixedDeviation_tail_cast row K hK hKpos hRow true hz
  rw [deviation_mass_partition, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_div]
  norm_num
  linarith only [hfalse, htrue]

/-- Turn the exponential tail into a rational inverse-power bound uniformly at a power scale. -/
theorem countDeviation_mass_le_inversePower_of_scale (row : List (Request old center)) (K : ℕ)
    (hK : ColorMultiplicity row K) (hKpos : 0 < K) (hRow : 0 < row.length) {z : Rat} (hz : 0 < z)
    (D : ℕ) (hD : 0 < D) {u alpha : ℝ} (hu : 0 < u) (hAlpha : 0 < alpha) (ell k : ℕ)
    (hSize : (D : ℝ) ≤ u ^ ell) (hRate : alpha * u ≤ (2 * (z : ℝ) ^ 2) / ((K : ℝ) ^ 2 * (row.length : ℝ)))
    (hThreshold : 2 * (((ell * k + 1).factorial : ℕ) : ℝ) / alpha ^ (ell * k + 1) ≤ u) :
    (RandomCut.law n).mass (countDeviation row z) ≤ 1 / (D : Rat) ^ k := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hr := two_exp_neg_le_inverse_power_of_scale hDR hu hAlpha ell k hSize hRate hThreshold
  have hTail := countDeviation_mass_cast_le row K hK hKpos hRow hz
  rw [neg_div] at hTail
  have hm := hTail.trans hr
  have hCast : ((1 / (D : Rat) ^ k : Rat) : ℝ) = 1 / (D : ℝ) ^ k := by push_cast; rfl
  rw [← hCast] at hm
  exact_mod_cast hm

end
end StarCut
end WeakTotalColoring
