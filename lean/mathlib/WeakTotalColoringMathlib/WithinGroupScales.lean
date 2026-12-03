import WeakTotalColoringMathlib.DegreeScales
import WeakTotalColoringMathlib.DyadicBands

namespace WeakTotalColoring.OldColoringBasic

open DyadicLayers
open scoped Classical BigOperators

noncomputable section

/-- A dyadic majorant for a normalized entry when the parent size is
`2^(j+1)`. The constant leaves slack for the two-endpoint bound. -/
def roundWidth (j : Nat) : ℝ := dyadic (75 + j)

theorem roundWidth_pos (j : Nat) : 0 < roundWidth j := dyadic_pos _

theorem roundWidth_le_base (j : Nat) : roundWidth j ≤ dyadic 75 :=
  dyadic_antitone (Nat.le_add_right _ _)

theorem roundWidth_small (j : Nat) : roundWidth j ≤ 1 / 4 :=
  (roundWidth_le_base j).trans (by norm_num [dyadic])

theorem normalized_swing_le_roundWidth {D D₂ : Nat} (positive : 0 < D)
    (codegree : (D₂ : ℝ) ≤ (D : ℝ) / 10 ^ 24) (j : Nat) :
    (2 * (D₂ : ℝ) * (2 / (2 : ℝ) ^ (j + 1))) / D ≤ roundWidth j := by
  have d0 : 0 < (D : ℝ) := Nat.cast_pos.mpr positive
  have swing : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (j + 1) := by positivity
  have before : 2 * (D₂ : ℝ) * (2 / (2 : ℝ) ^ (j + 1)) ≤
      (2 / 10 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j * D := by
    calc
      _ ≤ 2 * ((D : ℝ) / 10 ^ 24) * (2 / (2 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left codegree (by norm_num)) swing
      _ = _ := by
        rw [pow_succ, one_div_pow]
        field_simp
        ring
  calc
    _ ≤ (2 / 10 ^ 24 : ℝ) * (1 / 2 : ℝ) ^ j := (div_le_iff₀ d0).mpr before
    _ ≤ _ := by
      unfold roundWidth dyadic
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 2048 in
theorem auxiliary_budget_of_degree {D : Nat} (large : 2 ^ 50 ≤ D) {j : Nat} (range : j < 160) :
    (2 : ℝ) * D * (1 / (D : ℝ) ^ 12) ≤ (roundWidth j) ^ 2 / 4 := by
  have size : (2 : ℝ) ^ 50 ≤ D := by exact_mod_cast large
  have pos : 0 < (D : ℝ) := lt_of_lt_of_le (by positivity) size
  have width := dyadic_antitone (show 75 + j ≤ 234 by omega)
  have lowerPow : ((2 : ℝ) ^ 50) ^ 11 ≤ (D : ℝ) ^ 11 := pow_le_pow_left₀ (by positivity) size _
  calc
    _ = 2 / (D : ℝ) ^ 11 := by
      rw [show (12 : Nat) = 11 + 1 by decide, pow_succ]
      field_simp [pos.ne']
    _ ≤ 2 / (((2 : ℝ) ^ 50) ^ 11) := div_le_div_of_nonneg_left (by norm_num) (by positivity) lowerPow
    _ ≤ (dyadic 234) ^ 2 / 4 := by norm_num [dyadic]
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (dyadic_pos _).le width _) (by norm_num)

theorem eventually_absence_rate : ∃ D₀ : Nat, ∀ D ≥ D₀,
    (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ (D : ℝ) / (2 * 10 ^ 18) := by
  obtain ⟨D₀, large⟩ := eventually_log2_succ_pow_le_degree (24 * 10 ^ 18) (by norm_num) 1
  refine ⟨D₀, fun D hD => ?_⟩
  have h := large.2 D hD
  simp only [pow_one] at h
  norm_num at h ⊢
  linarith

theorem roundWidth_index (j : Nat) : bandIndex (roundWidth j) = 75 + j := by
  let k := 75 + j
  have hNext : dyadic (k + 1) < dyadic k := by
    rw [dyadic_succ]
    linarith [dyadic_pos k]
  have pos := roundWidth_pos j
  apply Nat.le_antisymm
  · unfold bandIndex
    rw [dif_pos pos]
    exact Nat.find_min' _ hNext
  · apply Nat.le_of_not_gt
    intro h
    exact (not_lt_of_ge (dyadic_antitone (Nat.succ_le_of_lt h))) (bandIndex_lower pos)

theorem roundWidth_normalization (j : Nat) :
    16 * (2 * (100 : ℝ) + 0 + 1) ≤ Real.exp (((bandIndex (roundWidth j) : Nat) : ℝ) * (6 - 4)) := by
  rw [roundWidth_index]
  have up : (150 : ℝ) ≤ (↑(75 + j) : ℝ) * (6 - 4) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  apply le_trans _ (Real.exp_le_exp.mpr up)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 150 by norm_num) 3)
  norm_num [Finset.sum_range_succ, Nat.factorial]

def roundError (j : Nat) : ℝ :=
  2 * Real.sqrt (3 * roundWidth j * (6 * (((75 + j : Nat) : ℝ) + 1) + 1 + 15 * roundWidth j))

set_option maxRecDepth 2048 in
private theorem roundError_pointwise (j : Nat) :
    roundError j ≤ (5 / 10 ^ 10 : ℝ) * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j := by
  let C : ℝ := 5 / 10 ^ 10
  let M : ℝ := 6 * (((75 + j : Nat) : ℝ) + 1) + 1 + 15 * roundWidth j
  let t : ℝ := j
  have t0 : 0 ≤ t := Nat.cast_nonneg j
  have one : roundWidth j ≤ 1 := (roundWidth_small j).trans (by norm_num)
  have w0 : 0 ≤ roundWidth j := (roundWidth_pos j).le
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have mBound : M ≤ 500 * (t + 1) ^ 2 := by
    dsimp [M, t]
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]
  have width : roundWidth j ≤ dyadic 75 * (9 / 16 : ℝ) ^ j := by
    unfold roundWidth dyadic
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have hEq : ((3 / 4 : ℝ) ^ j) ^ 2 = (9 / 16 : ℝ) ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  change 2 * Real.sqrt (3 * roundWidth j * M) ≤ C * (t + 1) * (3 / 4 : ℝ) ^ j
  have sqrtArg : 0 ≤ 3 * roundWidth j * M := mul_nonneg (mul_nonneg (by norm_num) w0) M0
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by dsimp [C, t]; positivity)).mp
  rw [mul_pow, Real.sq_sqrt sqrtArg]
  calc
    _ ≤ 4 * (3 * (dyadic 75 * (9 / 16 : ℝ) ^ j) * (500 * (t + 1) ^ 2)) := by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left width (by norm_num)) mBound M0
        (mul_nonneg (by norm_num) (mul_nonneg (dyadic_pos _).le (pow_nonneg (by norm_num) _)))
    _ ≤ _ := by
      rw [mul_pow, mul_pow, hEq]
      have scalar : (4 : ℝ) * 3 * dyadic 75 * 500 ≤ C ^ 2 := by norm_num [dyadic, C]
      have h := mul_le_mul_of_nonneg_right scalar
        (mul_nonneg (sq_nonneg (t + 1)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) j))
      nlinarith only [h]

private theorem weighted_geometric_le (t : Nat) :
    (∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) ≤ 16 := by
  have closed : (∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) +
      (4 * (t : ℝ) + 16) * (3 / 4 : ℝ) ^ t = 16 := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ]
      linarith only [ih]
  exact (le_add_of_nonneg_right (by positivity)).trans closed.le

private theorem roundError_sum_range_le (n : Nat) :
    (∑ j ∈ Finset.range n, roundError j) ≤ (5 / 10 ^ 10 : ℝ) * 16 := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (5 / 10 ^ 10 : ℝ) * ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => roundError_pointwise j
    _ ≤ _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_geometric_le n) (by norm_num)

/-- At most two fair rounds at each binary width give the manuscript's
total budget for the normalized `W` and `F` deviations. -/
theorem sum_roundError_le {n : Nat} (stage : Fin n → Nat)
    (range : ∀ i, stage i < 160) (multiplicity : ∀ j, (Finset.univ.filter (fun i => stage i = j)).card ≤ 2) :
    (∑ i, roundError (stage i)) ≤ 3 / 10 ^ 8 := by
  have bound := roundError_sum_range_le 160
  rw [← Finset.sum_fiberwise_of_maps_to' (g := stage) (t := Finset.range 160)
    (fun i _ => Finset.mem_range.mpr (range i))]
  calc
    _ ≤ ∑ j ∈ Finset.range 160, 2 * roundError j := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multiplicity j)) (by unfold roundError; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [bound]

/-- List version of the schedule budget, preserving multiplicities. -/
theorem roundError_sum_list_le (stages : List Nat)
    (inRange : ∀ j ∈ stages, j < 160) (distinctPasses : ∀ j, stages.count j ≤ 2) :
    (stages.map roundError).sum ≤ 3 / 10 ^ 8 := by
  have nonneg (j : Nat) : 0 ≤ roundError j := by unfold roundError; positivity
  have sub : stages.toFinset ⊆ Finset.range 160 := fun j h => Finset.mem_range.mpr (inRange j (List.mem_toFinset.mp h))
  have bound := roundError_sum_range_le 160
  rw [Finset.sum_list_map_count]
  calc
    _ ≤ ∑ j ∈ stages.toFinset, 2 * roundError j := by
      apply Finset.sum_le_sum
      intro j _
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (distinctPasses j)) (nonneg j)
    _ ≤ ∑ j ∈ Finset.range 160, 2 * roundError j := Finset.sum_le_sum_of_subset_of_nonneg
      sub (fun j _ _ => mul_nonneg (by norm_num) (nonneg j))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [bound]

end

end WeakTotalColoring.OldColoringBasic
