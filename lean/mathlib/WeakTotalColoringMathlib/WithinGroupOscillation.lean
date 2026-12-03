import WeakTotalColoringMathlib.FiniteCoordinateMoments
import WeakTotalColoringMathlib.OldColoringTerminal

namespace WeakTotalColoring.OldColoringBasic

open KempeDeactivation KempeOccupancy OccupancyPotential RealFiniteProbability
open scoped Classical BigOperators

noncomputable section

universe u v
variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

def siteChange (future : Fin (D + 1) → ℝ) (y : V) : ℝ :=
  |trialValue old regular partner future y false - trialValue old regular partner future y true|

def coinWeight (future : Fin (D + 1) → ℝ) (x : V) (coin : MixingPotentials.Coin G D) : ℝ :=
  ∑ y ∈ G.vertices.toFinset,
    if moves old regular partner y ∧ key old regular partner y = coin then
      overlapWeight G x y * siteChange old regular partner future y else 0

omit [DecidableEq V] in
theorem overlapWeight_nonneg (x y : V) : 0 ≤ overlapWeight G x y := by
  unfold overlapWeight
  split <;> positivity

theorem coinWeight_nonneg (future : Fin (D + 1) → ℝ) (x : V) (coin : MixingPotentials.Coin G D) :
    0 ≤ coinWeight old regular partner future x coin := by
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (overlapWeight_nonneg x y) (abs_nonneg _)
  · exact le_rfl

theorem expectation_codegreePotential (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → ℝ) (x : V) :
    (KempeRound.law G (D + 1)).toReal.expectation (fun bits => codegreePotential G
      (fun y => future ((KempeRound.recolor old partner involutive bits).missingColor regular y)) x) =
        codegreePotential G (preceding old regular partner future) x := by
  have after (bits : MixingPotentials.Coin G D → Bool) (y : V) :
      future ((KempeRound.recolor old partner involutive bits).missingColor regular y) =
        trialValue old regular partner future y (bits (key old regular partner y)) := by
    rw [KempeRound.recolor_missingColor]
    rfl
  simp only [codegreePotential, after, expectation_sum, expectation_mul, KempeRound.law, RandomCut.law]
  apply Finset.sum_congr rfl
  intro y _
  rw [FiniteProbability.expectation_toReal_coordinate, trial_mean]

private theorem trial_change_le (future : Fin (D + 1) → ℝ) (coin : MixingPotentials.Coin G D)
    (a b : MixingPotentials.Coin G D → Bool) (same : ∀ i, i ≠ coin → a i = b i) (y : V) :
    |trialValue old regular partner future y (a (key old regular partner y)) -
      trialValue old regular partner future y (b (key old regular partner y))| ≤
        if moves old regular partner y ∧ key old regular partner y = coin then
          siteChange old regular partner future y else 0 := by
  by_cases move : moves old regular partner y
  · by_cases keyEq : key old regular partner y = coin
    · rw [if_pos ⟨move, keyEq⟩]
      cases a (key old regular partner y) <;> cases b (key old regular partner y) <;>
        simp [siteChange, abs_sub_comm, abs_nonneg]
    · rw [if_neg (fun h => keyEq h.2), same _ keyEq, sub_self, abs_zero]
  · have unchanged : partner (missing old regular y) = missing old regular y := not_ne_iff.mp move
    rw [if_neg (fun h => move h.1)]
    simp [trialValue, unchanged]

theorem abs_codegreePotential_change_le (future : Fin (D + 1) → ℝ)
    (coin : MixingPotentials.Coin G D) (a b : MixingPotentials.Coin G D → Bool)
    (same : ∀ i, i ≠ coin → a i = b i) (x : V) :
    |codegreePotential G (fun y => trialValue old regular partner future y (a (key old regular partner y))) x -
      codegreePotential G (fun y => trialValue old regular partner future y (b (key old regular partner y))) x| ≤
      coinWeight old regular partner future x coin := by
  unfold codegreePotential coinWeight
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_sub, abs_mul, abs_of_nonneg (overlapWeight_nonneg x y)]
  exact (mul_le_mul_of_nonneg_left (trial_change_le old regular partner future coin a b same y)
    (overlapWeight_nonneg x y)).trans (by split <;> simp_all)

theorem abs_occupancy_change_le (active : V → Finset V)
    (neighbor : ∀ v y, y ∈ active v → G.Adj v y)
    (future : Fin (D + 1) → ℝ) (range : ∀ c, 0 ≤ future c ∧ future c ≤ 1)
    (coin : MixingPotentials.Coin G D) (a b : MixingPotentials.Coin G D → Bool)
    (same : ∀ i, i ≠ coin → a i = b i) (x : V) :
    |potential G active (fun y => trialValue old regular partner future y (a (key old regular partner y))) x -
      potential G active (fun y => trialValue old regular partner future y (b (key old regular partner y))) x| ≤
      coinWeight old regular partner future x coin := by
  have lower (bit : MixingPotentials.Coin G D → Bool) (y : V) :
      0 ≤ trialValue old regular partner future y (bit (key old regular partner y)) := (range _).1
  have upper (bit : MixingPotentials.Coin G D → Bool) (y : V) :
      trialValue old regular partner future y (bit (key old regular partner y)) ≤ 1 := (range _).2
  refine (abs_potential_sub_le_codegree G active _ _ x neighbor (lower a) (lower b) (upper a) (upper b)).trans ?_
  apply Finset.sum_le_sum
  intro y _
  have weights : (if y = x then (0 : ℝ) else (G.codegree x y : ℝ)) = overlapWeight G x y := by
    by_cases h : y = x <;> simp [h, overlapWeight]
  rw [weights]
  exact (mul_le_mul_of_nonneg_left (trial_change_le old regular partner future coin a b same y)
    (overlapWeight_nonneg x y)).trans (by split <;> simp_all)

/-- Every moving leaf belongs to exactly one coin row of the matrix. -/
theorem coinWeight_sum_eq (future : Fin (D + 1) → ℝ) (x : V) :
    (∑ coin, coinWeight old regular partner future x coin) =
      ∑ y ∈ G.vertices.toFinset,
        if moves old regular partner y then overlapWeight G x y * siteChange old regular partner future y else 0 := by
  unfold coinWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases move : moves old regular partner y
  · simp [move]
  · simp [move]

theorem coinWeight_sum_le (future : Fin (D + 1) → ℝ) (nonneg : ∀ c, 0 ≤ future c) (x : V) :
    (∑ coin, coinWeight old regular partner future x coin) ≤
      2 * codegreePotential G (preceding old regular partner future) x := by
  rw [coinWeight_sum_eq, codegreePotential, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have h0 : 0 ≤ trialValue old regular partner future y false := nonneg _
  have h1 : 0 ≤ trialValue old regular partner future y true := nonneg _
  have h : |trialValue old regular partner future y false - trialValue old regular partner future y true| ≤
      trialValue old regular partner future y false + trialValue old regular partner future y true :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases move : moves old regular partner y
  · rw [if_pos move]
    have scaled := mul_le_mul_of_nonneg_left h (overlapWeight_nonneg (G := G) x y)
    unfold siteChange preceding
    linarith only [scaled]
  · rw [if_neg move]
    unfold preceding
    exact mul_nonneg (by norm_num) (mul_nonneg (overlapWeight_nonneg x y) (div_nonneg (add_nonneg h0 h1) (by norm_num)))

/-- Each coin has at most two endpoints, giving the entry bound for
the normalized weight matrix after dividing by the degree. -/
theorem coinWeight_le_two_codegrees (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → ℝ) (D₂ : Nat) (delta : ℝ) (delta0 : 0 ≤ delta)
    (degreeBound : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (swing : ∀ y, siteChange old regular partner future y ≤ delta)
    (x : V) (coin : MixingPotentials.Coin G D) : coinWeight old regular partner future x coin ≤ 2 * D₂ * delta := by
  let E := (MixingPotentials.endpoints old regular partner coin).toFinset
  have eq : (G.vertices.toFinset.filter fun y => moves old regular partner y ∧ key old regular partner y = coin) = E := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, G.mem_vertices, true_and, E, MixingPotentials.mem_endpoints]
    exact and_comm
  have large : ∀ y, overlapWeight G x y ≤ (D₂ : ℝ) := by
    intro y
    by_cases eq : y = x
    · simp [overlapWeight, eq]
    · simpa [overlapWeight, eq] using (Nat.cast_le.mpr (degreeBound x y (Ne.symm eq)) : (G.codegree x y : ℝ) ≤ D₂)
  unfold coinWeight
  rw [← Finset.sum_filter, eq]
  calc
    _ ≤ ∑ _ ∈ E, (D₂ : ℝ) * delta := Finset.sum_le_sum fun y _ =>
      mul_le_mul (large y) (swing y) (abs_nonneg _) (Nat.cast_nonneg D₂)
    _ ≤ _ := by
      have small := (List.toFinset_card_le (MixingPotentials.endpoints old regular partner coin)).trans
        (MixingPotentials.endpoints_length_le_two old regular partner involutive coin)
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (by positivity)

end

end WeakTotalColoring.OldColoringBasic
