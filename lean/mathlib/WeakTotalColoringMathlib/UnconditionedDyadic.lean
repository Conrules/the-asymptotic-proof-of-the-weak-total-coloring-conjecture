import WeakTotalColoringMathlib.FiniteDyadicConcentration

namespace WeakTotalColoring.DyadicLayers

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

universe u v

def unconditionedThreshold (C beta : ℝ) : ℝ :=
  2 * Real.sqrt (C * beta * (200 * ((bandIndex beta : ℝ) + 1) + 1 + 5 * C * beta))

/-- Apply the dyadic difference lemma to a finite family of statistics
with unconditional means and uniform row, column and entry caps. -/
theorem exists_concentrated_without_parameters {n : ℕ} {A : Type u} {R : Type v}
    (draws : Fin n → FiniteProbability A) (default : A) (rows : Finset R)
    (statistic : R → (Fin n → A) → ℝ) (entry : R → Fin n → ℝ)
    (C beta : ℝ) (C₀ : 1 ≤ C) (C₁ : C ≤ 10000) (positive : 0 < beta) (small : beta ≤ 1 / 4)
    (bounded : ∀ r ∈ rows, ∀ i, 0 ≤ entry r i ∧ entry r i ≤ beta)
    (rowBound : ∀ r ∈ rows, (∑ i, entry r i) ≤ C)
    (columnBound : ∀ i, (∑ r ∈ rows, entry r i) ≤ C)
    (oscillation : ∀ r ∈ rows, ∀ i, ∀ x y : Fin n → A, (∀ j ≠ i, x j = y j) →
      statistic r x ≤ statistic r y + entry r i) :
    ∃ x : Fin n → A, ∀ r ∈ rows,
      |statistic r x - (independentTrials draws).toReal.expectation (statistic r)| ≤ unconditionedThreshold C beta := by
  let pad (i : ℕ) : FiniteProbability A := if h : i < n then draws ⟨i,h⟩ else point default
  have hPad : (fun (i : Fin n) => pad i.val) = draws := by funext i; simp [pad, i.isLt]
  have hk : (2 : ℝ) ≤ (bandIndex beta : ℝ) := by exact_mod_cast two_le_bandIndex positive small
  have hExp : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hNormalize : 16 * (2 * C + 0 + 1) ≤ Real.exp ((bandIndex beta : ℝ) * (200 - 4)) := by
    calc
      _ ≤ (2 : ℝ) ^ 20 := by linarith only [C₁]
      _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) hExp _
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hk])
  obtain ⟨outcome, hOutcome, _⟩ := exists_dyadic_concentrated_outcome pad default rows statistic (fun _ => ∅)
    entry (fun _ => C) (fun _ => beta) C 0 200 beta 1 C₀ (by norm_num) (by norm_num) positive small
    (by norm_num) hExp hNormalize (fun r hr i => (bounded r hr i).1)
    (fun r hr => ⟨positive.le, le_rfl, fun i => (bounded r hr i).2⟩) rowBound columnBound
    (by simp) (by simp) (fun r hr i _ => oscillation r hr i)
    (∅ : Finset Unit) (fun _ => ∅) (fun _ _ => false) (fun _ => 0)
    (by simp) (by simp) (by simp)
    (by intro j; simpa only [Finset.filter_empty, Finset.sum_empty] using
      div_nonneg (sq_nonneg beta) (by norm_num : (0 : ℝ) ≤ 4)) (by simp)
  refine ⟨outcome, fun r hr => ?_⟩
  have h := (hOutcome r hr).1 positive
  have hMean : revealedMean (fun i : Fin n => pad i.val) ∅ (statistic r) outcome =
      (independentTrials draws).toReal.expectation (statistic r) := by
    rw [hPad, revealedMean]
    congr 1
  rw [hMean] at h
  unfold unconditionedThreshold
  have hInv : 5 * C * beta ^ 2 / beta = 5 * C * beta := by field_simp [positive.ne']
  simpa only [hInv, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero] using h

end
end WeakTotalColoring.DyadicLayers
