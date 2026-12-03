import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring
namespace FiniteProbability

universe u v

noncomputable section
open scoped Classical BigOperators

variable {I : Type v} {n : ℕ} {domain : Fin n → Type u}

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have hDen : 0 < 1 + 2 * x := by linarith
  have hExp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith only [Real.add_one_le_exp (2 * x)]
  have hProd : 1 ≤ (1 - x) * (1 + 2 * x) := by
    nlinarith only [mul_nonneg h₀ (show 0 ≤ 1 - 2 * x by linarith)]
  rw [Real.exp_neg, ← one_div]
  exact (div_le_div_of_nonneg_left (by norm_num) hDen hExp).trans ((div_le_iff₀ hDen).mpr hProd)

private theorem exp_neg_sum_le_avoidanceProduct (tests : Finset I) (weight : I → ℝ)
    (h : ∀ i ∈ tests, 0 ≤ weight i ∧ weight i ≤ 1 / 2) :
    Real.exp (-(2 * ∑ i ∈ tests, weight i)) ≤ ∏ i ∈ tests, (1 - weight i) := by
  have hArg : -(2 * ∑ i ∈ tests, weight i) = ∑ i ∈ tests, -(2 * weight i) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hArg, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun i hi => exp_neg_two_mul_le_one_sub (h i hi).1 (h i hi).2)

private theorem cast_avoidanceWeight (weight : I → Rat) (indices : List I) (nodup : indices.Nodup) :
    (avoidanceWeight weight indices : ℝ) = ∏ i ∈ indices.toFinset, (1 - (weight i : ℝ)) := by
  rw [List.prod_toFinset _ nodup]
  clear nodup
  induction indices with
  | nil => simp [avoidanceWeight]
  | cons i indices ih => simp [avoidanceWeight, Rat.cast_mul, Rat.cast_sub, ih]

/-- Weighted local avoidance from strict per-coordinate budgets. The strict slack allows the
real weights to be replaced by rational weights and the finite conditional local lemma to apply. -/
theorem exists_avoiding_of_positive_coordinate_weights
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : Finset I)
    (read : I → Finset (Fin n)) (bad : I → ((i : Fin n) → domain i) → Bool) (weight : I → ℝ)
    (theta : ℝ) (hTheta : theta ≤ 1)
    (hRead : ∀ i ∈ tests, (read i).Nonempty)
    (hLocal : ∀ i ∈ tests, DependsOn (bad i) (fun j => j ∈ read i))
    (hWeight : ∀ i ∈ tests, 0 < weight i)
    (hBudget : ∀ j : Fin n, ∑ i ∈ tests.filter (fun i => j ∈ read i), weight i < theta / 2)
    (hMass : ∀ i ∈ tests, ((independentTrials trials).mass (bad i) : ℝ) ≤
      weight i * Real.exp (-(theta * ((read i).card : ℝ)))) :
    ∃ x : (i : Fin n) → domain i, ∀ i ∈ tests, bad i x = false := by
  classical
  let P := independentTrials trials
  let neighbors (i : I) := tests.filter (fun j => ∃ k ∈ read i, k ∈ read j)
  let adj (i j : I) := decide (∃ k ∈ read i, k ∈ read j)
  let denom (i : I) := ∏ j ∈ neighbors i, (1 - weight j)
  let mass (i : I) := (P.mass (bad i) : ℝ)
  have hUpper (i : I) (hi : i ∈ tests) : weight i ≤ 1 / 2 := by
    obtain ⟨j, hj⟩ := hRead i hi
    have hMem : i ∈ tests.filter (fun t => j ∈ read t) := Finset.mem_filter.mpr ⟨hi, hj⟩
    have hTerm := Finset.single_le_sum (f := weight) (fun t ht => (hWeight t (Finset.mem_filter.mp ht).1).le) hMem
    linarith only [hTerm, hBudget j, hTheta]
  have hNeighborSum (i : I) (hi : i ∈ tests) :
      (∑ j ∈ neighbors i, weight j) < ((read i).card : ℝ) * (theta / 2) := by
    calc
      _ = ∑ j ∈ tests, if (∃ k ∈ read i, k ∈ read j) then weight j else 0 :=
        Finset.sum_filter (fun j => ∃ k ∈ read i, k ∈ read j) weight
      _ ≤ ∑ j ∈ tests, ∑ k ∈ read i, if k ∈ read j then weight j else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        have hNonneg (k : Fin n) (_ : k ∈ read i) : 0 ≤ (if k ∈ read j then weight j else 0) := by
          split
          · exact (hWeight j hj).le
          · exact le_rfl
        split
        · rename_i hOverlap
          obtain ⟨k, hk, hk'⟩ := hOverlap
          simpa only [if_pos hk'] using Finset.single_le_sum hNonneg hk
        · exact Finset.sum_nonneg hNonneg
      _ = ∑ k ∈ read i, ∑ j ∈ tests.filter (fun j => k ∈ read j), weight j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ < ∑ _ ∈ read i, theta / 2 :=
        Finset.sum_lt_sum_of_nonempty (hRead i hi) (fun k _ => hBudget k)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hDenom (i : I) (hi : i ∈ tests) : Real.exp (-(theta * ((read i).card : ℝ))) < denom i := by
    apply lt_of_lt_of_le _ (exp_neg_sum_le_avoidanceProduct (neighbors i) weight ?_)
    · apply Real.exp_lt_exp.mpr
      have h := hNeighborSum i hi
      linarith only [h]
    · intro j hj
      have hListed : j ∈ tests := (Finset.mem_filter.mp hj).1
      exact ⟨(hWeight j hListed).le, hUpper j hListed⟩
  have hDenomPos (i : I) (hi : i ∈ tests) : 0 < denom i := (Real.exp_pos _).trans (hDenom i hi)
  have hRatio (i : I) (hi : i ∈ tests) : mass i / denom i < weight i := by
    apply (div_lt_iff₀ (hDenomPos i hi)).mpr
    exact (hMass i hi).trans_lt (mul_lt_mul_of_pos_left (hDenom i hi) (hWeight i hi))
  have hExists (i : I) (hi : i ∈ tests) : ∃ q : Rat, mass i / denom i < (q : ℝ) ∧ (q : ℝ) < weight i :=
    exists_rat_btwn (hRatio i hi)
  let x (i : I) : Rat := if hi : i ∈ tests then Classical.choose (hExists i hi) else 1 / 2
  have hRat (i : I) (hi : i ∈ tests) :
      mass i / denom i < (x i : ℝ) ∧ (x i : ℝ) < weight i := by
    simp only [x, dif_pos hi]
    exact Classical.choose_spec (hExists i hi)
  have hX (i : I) (hi : i ∈ tests) : 0 < x i ∧ x i < 1 := by
    have hNonneg : 0 ≤ mass i := by
      dsimp only [mass]
      exact_mod_cast P.mass_nonneg (bad i)
    have hPos : 0 < (x i : ℝ) := (div_nonneg hNonneg (hDenomPos i hi).le).trans_lt (hRat i hi).1
    have hLt : (x i : ℝ) < 1 := by linarith only [(hRat i hi).2, hUpper i hi]
    exact ⟨by exact_mod_cast hPos, by exact_mod_cast hLt⟩
  let indices := tests.toList
  have hListed (i : I) : i ∈ indices ↔ i ∈ tests := Finset.mem_toList
  have hNodup : indices.Nodup := Finset.nodup_toList _
  have hFilter (i : I) : (indices.filter (adj i)).toFinset = neighbors i := by
    ext j
    simp [neighbors, adj, hListed]
  have hProduct (i : I) :
      denom i ≤ (avoidanceWeight x (indices.filter (adj i)) : ℝ) := by
    rw [cast_avoidanceWeight x _ (hNodup.filter _), hFilter]
    apply Finset.prod_le_prod
    · intro j hj
      have h := hUpper j (Finset.mem_filter.mp hj).1
      linarith
    · intro j hj
      exact sub_le_sub_left (hRat j (Finset.mem_filter.mp hj).1).2.le 1
  have hBound (i : I) (hi : i ∈ indices) : P.mass (bad i) ≤ x i * avoidanceWeight x (indices.filter (adj i)) := by
    have hit := (hListed i).mp hi
    have hReal : mass i ≤ (x i : ℝ) * (avoidanceWeight x (indices.filter (adj i)) : ℝ) := by
      have hFirst := ((div_lt_iff₀ (hDenomPos i hit)).mp (hRat i hit).1).le
      have hXpos : 0 ≤ (x i : ℝ) := by exact_mod_cast (hX i hit).1.le
      exact hFirst.trans (mul_le_mul_of_nonneg_left (hProduct i) hXpos)
    dsimp only [mass] at hReal
    exact_mod_cast hReal
  have hDeps : ∀ i ∈ indices, DependsOn (bad i) (fun j => j ∈ read i) :=
    fun i hi => hLocal i ((hListed i).mp hi)
  have hDisjoint : ∀ i ∈ indices, ∀ j ∈ indices, j ≠ i → adj i j = false →
      ∀ k, k ∈ read i → ¬k ∈ read j := by
    intro i _ j _ _ h k hki hkj
    have hOver : adj i j = true := decide_eq_true ⟨k, hki, hkj⟩
    rw [hOver] at h
    contradiction
  have hAvoid : 0 < P.avoidance bad indices := by
    apply P.lovasz_local_lemma_of_independent bad indices adj x hNodup
      (fun i hi => hX i ((hListed i).mp hi)) _ hBound
    intro i hi S _ hSub hiNot hNon
    exact occurrence_factors_of_local_dependencies trials bad indices adj (fun i j => j ∈ read i)
      hDeps hDisjoint i hi S hSub hiNot hNon
  obtain ⟨row, _, hRow⟩ := P.exists_of_mass_pos (avoids bad indices) hAvoid
  exact ⟨row.1, fun i hi => (avoids_eq_true bad indices row.1).mp hRow i ((hListed i).mpr hi)⟩

private theorem finite_pos_lower {J : Type v} (s : Finset J) (value : J → ℝ)
    (positive : ∀ j ∈ s, 0 < value j) : ∃ m : ℝ, 0 < m ∧ ∀ j ∈ s, m ≤ value j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert j s fresh ih =>
    obtain ⟨m, hm, hLower⟩ := ih (fun k hk => positive k (Finset.mem_insert_of_mem hk))
    refine ⟨min (value j) m, lt_min (positive j (Finset.mem_insert_self _ _)) hm, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hLower k h)

/-- Weighted avoidance allowing zero weights for events of probability zero. -/
theorem exists_avoiding_of_coordinate_weights
    (trials : (i : Fin n) → FiniteProbability (domain i)) (tests : Finset I)
    (read : I → Finset (Fin n)) (bad : I → ((i : Fin n) → domain i) → Bool) (weight : I → ℝ)
    (theta : ℝ) (hTheta : theta ≤ 1)
    (hRead : ∀ i ∈ tests, (read i).Nonempty)
    (hLocal : ∀ i ∈ tests, DependsOn (bad i) (fun j => j ∈ read i))
    (hWeight : ∀ i ∈ tests, 0 ≤ weight i)
    (hBudget : ∀ j : Fin n, ∑ i ∈ tests.filter (fun i => j ∈ read i), weight i < theta / 2)
    (hMass : ∀ i ∈ tests, ((independentTrials trials).mass (bad i) : ℝ) ≤
      weight i * Real.exp (-(theta * ((read i).card : ℝ)))) :
    ∃ x : (i : Fin n) → domain i, ∀ i ∈ tests, bad i x = false := by
  let slack (j : Fin n) := theta / 2 - ∑ i ∈ tests.filter (fun i => j ∈ read i), weight i
  obtain ⟨δ, hδ, hSlack⟩ := finite_pos_lower Finset.univ slack
    (fun j _ => sub_pos.mpr (hBudget j))
  let ε := δ / (2 * ((tests.card : ℝ) + 1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  let newWeight (i : I) := weight i + ε
  have hNew (j : Fin n) : (∑ i ∈ tests.filter (fun i => j ∈ read i), newWeight i) < theta / 2 := by
    let reads := tests.filter (fun i => j ∈ read i)
    have hCard : (reads.card : ℝ) ≤ (tests.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le tests (fun i => j ∈ read i)
    have hAllowance : (reads.card : ℝ) * ε ≤ δ / 2 := by
      calc
        _ ≤ ((tests.card : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith only [hCard]) hε.le
        _ = _ := by
          dsimp only [ε]
          field_simp [show (tests.card : ℝ) + 1 ≠ 0 by positivity]
    have hGap : δ ≤ theta / 2 - ∑ i ∈ reads, weight i := hSlack j (Finset.mem_univ j)
    change (∑ i ∈ reads, (weight i + ε)) < theta / 2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith only [hAllowance, hGap, hδ]
  apply exists_avoiding_of_positive_coordinate_weights trials tests read bad newWeight theta hTheta hRead hLocal
    (fun i hi => add_pos_of_nonneg_of_pos (hWeight i hi) hε) hNew
  intro i hi
  exact (hMass i hi).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (Real.exp_pos _).le)

end
end FiniteProbability
end WeakTotalColoring
