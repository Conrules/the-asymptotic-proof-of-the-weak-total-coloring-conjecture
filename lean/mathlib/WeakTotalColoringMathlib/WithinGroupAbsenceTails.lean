import WeakTotalColoringMathlib.BernoulliBoundedDifferences
import WeakTotalColoringMathlib.DegreeScales
import WeakTotalColoringMathlib.KempeAbsenceConcentration
import WeakTotalColoringMathlib.WithinGroupScales

namespace WeakTotalColoring.KempeAbsence

open OldColoringBasic DyadicLayers
open scoped Classical BigOperators

noncomputable section

universe u
variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

def tolerance (D : Nat) : ℝ := (D : ℝ) / 10 ^ 8

def exceeds (future : Fin (D + 1) → Fin (D + 1) → ℝ) (v : V)
    (bits : MixingPotentials.Coin G D → Bool) : Bool :=
  decide (potential (G := G) (fun c => KempeOccupancy.preceding old regular partner (future c)) v + tolerance D <
    statistic old regular partner future v bits)

theorem exceeds_depends (future : Fin (D + 1) → Fin (D + 1) → ℝ) (v : V) :
    FiniteProbability.DependsOn (exceeds old regular partner future v) (fun i => i ∈ reads old regular partner v) := by
  intro a b agree
  unfold exceeds
  rw [statistic_depends old regular partner future v a b agree]

private theorem statistic_expectation_le (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → Fin (D + 1) → ℝ) (range : ∀ c b, future c b ≤ 1) (v : V) :
    (KempeRound.law G (D + 1)).toReal.expectation (statistic old regular partner future v) ≤
      potential (G := G) (fun c => KempeOccupancy.preceding old regular partner (future c)) v := by
  change (KempeRound.law G (D + 1)).toReal.expectation (fun bits => statistic old regular partner future v bits) ≤ _
  simpa only [statistic, KempeRound.recolor_missingColor, KempeRound.applyColor,
    KempeOccupancy.trialValue, KempeDeactivation.key, KempeDeactivation.missing] using
      expectation_after_le_before old regular partner involutive future range v

theorem not_exceeds_if_no_reads (future : Fin (D + 1) → Fin (D + 1) → ℝ) (v : V)
    (involutive : ∀ c, partner (partner c) = c) (range : ∀ c b, future c b ≤ 1)
    (none : ¬ (reads old regular partner v).Nonempty) (bits : MixingPotentials.Coin G D → Bool) :
    exceeds old regular partner future v bits = false := by
  have equal (b : MixingPotentials.Coin G D → Bool) :
      statistic old regular partner future v b = statistic old regular partner future v bits :=
    statistic_depends old regular partner future v b bits (fun i hi => (none ⟨i, hi⟩).elim)
  have before := statistic_expectation_le old regular partner involutive future range v
  rw [funext equal, RealFiniteProbability.expectation_const] at before
  unfold exceeds
  have t0 : 0 ≤ tolerance D := by unfold tolerance; positivity
  exact decide_eq_false (by linarith)

theorem exceeds_mass_le_exp (positive : 0 < D) (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → Fin (D + 1) → ℝ) (range : ∀ c b, 0 ≤ future c b ∧ future c b ≤ 1)
    (simplex : ∀ b, (∑ c, future c b) ≤ 1) (v : V) :
    ((KempeRound.law G (D + 1)).mass (exceeds old regular partner future v) : ℝ) ≤
      Real.exp (-((D : ℝ) / 10 ^ 18)) := by
  let f := statistic old regular partner future v
  let row := reads old regular partner v
  let c (i : MixingPotentials.Coin G D) : ℝ := if i ∈ row then 4 else 0
  let law := KempeRound.law G (D + 1)
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr positive
  have osc (i : MixingPotentials.Coin G D) (a b : MixingPotentials.Coin G D → Bool)
      (same : ∀ j ≠ i, a j = b j) : f a ≤ f b + c i := by
    by_cases inside : i ∈ row
    · have h := (le_abs_self (f a - f b)).trans
        (statistic_oscillation old regular partner involutive future range simplex v i a b same)
      simp only [c, if_pos inside]
      linarith only [h]
    · have eq := statistic_depends old regular partner future v a b
        (fun j hj => same j (fun he => inside (he ▸ hj)))
      simp only [c, inside, if_false, add_zero, f, eq, le_rfl]
  have variance : (∑ i : MixingPotentials.Coin G D, (((1 : ℚ) / 2 : ℚ) : ℝ) * c i ^ 2) ≤ 8 * D := by
    have per (i : MixingPotentials.Coin G D) : (((1 : ℚ) / 2 : ℚ) : ℝ) * c i ^ 2 =
        if i ∈ row then 8 else 0 := by
      by_cases inside : i ∈ row <;> norm_num [c, inside]
    simp only [per, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (reads_card_le old regular partner v)) (by norm_num : (0 : ℝ) ≤ 8)
    simpa only [mul_comm (8 : ℝ), row] using h
  have normUpper : ∀ i, c i ≤ 4 := fun i => by dsimp [c]; split <;> norm_num
  have bound := FiniteProbability.finite_bernoulli_bernstein (fun _ : MixingPotentials.Coin G D => 1 / 2) c
    (fun _ => by norm_num) (fun _ => by norm_num) f osc 4 (8 * D) (tolerance D) (by norm_num) normUpper
    (by positivity) variance (by unfold tolerance; positivity)
  change law.toReal.mass (fun x => tolerance D ≤ f x - law.toReal.expectation f) ≤ _ at bound
  have mean : law.toReal.expectation f ≤
      potential (G := G) (fun c => KempeOccupancy.preceding old regular partner (future c)) v := by
    exact statistic_expectation_le old regular partner involutive future (fun c b => (range c b).2) v
  have tail : law.toReal.mass (fun bits => exceeds old regular partner future v bits = true) ≤
      law.toReal.mass (fun bits => tolerance D ≤ f bits - law.toReal.expectation f) :=
    law.toReal.mass_mono_of_almostSure fun row _ _ event => by
      have h := of_decide_eq_true event
      change _ + tolerance D < f row.1 at h
      linarith
  rw [FiniteProbability.mass_toReal] at tail
  refine (tail.trans bound).trans (Real.exp_le_exp.mpr ?_)
  have denom : 0 < (2 : ℝ) * (8 * D + 4 * tolerance D) := by unfold tolerance; positivity
  apply (div_le_iff₀ denom).mpr
  unfold tolerance
  nlinarith only [sq_nonneg (D : ℝ)]

/-- The absence event is small enough for the auxiliary event budget
in the simultaneous weighted-difference argument. -/
theorem exceeds_mass_auxiliary (positive : 0 < D) (involutive : ∀ c, partner (partner c) = c)
    (future : Fin (D + 1) → Fin (D + 1) → ℝ) (range : ∀ c b, 0 ≤ future c b ∧ future c b ≤ 1)
    (simplex : ∀ b, (∑ c, future c b) ≤ 1) (j : Nat)
    (rate : (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ (D : ℝ) / (2 * 10 ^ 18)) (v : V) :
    ((KempeRound.law G (D + 1)).mass (exceeds old regular partner future v) : ℝ) ≤
      (1 / (D : ℝ) ^ 12) * Real.exp (-((roundWidth j) ^ 2 * (reads old regular partner v).card)) := by
  have width := roundWidth_le_base j
  have beta : (roundWidth j) ^ 2 ≤ 1 / (2 * 10 ^ 18 : ℝ) := by
    calc
      _ ≤ (dyadic 75) ^ 2 := pow_le_pow_left₀ (roundWidth_pos j).le width _
      _ ≤ _ := by norm_num [dyadic]
  have count : ((reads old regular partner v).card : ℝ) ≤ D := Nat.cast_le.mpr (reads_card_le old regular partner v)
  have sub : (roundWidth j) ^ 2 * (reads old regular partner v).card ≤ (D : ℝ) / (2 * 10 ^ 18) := by
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul beta count (by positivity) (by positivity)
  calc
    _ ≤ Real.exp (-((D : ℝ) / 10 ^ 18)) := exceeds_mass_le_exp old regular partner positive involutive future range simplex v
    _ ≤ Real.exp (-((D : ℝ) / (2 * 10 ^ 18))) *
          Real.exp (-((roundWidth j) ^ 2 * (reads old regular partner v).card)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_neg_le_inverse_power_of_degree positive 12 rate) (Real.exp_nonneg _)

end

end WeakTotalColoring.KempeAbsence
