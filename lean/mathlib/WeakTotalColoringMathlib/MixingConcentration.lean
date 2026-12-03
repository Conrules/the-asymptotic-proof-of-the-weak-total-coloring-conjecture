import WeakTotalColoring.MixingPotentials
import WeakTotalColoringMathlib.FiniteProductConcentration
import WeakTotalColoringMathlib.WeightedChernoff

namespace WeakTotalColoring.MixingPotentials

open FiniteProbability RealFiniteProbability.BoundedDifferences

noncomputable section
open scoped Classical
universe u v

private theorem expectation_map_independentTrials {Ω : Type u} {n : ℕ}
    (draw : Fin n → FiniteProbability Bool) (value : Fin n → Bool → Ω) (f : (Fin n → Ω) → ℝ) :
    (independentTrials (fun i => (draw i).map (value i))).toReal.expectation f =
      (independentTrials draw).toReal.expectation (fun bits => f (fun i => value i (bits i))) := by
  induction n with
  | zero =>
    have h : (fun i : Fin 0 => value i ((fun j : Fin 0 => j.elim0) i)) =
        (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
    simp [independentTrials, h]
  | succ n ih =>
    rw [expectation_toReal_independentTrials_succ, expectation_toReal_independentTrials_succ,
      toReal_map, RealFiniteProbability.expectation_map]
    apply congrArg (draw 0).toReal.expectation
    funext bit
    rw [ih]
    apply congrArg (independentTrials (fun i : Fin n => draw i.succ)).toReal.expectation
    funext tail
    apply congrArg f
    funext i
    cases i using Fin.cases <;> rfl

private theorem expectation_independentLaw_sum (draw : ℕ → RealFiniteProbability ℚ) (n : ℕ) :
    (independentLaw draw n).expectation (fun vals => (vals.sum : ℝ)) =
      (∑ j ∈ Finset.range n, (draw j).expectation (fun x => (x : ℝ))) := by
  induction n with
  | zero => simp [independentLaw, RealFiniteProbability.evolve]
  | succ n ih =>
    unfold independentLaw
    rw [RealFiniteProbability.expectation_evolve_succ]
    change (independentLaw draw n).expectation (fun earlier =>
      ((draw n).map (fun x => earlier ++ [x])).expectation (fun vals => (vals.sum : ℝ))) = _
    simp only [RealFiniteProbability.expectation_map, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, Rat.cast_add, RealFiniteProbability.expectation_add, RealFiniteProbability.expectation_const]
    rw [ih, Finset.sum_range_succ]

open RealFiniteProbability in
private theorem expectation_centeredSumLaw_to_product {B : ℝ} (trials : ℕ → BoundedTrial ℚ B)
    (value : ∀ j (x : ℚ), (trials j).value x = (x : ℝ)) (n : ℕ) (f : ℝ → ℝ) :
    (independentLaw (fun j => (trials j).law) n).expectation
        (fun vals => f ((vals.sum : ℝ) - totalMean trials n)) =
      (centeredSumLaw trials n).expectation f := by
  induction n generalizing f with
  | zero => simp [independentLaw, centeredSumLaw, evolve, totalMean]
  | succ n ih =>
    unfold independentLaw centeredSumLaw
    rw [expectation_evolve_succ, expectation_evolve_succ]
    change (independentLaw (fun j => (trials j).law) n).expectation
        (fun earlier => ((trials n).law.map (fun x => earlier ++ [x])).expectation
          (fun vals => f ((vals.sum : ℝ) - totalMean trials (n + 1)))) =
      (centeredSumLaw trials n).expectation (fun s => (centeredSumStep trials n s).expectation f)
    rw [← ih]
    apply congrArg (independentLaw (fun j => (trials j).law) n).expectation
    funext earlier
    simp only [centeredSumStep, RealFiniteProbability.expectation_map]
    apply congrArg (trials n).law.expectation
    funext x
    congr 1
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, Rat.cast_add,
      totalMean, BoundedTrial.centered, value]
    ring

open RealFiniteProbability in
private theorem totalMean_eq_sum {B : ℝ} (trials : ℕ → BoundedTrial ℚ B)
    (value : ∀ j (x : ℚ), (trials j).value x = (x : ℝ)) (n : ℕ) :
    totalMean trials n = ∑ j ∈ Finset.range n, (trials j).law.expectation (fun x : ℚ => (x : ℝ)) := by
  induction n with
  | zero => simp [totalMean]
  | succ n ih =>
    simp only [totalMean, ih, Finset.sum_range_succ, BoundedTrial.mean]
    rw [show (trials n).value = fun x : ℚ => (x : ℝ) from funext (value n)]

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))
variable (weights : V → ℚ) (future : Fin (D + 1) → ℚ)

private abbrev dimension (G : Graph V) (D : ℕ) := (D + 1) * G.vertices.length

private def termAt (j : ℕ) (bit : Bool) : ℚ :=
  if h : j < dimension G D then pathContribution old regular partner weights future ⟨j, h⟩ bit else 0

private def drawPath (j : ℕ) : FiniteProbability ℚ :=
  RandomCut.fairBit.map (fun bit => termAt old regular partner weights future j bit)

private def pathTrial (involutive : ∀ c, partner (partner c) = c) (wMax : ℚ)
    (hwMax : 0 ≤ wMax) (hw : ∀ x, 0 ≤ weights x ∧ weights x ≤ wMax)
    (hf : ∀ c, 0 ≤ future c ∧ future c ≤ 1) (j : ℕ) :
    RealFiniteProbability.BoundedTrial ℚ (2 * (wMax : ℝ)) where
  law := (drawPath old regular partner weights future j).toReal
  value x := x
  bounded := by
    rw [almostSure_toReal]
    apply almostSure_map
    intro row _ _
    dsimp [termAt]
    split
    · have h := pathContribution_bounded old regular partner weights future involutive wMax hwMax
        hw hf ⟨j, ‹j < dimension G D›⟩ row.1
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · have hwMax' : (0 : ℝ) ≤ (wMax : ℝ) := by exact_mod_cast hwMax
      simpa using hwMax'

/-- The indexed coin product and the independent contribution sum are exactly
the same distribution after subtracting the deterministic part and mean. -/
private theorem expectation_weighted_difference
    (involutive : ∀ c, partner (partner c) = c) (wMax : ℚ)
    (hwMax : 0 ≤ wMax) (hw : ∀ x, 0 ≤ weights x ∧ weights x ≤ wMax)
    (hf : ∀ c, 0 ≤ future c ∧ future c ≤ 1) (f : ℝ → ℝ) :
    (KempeRound.law G (D + 1)).toReal.expectation
        (fun bits => f ((potential regular weights future
          (KempeRound.recolor old partner involutive bits) : ℝ) -
            (potential regular weights (average future partner) old : ℝ))) =
      (RealFiniteProbability.centeredSumLaw
        (pathTrial old regular partner weights future involutive wMax hwMax hw hf)
        (dimension G D)).expectation f ∧
      RealFiniteProbability.totalMean
        (pathTrial old regular partner weights future involutive wMax hwMax hw hf) (dimension G D) =
          (potential regular weights (average future partner) old : ℝ) -
            (deterministicPart old regular partner weights future : ℝ) := by
  let n := dimension G D
  let value := termAt old regular partner weights future
  let draw := drawPath old regular partner weights future
  let trial := pathTrial old regular partner weights future involutive wMax hwMax hw hf
  let base := (deterministicPart old regular partner weights future : ℝ)
  let mean := (potential regular weights (average future partner) old : ℝ)
  let result := fun bits => (potential regular weights future
    (KempeRound.recolor old partner involutive bits) : ℝ)
  have pathEq (bits : Fin n → Bool) :
      result bits = base + (((List.ofFn (fun i : Fin n => value i.1 (bits i))).sum : ℚ) : ℝ) := by
    simp only [result, base, potential_recolor_eq_ofFn old regular partner weights future involutive, Rat.cast_add]
    congr 1
    simp [value, termAt, n]
  have product (f : List ℚ → ℝ) :
      (KempeRound.law G (D + 1)).toReal.expectation
        (fun bits => f (List.ofFn (fun i : Fin n => value i.1 (bits i)))) =
      (independentLaw (fun j => (draw j).toReal) n).expectation f := by
    rw [← expectation_toReal_independentTrials_ofFn]
    exact (expectation_map_independentTrials (fun _ => RandomCut.fairBit)
      (fun i : Fin n => value i.1) (fun terms => f (List.ofFn terms))).symm
  have meanEq : RealFiniteProbability.totalMean trial n = mean - base := by
    have hmean : (KempeRound.law G (D + 1)).toReal.expectation result = mean := by
      simpa only [result, mean, expectation_toReal] using congrArg (fun r : ℚ => (r : ℝ))
        (expectation_potential_recolor old regular partner weights future involutive)
    rw [show result = fun bits => base + (((List.ofFn
      (fun i : Fin n => value i.1 (bits i))).sum : ℚ) : ℝ) from funext pathEq,
      RealFiniteProbability.expectation_add, RealFiniteProbability.expectation_const] at hmean
    rw [product (fun xs => (xs.sum : ℝ)), expectation_independentLaw_sum] at hmean
    rw [totalMean_eq_sum trial (fun _ _ => rfl)]
    change ∑ j ∈ Finset.range n, (draw j).toReal.expectation (fun x : ℚ => (x : ℝ)) = mean - base
    linarith
  refine ⟨?_, meanEq⟩
  rw [← expectation_centeredSumLaw_to_product trial (fun _ _ => rfl)]
  change (KempeRound.law G (D + 1)).toReal.expectation (fun bits => f (result bits - mean)) =
    (independentLaw (fun j => (draw j).toReal) n).expectation
      (fun vals => f ((vals.sum : ℝ) - RealFiniteProbability.totalMean trial n))
  rw [meanEq, ← product]
  apply congrArg (KempeRound.law G (D + 1)).toReal.expectation
  funext bits
  rw [pathEq]
  congr 1
  ring

/-- Weighted Chernoff for the actual independently sampled Kempe round. -/
theorem weighted_potential_tail (involutive : ∀ c, partner (partner c) = c) (wMax : ℚ)
    (hwMax : 0 < wMax) (hw : ∀ x, 0 ≤ weights x ∧ weights x ≤ wMax)
    (hf : ∀ c, 0 ≤ future c ∧ future c ≤ 1) {z : ℝ} (hz : 0 < z) :
    let μ := (potential regular weights (average future partner) old : ℝ)
    (KempeRound.law G (D + 1)).toReal.mass
      (fun bits => z ≤ |(potential regular weights future (KempeRound.recolor old partner involutive bits) : ℝ) - μ|) ≤
      2 * Real.exp (-(z ^ 2) / (4 * (wMax : ℝ) * (μ + z))) := by
  let μ := (potential regular weights (average future partner) old : ℝ)
  let n := dimension G D
  let B := 2 * (wMax : ℝ)
  let trials := pathTrial old regular partner weights future involutive wMax hwMax.le hw hf
  let Q := RealFiniteProbability.centeredSumLaw trials n
  change _ ≤ 2 * Real.exp (-(z ^ 2) / (4 * (wMax : ℝ) * (μ + z)))
  obtain ⟨hLaw, hMean⟩ := expectation_weighted_difference old regular partner weights future involutive wMax
    hwMax.le hw hf (fun s => if z ≤ |s| then 1 else 0)
  change (KempeRound.law G (D + 1)).toReal.mass
      (fun bits => z ≤ |(potential regular weights future (KempeRound.recolor old partner involutive bits) : ℝ) - μ|) =
    Q.mass (fun s => z ≤ |s|) at hLaw
  rw [hLaw]
  have hB : 0 < B := mul_pos (by norm_num) (by exact_mod_cast hwMax)
  have hMean_le : RealFiniteProbability.totalMean trials n ≤ μ := by
    change RealFiniteProbability.totalMean trials n = μ -
      (deterministicPart old regular partner weights future : ℝ) at hMean
    rw [hMean]
    have hbase := deterministicPart_nonneg old regular partner weights future
      (fun x => (hw x).1) (fun c => (hf c).1)
    exact sub_le_self _ (by exact_mod_cast hbase)
  have hMean_nonneg := RealFiniteProbability.totalMean_nonneg trials n
  obtain hZero | hPos := hMean_nonneg.eq_or_lt
  · have zero := RealFiniteProbability.centeredSumLaw_zero_of_totalMean_zero trials n hZero.symm
    have noEvent : Q.mass (fun s => z ≤ |s|) = 0 := by
      unfold RealFiniteProbability.mass
      rw [← Q.expectation_const 0]
      apply Q.expectation_congr_of_almostSure
      exact zero.mono (fun s hs => by simp [hs, not_le_of_gt hz])
    rw [noEvent]
    positivity
  · have tail := RealFiniteProbability.finite_weighted_chernoff trials n hB hPos hz
    refine tail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have denPos : 0 < 2 * (B * RealFiniteProbability.totalMean trials n + B * z) := by positivity
    have denLe : 2 * (B * RealFiniteProbability.totalMean trials n + B * z) ≤ 4 * (wMax : ℝ) * (μ + z) := by
      have scaled := mul_le_mul_of_nonneg_left hMean_le hB.le
      dsimp [B] at scaled ⊢
      linarith only [scaled]
    simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg z) denPos denLe)

/-- The manuscript's inverse-power tail for one weighted test, with the
logarithmic factor supplied by a rational exponential certificate. -/
theorem exceeds_mass_le_inversePow (involutive : ∀ c, partner (partner c) = c)
    (wMax δ logScale : ℚ) (hwMax : 0 < wMax) (hδ : 0 < δ) (hδUpper : δ ≤ 1)
    (hw : ∀ x, 0 ≤ weights x ∧ weights x ≤ wMax) (hf : ∀ c, 0 ≤ future c ∧ future c ≤ 1)
    (size : ℕ) (hSize : 2 ≤ size) (hExp : (size : ℝ) ≤ Real.exp (logScale : ℝ)) :
    let μ := potential regular weights (average future partner) old
    (KempeRound.law G (D + 1)).mass (exceeds old regular partner weights future involutive
      ((1 + δ) * μ + 1000 * wMax * logScale / δ)) ≤ 1 / (size : ℚ) ^ (50 : ℕ) := by
  let μQ := potential regular weights (average future partner) old
  let μ := (μQ : ℝ)
  let r := (δ : ℝ)
  let w := (wMax : ℝ)
  let s := (logScale : ℝ)
  let z := r * μ + 1000 * w * s / r
  let P := KempeRound.law G (D + 1)
  let bound := (1 + δ) * μQ + 1000 * wMax * logScale / δ
  let event := exceeds old regular partner weights future involutive bound
  change P.mass event ≤ 1 / (size : ℚ) ^ (50 : ℕ)
  have hμQ : 0 ≤ μQ := potential_nonneg regular weights (average future partner) old
    (fun x => (hw x).1) (fun c => (average_unit partner future hf c).1)
  have hμ : 0 ≤ μ := Rat.cast_nonneg.mpr hμQ
  have hr : 0 < r := Rat.cast_pos.mpr hδ
  have hrUpper : r ≤ 1 := by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hδUpper
  have hwR : 0 < w := Rat.cast_pos.mpr hwMax
  have hSizeR : (2 : ℝ) ≤ (size : ℝ) := by exact_mod_cast hSize
  have hSizePos : (0 : ℝ) < (size : ℝ) := by linarith
  have hs : 0 < s := by
    by_contra! h
    have impossible := hExp.trans (Real.exp_le_exp.mpr h)
    rw [Real.exp_zero] at impossible
    linarith
  have hterm : 0 < 1000 * w * s / r := by positivity
  have hz : 0 < z := add_pos_of_nonneg_of_pos (mul_nonneg hr.le hμ) hterm
  have hLinear : r * μ ≤ z := le_add_of_nonneg_right hterm.le
  have hReserve : 1000 * w * s ≤ r * z := by
    have hcancel : r * (1000 * w * s / r) = 1000 * w * s := by field_simp [ne_of_gt hr]
    dsimp only [z]
    rw [mul_add, hcancel]
    linarith only [mul_nonneg hr.le (mul_nonneg hr.le hμ)]
  have hzSquareMean : 1000 * w * s * μ ≤ z ^ 2 := by
    have a := mul_le_mul_of_nonneg_right hReserve hμ
    have b := mul_le_mul_of_nonneg_left hLinear hz.le
    nlinarith only [a, b]
  have hzSquareZ : 1000 * w * s * z ≤ z ^ 2 := by
    have r_le := mul_le_mul_of_nonneg_right hrUpper hz.le
    have h := hReserve.trans (by simpa only [one_mul] using r_le)
    nlinarith only [mul_le_mul_of_nonneg_right h hz.le]
  have denPos : 0 < 4 * w * (μ + z) := by positivity
  have exponent : 51 * s ≤ z ^ 2 / (4 * w * (μ + z)) := by
    apply (le_div_iff₀ denPos).mpr
    nlinarith only [hzSquareMean, hzSquareZ, mul_nonneg (mul_nonneg hwR.le hs.le) (add_nonneg hμ hz.le)]
  have boundCast : (bound : ℝ) = μ + z := by
    simp only [bound, z, μ, r, w, s, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  have expFactor (j : ℕ) : Real.exp (-((j : ℝ) * s)) = (Real.exp s ^ j)⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul]
  have expLast : 2 * Real.exp (-(51 * s)) ≤ 1 / (size : ℝ) ^ (50 : ℕ) := by
    rw [show (51 : ℝ) = ((51 : ℕ) : ℝ) by norm_num, expFactor, ← one_div]
    rw [mul_one_div]
    calc
      _ ≤ 2 / (size : ℝ) ^ (51 : ℕ) :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hSizePos _)
          (pow_le_pow_left₀ hSizePos.le hExp _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hSizeR (show 0 ≤ (size : ℝ) ^ (50 : ℕ) by positivity)
        have hd : 0 < (size : ℝ) ^ (50 : ℕ) := by positivity
        rw [div_le_div_iff₀ (pow_pos hSizePos _) hd, one_mul, pow_succ (size : ℝ) 50]
        simpa only [mul_comm ((size : ℝ) ^ (50 : ℕ)) (2 : ℝ)] using h
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, ← mass_toReal]
  calc
    _ ≤ P.toReal.mass (fun bits =>
      z ≤ |(potential regular weights future (KempeRound.recolor old partner involutive bits) : ℝ) - μ|) := by
        apply P.toReal.mass_mono_of_almostSure
        intro row _ _ bad
        have hq : bound < potential regular weights future (KempeRound.recolor old partner involutive row.1) :=
          of_decide_eq_true bad
        have hr' : (bound : ℝ) < (potential regular weights future
          (KempeRound.recolor old partner involutive row.1) : ℝ) := by exact_mod_cast hq
        rw [boundCast] at hr'
        exact (by linarith : z ≤ (potential regular weights future
          (KempeRound.recolor old partner involutive row.1) : ℝ) - μ).trans (le_abs_self _)
    _ ≤ 2 * Real.exp (-(z ^ 2) / (4 * w * (μ + z))) :=
      weighted_potential_tail old regular partner weights future involutive wMax hwMax hw hf hz
    _ ≤ 2 * Real.exp (-(51 * s)) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg exponent)) (by norm_num)
    _ ≤ _ := expLast

/-- A concrete rational logarithmic scale with a verifiable exponential certificate. -/
def logarithmicReserve (size : ℕ) : ℚ := (size.log2 + 1 : ℕ)

theorem logarithmicReserve_exponential (size : ℕ) (positive : 0 < size) :
    (size : ℝ) ≤ Real.exp (logarithmicReserve size : ℝ) := by
  simp only [logarithmicReserve, Rat.cast_natCast]
  rw [show ((size.log2 + 1 : ℕ) : ℝ) = ((size.log2 + 1 : ℕ) : ℝ) * 1 by simp,
    Real.exp_nat_mul]
  have powLarge : size < 2 ^ (size.log2 + 1) :=
    (Nat.log2_lt (Nat.ne_of_gt positive)).mp (Nat.lt_succ_self _)
  have hcast : (size : ℝ) ≤ (2 : ℝ) ^ (size.log2 + 1) := by exact_mod_cast powLarge.le
  exact hcast.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _)

/-- Realize all weighted tests across a fixed shift schedule using the
quantitative one-round tail and the finite local lemma. -/
theorem exists_schedule_for_weighted_tests_inversePow {Test : Type v} [DecidableEq Test]
    (shifts : List (Fin (D + 1))) (tests : List Test)
    (weight : Test → V → ℚ) (target : Test → Fin (D + 1) → ℚ)
    (unit : ∀ i ∈ tests, ∀ c, 0 ≤ target i c ∧ target i c ≤ 1)
    (wMax : Test → ℚ) (capPositive : ∀ i ∈ tests, 0 < wMax i)
    (weightBound : ∀ i ∈ tests, ∀ x, 0 ≤ weight i x ∧ weight i x ≤ wMax i)
    (δ : ℚ) (hδ : 0 < δ) (hδUpper : δ ≤ 1) (size : ℕ) (hSize : 2 ≤ size)
    (siteCap testCap : ℕ) (nodup : tests.Nodup)
    (sites : ∀ i ∈ tests, (G.vertices.filter (fun x => decide (weight i x ≠ 0))).length ≤ siteCap)
    (uses : ∀ x, (tests.filter (fun j => decide (weight j x ≠ 0))).length ≤ testCap)
    (small : 4 * (1 / (size : ℚ) ^ (50 : ℕ)) * (((siteCap * (2 * testCap) : ℕ) : ℚ) + 1) ≤ 1) :
    ∃ assignments : List (Fin (D + 1) × (Coin G D → Bool)), assignments.map Prod.fst = shifts ∧
      ∀ i ∈ tests, potential regular (weight i) (target i) (executeRounds old assignments) ≤
        repeatedBound (1 + δ) (1000 * wMax i * logarithmicReserve size / δ)
          (potential regular (weight i) (MixingSchedule.applySchedule shifts target i) old) shifts.length := by
  refine exists_schedule_for_weighted_tests old regular shifts tests weight target unit (1 + δ)
    (by positivity) (fun i => 1000 * wMax i * logarithmicReserve size / δ) _ siteCap testCap nodup
    sites uses small ?_
  intro coloring shift i hi f hFuture
  exact exceeds_mass_le_inversePow coloring regular (ModularPairing.partner shift) (weight i) f
    (ModularPairing.partner_involution shift) (wMax i) δ (logarithmicReserve size)
    (capPositive i hi) hδ hδUpper (weightBound i hi) hFuture size hSize
    (logarithmicReserve_exponential size (by omega))

/-- Simultaneously balance weighted palette-group tests on the verified
near-uniform schedule of `MixingSchedule.requiredRounds` rounds. -/
theorem exists_balanced_weighted_groups {Test : Type v} [DecidableEq Test]
    (old : EdgeColoring G (Fin (D + 1)))
    (tests : List Test) (weight : Test → V → ℚ) (colors : Test → List (Fin (D + 1)))
    (colorsNodup : ∀ i, (colors i).Nodup)
    (wMax : Test → ℚ) (capPositive : ∀ i ∈ tests, 0 < wMax i)
    (weightBound : ∀ i ∈ tests, ∀ x, 0 ≤ weight i x ∧ weight i x ≤ wMax i)
    (δ : ℚ) (hδ : 0 < δ) (hδUpper : δ ≤ 1) (size : ℕ) (hSize : 2 ≤ size)
    (siteCap testCap : ℕ) (nodup : tests.Nodup)
    (sites : ∀ i ∈ tests, (G.vertices.filter (fun x => decide (weight i x ≠ 0))).length ≤ siteCap)
    (uses : ∀ x, (tests.filter (fun j => decide (weight j x ≠ 0))).length ≤ testCap)
    (small : 4 * (1 / (size : ℚ) ^ (50 : ℕ)) * (((siteCap * (2 * testCap) : ℕ) : ℚ) + 1) ≤ 1) :
    ∃ coloring : EdgeColoring G (Fin (D + 1)), ∀ i ∈ tests,
      potential regular (weight i) (groupIndicator colors i) coloring ≤
        repeatedBound (1 + δ) (1000 * wMax i * logarithmicReserve size / δ)
          (weightMass G (weight i) * (((colors i).length : ℚ) *
            (1 / ((D + 1 : ℕ) : ℚ) + 1 / ((D + 1 : ℕ) : ℚ) ^ (3 : ℕ))))
          (MixingSchedule.requiredRounds (D + 1)) := by
  obtain ⟨shifts, rounds, transition⟩ :=
    MixingSchedule.exists_requiredRounds_transition_schedule (q := D + 1) (by omega)
  obtain ⟨assignments, _, balances⟩ := exists_schedule_for_weighted_tests_inversePow old regular shifts tests
    weight (groupIndicator colors) (fun i _ => groupIndicator_unit colors i) wMax capPositive weightBound
    δ hδ hδUpper size hSize siteCap testCap nodup sites uses small
  refine ⟨executeRounds old assignments, fun i hi => (balances i hi).trans ?_⟩
  rw [rounds]
  refine repeatedBound_mono _ _ (by positivity) (initial_group_potential_le old regular shifts colors colorsNodup i
    (weight i) (fun x => (weightBound i hi x).1) _ ?_) _
  intro col row
  let x := MixingSchedule.transition shifts col row - 1 / ((D + 1 : ℕ) : ℚ)
  have hTransition : x.abs ≤ 1 / ((D + 1 : ℕ) : ℚ) ^ (3 : ℕ) := transition col row
  have hle : x ≤ x.abs := by
    by_cases h : 0 ≤ x
    · rw [Rat.abs_of_nonneg h]
    · exact (le_of_lt (lt_of_not_ge h)).trans Rat.abs_nonneg
  have hSub := hle.trans hTransition
  dsimp only [x] at hSub
  linarith only [hSub]

end
end WeakTotalColoring.MixingPotentials
