import WeakTotalColoringMathlib.VirtualPriorityEstimates
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators
noncomputable section

/-- A palette of size (D/2) up to an additive error has reciprocal
(2/D) up to the corresponding explicit second-order scale. -/
theorem reciprocal_palette_bounds {D E a : ℝ} (degree : 0 < D) (small : E ≤ D / 4)
    (size : |a - D / 2| ≤ E) :
    0 < a ∧ 1 / a ≤ 4 / D ∧ |1 / a - 2 / D| ≤ 8 * E / D ^ 2 := by
  have bounds := abs_le.mp size
  have lower : D / 4 ≤ a := by linarith
  have apos : 0 < a := lt_of_lt_of_le (by positivity) lower
  have reciprocal : 1 / a ≤ 4 / D := by
    calc
      _ ≤ 1 / (D / 4) := div_le_div_of_nonneg_left zero_le_one (by positivity) lower
      _ = _ := by ring
  refine ⟨apos, reciprocal, ?_⟩
  have rearrange : 1 / a - 2 / D = -2 * (a - D / 2) / (a * D) := by
    field_simp [apos.ne', degree.ne']; ring
  rw [rearrange, abs_div, abs_mul, abs_of_nonneg (mul_nonneg apos.le degree.le)]
  simp only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have e0 : 0 ≤ E := (abs_nonneg _).trans size
  calc
    _ ≤ (2 * E) / (a * D) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (2 * E) / ((D / 4) * D) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right lower degree.le)
    _ = _ := by ring

private theorem priority_ratio_bound {D E a t u M : ℝ}
    (degree : 0 < D) (resolution : 0 < M) (slack : E ≤ D / 4)
    (size : |a - D / 2| ≤ E) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (le : t ≤ u) (up : u - t ≤ 1 / M) :
    |u / a - 2 * t / D| ≤ 4 / (D * M) + 8 * E / D ^ 2 := by
  obtain ⟨a0, invA, error⟩ := reciprocal_palette_bounds degree slack size
  have decompose : u / a - 2 * t / D = (u - t) * (1 / a) + t * (1 / a - 2 / D) := by ring
  rw [decompose]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr le) (by positivity))]
    calc
      _ ≤ (1 / M) * (4 / D) := mul_le_mul up invA (by positivity) (by positivity)
      _ = _ := by ring
  · rw [abs_mul, abs_of_nonneg t0]
    simpa only [one_mul] using mul_le_mul t1 error (abs_nonneg _) zero_le_one

/-- If the two request families together have (D+O(E)) requests,
the exact finite product of no-blocker probabilities is close to the
limiting factor at the nominated time. -/
theorem finite_blocker_product_error {I : Type*} (sites : Finset I) (requests palette time : I → ℝ)
    {D E M t : ℝ} (largeDegree : 8 ≤ D) (resolution : 0 < M)
    (e0 : 0 ≤ E) (slack : E ≤ D / 4) (time0 : 0 ≤ t) (time1 : t ≤ 1)
    (request0 : ∀ i ∈ sites, 0 ≤ requests i) (request2 : ∀ i ∈ sites, requests i ≤ 2)
    (paletteSize : ∀ i ∈ sites, |palette i - D / 2| ≤ E)
    (timeLower : ∀ i ∈ sites, t ≤ time i) (timeUpper : ∀ i ∈ sites, time i ≤ 1)
    (timeError : ∀ i ∈ sites, time i - t ≤ 1 / M)
    (total : (∑ i ∈ sites, requests i) ≤ 2 * D)
    (totalError : |(∑ i ∈ sites, requests i) - D| ≤ 2 * E + 1) :
    |(∏ i ∈ sites, (1 - requests i / palette i * time i)) - Real.exp (-(2 * t))| ≤
      20 * E / D + 66 / D + 8 / M := by
  have degree : 0 < D := by linarith
  let p := fun i => requests i / palette i * time i
  let r := ∑ i ∈ sites, requests i
  let ideal := fun i => requests i * (2 * t / D)
  have p0 (i) (hi : i ∈ sites) : 0 ≤ p i := by
    have h := reciprocal_palette_bounds degree slack (paletteSize i hi)
    exact mul_nonneg (div_nonneg (request0 i hi) h.1.le) (time0.trans (timeLower i hi))
  have pBound (i) (hi : i ∈ sites) : p i ≤ requests i * (4 / D) := by
    have h := reciprocal_palette_bounds degree slack (paletteSize i hi)
    dsimp [p]
    calc
      _ ≤ (requests i / palette i) * 1 :=
        mul_le_mul_of_nonneg_left (timeUpper i hi) (div_nonneg (request0 i hi) h.1.le)
      _ = requests i * (1 / palette i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.2.1 (request0 i hi)
  have maxP (i) (hi : i ∈ sites) : p i ≤ 8 / D := by
    calc
      _ ≤ requests i * (4 / D) := pBound i hi
      _ ≤ 2 * (4 / D) := mul_le_mul_of_nonneg_right (request2 i hi) (by positivity)
      _ = _ := by ring
  have p1 (i) (hi : i ∈ sites) : p i ≤ 1 :=
    (maxP i hi).trans ((div_le_iff₀ degree).mpr (by simpa using largeDegree))
  have sumBound : (∑ i ∈ sites, p i) ≤ 8 := by
    calc
      _ ≤ ∑ i ∈ sites, requests i * (4 / D) := Finset.sum_le_sum pBound
      _ = r * (4 / D) := by rw [Finset.sum_mul]
      _ ≤ (2 * D) * (4 / D) := mul_le_mul_of_nonneg_right total (by positivity)
      _ = _ := by field_simp; norm_num
  have squares : (∑ i ∈ sites, p i ^ 2) ≤ 64 / D := by
    calc
      _ ≤ ∑ i ∈ sites, (8 / D) * p i := Finset.sum_le_sum (fun i hi => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (maxP i hi) (p0 i hi))
      _ = (8 / D) * (∑ i ∈ sites, p i) := by rw [Finset.mul_sum]
      _ ≤ (8 / D) * 8 := mul_le_mul_of_nonneg_left sumBound (by positivity)
      _ = _ := by ring
  have localRate (i) (hi : i ∈ sites) :
      |p i - ideal i| ≤ requests i * (4 / (D * M) + 8 * E / D ^ 2) := by
    have rearrange : p i - ideal i = requests i * (time i / palette i - 2 * t / D) := by
      dsimp [p, ideal]
      ring
    rw [rearrange, abs_mul, abs_of_nonneg (request0 i hi)]
    exact mul_le_mul_of_nonneg_left (priority_ratio_bound degree resolution slack (paletteSize i hi) time0 time1
      (timeLower i hi) (timeError i hi)) (request0 i hi)
  have sumError : |(∑ i ∈ sites, p i) - (∑ i ∈ sites, ideal i)| ≤ 8 / M + 16 * E / D := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ sites, |p i - ideal i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ sites, requests i * (4 / (D * M) + 8 * E / D ^ 2) := Finset.sum_le_sum localRate
      _ = r * (4 / (D * M) + 8 * E / D ^ 2) := by rw [Finset.sum_mul]
      _ ≤ (2 * D) * (4 / (D * M) + 8 * E / D ^ 2) :=
        mul_le_mul_of_nonneg_right total (by positivity)
      _ = _ := by field_simp [degree.ne', resolution.ne']; ring
  have totalResidual : |(∑ i ∈ sites, ideal i) - 2 * t| ≤ 4 * E / D + 2 / D := by
    have eq : (∑ i ∈ sites, ideal i) - 2 * t = (r - D) * (2 * t / D) := by
      dsimp [ideal]
      rw [← Finset.sum_mul]
      change r * (2 * t / D) - 2 * t = _
      field_simp [degree.ne']
    rw [eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t / D)]
    have h2 : 2 * t / D ≤ 2 / D :=
      div_le_div_of_nonneg_right (by linarith) degree.le
    calc
      _ ≤ (2 * E + 1) * (2 / D) := mul_le_mul totalError h2 (by positivity) (by positivity)
      _ = _ := by ring
  have scalar := (abs_sub_le (∑ i ∈ sites, p i) (∑ i ∈ sites, ideal i) (2 * t)).trans
    (add_le_add sumError totalResidual)
  have estimates := (product_no_hit_error_rate sites p p0 p1 (2 * t) (by positivity)).trans
    (add_le_add squares scalar)
  change |(∏ i ∈ sites, (1 - p i)) - Real.exp (-(2 * t))| ≤ _
  linarith only [estimates, show 20 * E / D + 66 / D + 8 / M =
    64 / D + (8 / M + 16 * E / D + (4 * E / D + 2 / D)) by ring]

end

end WeakTotalColoring.VirtualColoring

