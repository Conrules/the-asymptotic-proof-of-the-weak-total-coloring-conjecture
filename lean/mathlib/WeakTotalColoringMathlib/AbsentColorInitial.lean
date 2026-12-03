import WeakTotalColoringMathlib.AbsentColorPotential

namespace WeakTotalColoring.AbsentColorPotential

open scoped Classical BigOperators

noncomputable section

universe u v w

/-- The exponent for ordinary colors in the initial absence count. -/
def initialRate : ℝ := (1 - 1 / 100000) / 2

private theorem exp_quadratic {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  by_cases near : -1 ≤ x
  · have upper := le_trans (le_abs_self (Real.exp x - 1 - x))
      (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨near, hx⟩))
    linarith
  · have far : x ≤ -1 := le_of_not_ge near
    have hExp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hPoly := mul_nonneg (show 0 ≤ -1 - x by linarith) (show 0 ≤ -x by linarith)
    nlinarith

private theorem exp_profile (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-initialRate * t) ≤ Real.exp (-initialRate) -
      initialRate * Real.exp (-initialRate) * (t - 1) + (t - 1) ^ 2 / 4 := by
  let a := initialRate
  have aNonneg : 0 ≤ a := by norm_num [a, initialRate]
  have aSmall : a ≤ 1 / 2 := by norm_num [a, initialRate]
  have hExp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have changeExp : -a * t = -a + a * (1 - t) := by ring
  have near : a * (1 - t) ≤ 1 := by nlinarith
  change Real.exp (-a * t) ≤ _
  rw [changeExp, Real.exp_add]
  calc
    _ ≤ Real.exp (-a) * (1 + a * (1 - t) + (a * (1 - t)) ^ 2) :=
      mul_le_mul_of_nonneg_left (exp_quadratic near) (Real.exp_pos _).le
    _ ≤ _ := by
      have squares : Real.exp (-a) * a ^ 2 ≤ 1 / 4 := by
        calc
          _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hExp (sq_nonneg _)
          _ ≤ _ := by nlinarith
      have scaled := mul_le_mul_of_nonneg_right squares (sq_nonneg (t - 1))
      change Real.exp (-a) * (1 + a * (1 - t) + (a * (1 - t)) ^ 2) ≤
        Real.exp (-a) - a * Real.exp (-a) * (t - 1) + (t - 1) ^ 2 / 4
      nlinarith only [scaled]

private theorem exp_initialRate_upper : Real.exp (-initialRate) ≤ 0.6066 := by
  have lower : 1 / (0.6066 : ℝ) ≤ Real.exp initialRate := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (show 0 ≤ initialRate by norm_num [initialRate]) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial, initialRate]
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by simpa [one_div] using lower)

/-- The initial sum for ordinary colors, with one additional unit of
error per extra color, is below `0.607D` under the group square-load bound. -/
theorem initial_profile_upper {T : Type u} (groups : Finset T) (size load : T → ℝ) (D extra : ℝ)
    (large : 10 ^ 6 ≤ D) (extraBound : extra ≤ (D + 1) / 10 ^ 6)
    (sizeBound : ∀ i ∈ groups, 10 ^ 6 ≤ size i) (loadNonneg : ∀ i ∈ groups, 0 ≤ load i)
    (totalSize : (∑ i ∈ groups, size i) = D + 1) (totalLoad : (∑ i ∈ groups, load i) = D)
    (pairs : (∑ i ∈ groups, load i * (load i - 1) / size i) ≤ (1 + 1 / 100000) * D) :
    extra + (∑ i ∈ groups, size i * Real.exp (-initialRate * (load i / size i))) ≤ 0.607 * D := by
  let a := initialRate
  let e := Real.exp (-a)
  have aSmall : a ≤ 1 / 2 := by norm_num [a, initialRate]
  have aNonneg : 0 ≤ a := by norm_num [a, initialRate]
  have eNonneg : 0 ≤ e := (Real.exp_pos _).le
  have eUpper : e ≤ 0.6066 := exp_initialRate_upper
  have product : a * e ≤ 0.6066 / 2 := by
    have h := mul_le_mul aSmall eUpper eNonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have reciprocalSum : (∑ i ∈ groups, load i / size i) ≤ D / 10 ^ 6 := by
    calc
      _ ≤ ∑ i ∈ groups, load i / 10 ^ 6 := Finset.sum_le_sum
        fun i hi => div_le_div_of_nonneg_left (loadNonneg i hi) (by norm_num) (sizeBound i hi)
      _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, totalLoad]
  have profileIdentity (i : T) (hi : i ∈ groups) :
      size i * (load i / size i - 1) ^ 2 =
        load i * (load i - 1) / size i + load i / size i - 2 * load i + size i := by
    have hn : 0 < size i := lt_of_lt_of_le (by norm_num) (sizeBound i hi)
    field_simp [hn.ne']
    ring
  have variance : (∑ i ∈ groups, size i * (load i / size i - 1) ^ 2) ≤
      (1 / 100000 + 1 / 10 ^ 6) * D + 1 := by
    calc
      _ = ∑ i ∈ groups, (load i * (load i - 1) / size i + load i / size i - 2 * load i + size i) :=
        Finset.sum_congr rfl profileIdentity
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          totalSize, totalLoad]
        linarith
  have line (i : T) (hi : i ∈ groups) :
      size i * Real.exp (-a * (load i / size i)) ≤
        size i * e - a * e * (load i - size i) + size i * (load i / size i - 1) ^ 2 / 4 := by
    have pos : 0 < size i := lt_of_lt_of_le (by norm_num) (sizeBound i hi)
    have scale := mul_le_mul_of_nonneg_left (exp_profile (load i / size i) (div_nonneg (loadNonneg i hi) pos.le)) pos.le
    apply scale.trans_eq
    change size i * (e - a * e * (load i / size i - 1) + (load i / size i - 1) ^ 2 / 4) = _
    field_simp [pos.ne']
  have aggregate : (∑ i ∈ groups, size i * Real.exp (-a * (load i / size i))) ≤
      (D + 1) * e + a * e + ((1 / 100000 + 1 / 10 ^ 6) * D + 1) / 4 := by
    calc
      _ ≤ ∑ i ∈ groups, (size i * e - a * e * (load i - size i) + size i * (load i / size i - 1) ^ 2 / 4) :=
        Finset.sum_le_sum line
      _ = (D + 1) * e + a * e + (∑ i ∈ groups, size i * (load i / size i - 1) ^ 2) / 4 := by
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, totalSize, totalLoad]
        ring
      _ ≤ _ := by linarith
  have main := mul_le_mul_of_nonneg_left eUpper (show 0 ≤ D + 1 by linarith)
  change extra + (∑ i ∈ groups, size i * Real.exp (-a * (load i / size i))) ≤ _
  linarith

/-- One ordinary color contributes at most its group-based exponential
bound, by `sqrt (1-p) ≤ exp(-p/2)` at every leaf. -/
theorem absence_product_le_exp {A : Type u} [Fintype A] (p : A → ℝ) (leOne : ∀ y, p y ≤ 1) :
    (∏ y, Real.sqrt (1 - p y)) ≤ Real.exp (-(∑ y, p y) / 2) := by
  calc
    _ ≤ ∏ y, Real.exp (-p y / 2) := by
      apply Finset.prod_le_prod (fun y _ => Real.sqrt_nonneg _)
      intro y _
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
      have eq : ((2 : Nat) : ℝ) * (-p y / 2) = -p y := by push_cast; ring
      rw [Real.sq_sqrt (sub_nonneg.mpr (leOne y)), ← Real.exp_nat_mul (-p y / 2) 2, eq]
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p y)
    _ = _ := by rw [← Real.exp_sum]; congr 1; simp [div_eq_mul_inv, Finset.sum_mul]

end

end WeakTotalColoring.AbsentColorPotential
