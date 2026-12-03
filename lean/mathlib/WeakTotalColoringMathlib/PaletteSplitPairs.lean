import WeakTotalColoringMathlib.PaletteSplitLinearBounds

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))
    (parent : V → A) (active : A → Prop) (sideSize : A → Bool → ℝ)

def splitPairs (G : Graph V) (parent : V → A) (active : A → Prop) (v : V) : Finset (V × V) :=
  ((neighbors G v).product (neighbors G v)).filter
    (fun p => p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ active (parent p.1))

theorem mem_splitPairs (v : V) (p : V × V) :
    p ∈ splitPairs G parent active v ↔
      p.1 ∈ neighbors G v ∧ p.2 ∈ neighbors G v ∧ p.1 ≠ p.2 ∧
        parent p.1 = parent p.2 ∧ active (parent p.1) := by
  unfold splitPairs
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨inProduct, distinct, same, used⟩
    exact ⟨(Finset.mem_product.mp inProduct).1,(Finset.mem_product.mp inProduct).2,distinct,same,used⟩
  · rintro ⟨left,right,distinct,same,used⟩
    exact ⟨Finset.mem_product.mpr ⟨left,right⟩,distinct,same,used⟩

def pairCoeff (D : ℕ) (parent : V → A) (sideSize : A → Bool → ℝ) (q : (V × V) × Bool) : ℝ :=
  1 / ((D : ℝ) * sideSize (parent q.1.1) q.2)

def endpointCharge (i : Coin (G := G) (D := D)) (x : V) : ℝ :=
  if x ∈ readEndpoints old regular partner i then 1 else 0

def pairEntry (v : V) (i : Coin (G := G) (D := D)) : ℝ :=
  ∑ q ∈ (splitPairs G parent active v).product (Finset.univ : Finset Bool),
    pairCoeff D parent sideSize q * (endpointCharge old regular partner i q.1.1 + endpointCharge old regular partner i q.1.2)

def pairStatistic (after : Bool → Fin (D + 1) → ℝ) (v : V) (bits : Coin (G := G) (D := D) → Bool) : ℝ :=
  ∑ q ∈ (splitPairs G parent active v).product (Finset.univ : Finset Bool),
    pairCoeff D parent sideSize q *
      (nextValue old regular partner (after q.2) q.1.1 bits * nextValue old regular partner (after q.2) q.1.2 bits)

def pairPrior (after : Bool → Fin (D + 1) → ℝ) (v : V) : ℝ :=
  ∑ q ∈ (splitPairs G parent active v).product (Finset.univ : Finset Bool),
    pairCoeff D parent sideSize q *
      (priorValue old regular partner (after q.2) q.1.1 * priorValue old regular partner (after q.2) q.1.2)

theorem endpointCharge_nonneg (i : Coin (G := G) (D := D)) (x : V) :
    0 ≤ endpointCharge old regular partner i x := by
  unfold endpointCharge
  split <;> norm_num

theorem pairEntry_nonneg (positive : ∀ g b, 0 < sideSize g b) (v : V) (i : Coin (G := G) (D := D)) :
    0 ≤ pairEntry old regular partner parent active sideSize v i := by
  unfold pairEntry pairCoeff
  exact Finset.sum_nonneg (fun q _ => mul_nonneg (by have h := positive (parent q.1.1) q.2; positivity)
    (add_nonneg (endpointCharge_nonneg old regular partner i _) (endpointCharge_nonneg old regular partner i _)))

private theorem bounded_product_oscillation {a b a' b' e f : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b' ∧ b' ≤ 1)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hA : a ≤ a' + e) (hB : b ≤ b' + f) :
    a * b ≤ a' * b' + (e + f) := by
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hA) hb.1
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hB) ha.1
  have h₃ := mul_le_mul_of_nonneg_left hb.2 he
  have h₄ := mul_le_mul_of_nonneg_right ha.2 hf
  nlinarith only [h₁,h₂,h₃,h₄]

theorem pairStatistic_oscillation (after : Bool → Fin (D + 1) → ℝ) (unit : ∀ b c, 0 ≤ after b c ∧ after b c ≤ 1)
    (positive : ∀ g b, 0 < sideSize g b) (v : V) (i : Coin (G := G) (D := D))
    (a b : Coin (G := G) (D := D) → Bool) (same : ∀ j ≠ i, a j = b j) :
    pairStatistic old regular partner parent active sideSize after v a ≤
      pairStatistic old regular partner parent active sideSize after v b +
        pairEntry old regular partner parent active sideSize v i := by
  unfold pairStatistic pairEntry
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hX := nextValue_oscillation old regular partner (after q.2) (unit q.2) i q.1.1 a b same
  have hY := nextValue_oscillation old regular partner (after q.2) (unit q.2) i q.1.2 a b same
  have hUX : 0 ≤ nextValue old regular partner (after q.2) q.1.1 a ∧
      nextValue old regular partner (after q.2) q.1.1 a ≤ 1 := unit _ _
  have hUY : 0 ≤ nextValue old regular partner (after q.2) q.1.2 b ∧
      nextValue old regular partner (after q.2) q.1.2 b ≤ 1 := unit _ _
  have h := bounded_product_oscillation hUX hUY (endpointCharge_nonneg old regular partner i q.1.1)
    (endpointCharge_nonneg old regular partner i q.1.2) hX hY
  have hCoef : 0 ≤ pairCoeff D parent sideSize q := by
    unfold pairCoeff
    have h := positive (parent q.1.1) q.2
    positivity
  simpa only [mul_add] using mul_le_mul_of_nonneg_left h hCoef

theorem pairStatistic_drift_le (hD : 0 < D) (hInv : Function.Involutive partner)
    (after : Bool → Fin (D + 1) → ℝ) (unit : ∀ b c, 0 ≤ after b c ∧ after b c ≤ 1)
    (s : ℝ) (sPos : 0 < s) (largeSide : ∀ g, active g → ∀ b, s ≤ 4 * sideSize g b) (v : V) :
    |(realLaw G D).expectation (pairStatistic old regular partner parent active sideSize after v) -
      pairPrior old regular partner parent active sideSize after v| ≤ 2 / s := by
  let row := (splitPairs G parent active v).product (Finset.univ : Finset Bool)
  let f (q : (V × V) × Bool) (bits : Coin (G := G) (D := D) → Bool) :=
    nextValue old regular partner (after q.2) q.1.1 bits * nextValue old regular partner (after q.2) q.1.2 bits
  let prior (q : (V × V) × Bool) :=
    priorValue old regular partner (after q.2) q.1.1 * priorValue old regular partner (after q.2) q.1.2
  have hSum (xs : Finset ((V × V) × Bool)) :
      (realLaw G D).expectation (fun bits => ∑ q ∈ xs, pairCoeff D parent sideSize q * f q bits) =
        ∑ q ∈ xs, pairCoeff D parent sideSize q * (realLaw G D).expectation (f q) := by
    induction xs using Finset.induction_on with
    | empty => simp
    | @insert a xs ha ih =>
      simp only [Finset.sum_insert ha, RealFiniteProbability.expectation_add, RealFiniteProbability.expectation_mul, ih]
  let shared := sharedPairs old regular partner v
  let cap := 4 / ((D : ℝ) * s)
  have hCap₀ : 0 ≤ cap := by unfold cap; positivity
  have hCoef (q : (V × V) × Bool) (hq : q ∈ row) : 0 ≤ pairCoeff D parent sideSize q ∧ pairCoeff D parent sideSize q ≤ cap := by
    have hAct := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2.2.2
    have hSize : s ≤ 4 * sideSize (parent q.1.1) q.2 := largeSide _ hAct _
    have hSide : 0 < sideSize (parent q.1.1) q.2 := by linarith only [hSize,sPos]
    have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
    unfold pairCoeff cap
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ (mul_pos hDR hSide)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hDR sPos)).mpr
    rw [one_mul]
    calc
      _ ≤ (D : ℝ) * (4 * sideSize (parent q.1.1) q.2) := mul_le_mul_of_nonneg_left hSize hDR.le
      _ = _ := by ring
  have hTerm (q : (V × V) × Bool) (hq : q ∈ row) :
      |pairCoeff D parent sideSize q * ((realLaw G D).expectation (f q) - prior q)| ≤
        if q.1 ∈ shared then cap / 4 else 0 := by
    have common := nextValue_covariance_abs_le old regular partner (after q.2) (unit q.2) q.1.1 q.1.2
    change |(realLaw G D).expectation (f q) - prior q| ≤ _ at common
    rw [abs_mul, abs_of_nonneg (hCoef q hq).1]
    by_cases hs : sharesActiveCoin old regular partner q.1.1 q.1.2
    · rw [if_pos hs] at common
      have hMem : q.1 ∈ shared := by
        obtain ⟨listed, hNe, _⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
        exact Finset.mem_filter.mpr ⟨listed,hNe,hs⟩
      rw [if_pos hMem]
      calc
        _ ≤ cap * (1 / 4) := mul_le_mul (hCoef q hq).2 common (abs_nonneg _) hCap₀
        _ = _ := by ring
    · rw [if_neg hs] at common
      have hNo : q.1 ∉ shared := fun h => hs (Finset.mem_filter.mp h).2.2
      rw [if_neg hNo]
      exact mul_nonpos_of_nonneg_of_nonpos (hCoef q hq).1 common
  have hCard : (shared.card : ℝ) ≤ D := by exact_mod_cast sharedPairs_card_le old regular partner hInv v
  change |(realLaw G D).expectation (fun bits => ∑ q ∈ row, pairCoeff D parent sideSize q * f q bits) -
    ∑ q ∈ row, pairCoeff D parent sideSize q * prior q| ≤ _
  rw [hSum, ← Finset.sum_sub_distrib]
  have hExpand : (∑ q ∈ row, (pairCoeff D parent sideSize q * (realLaw G D).expectation (f q) -
      pairCoeff D parent sideSize q * prior q)) =
      ∑ q ∈ row, pairCoeff D parent sideSize q * ((realLaw G D).expectation (f q) - prior q) := by
    exact Finset.sum_congr rfl (fun q _ => (mul_sub _ _ _).symm)
  rw [hExpand]
  calc
    _ ≤ ∑ q ∈ row, |pairCoeff D parent sideSize q * ((realLaw G D).expectation (f q) - prior q)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ row, (if q.1 ∈ shared then cap / 4 else 0) := Finset.sum_le_sum hTerm
    _ ≤ ∑ _ ∈ shared.product (Finset.univ : Finset Bool), (cap / 4 : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro q hq
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩
    _ = (shared.card : ℝ) * 2 * (cap / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hEq : (shared.product (Finset.univ : Finset Bool)).card = shared.card * 2 := by
        change (shared ×ˢ (Finset.univ : Finset Bool)).card = _
        simp
      rw [hEq, Nat.cast_mul]
      rfl
    _ ≤ (D : ℝ) * 2 * (cap / 4) := by gcongr
    _ = _ := by
      unfold cap
      have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
      field_simp [hDR,sPos.ne']

end
end WeakTotalColoring.PaletteAveraging
