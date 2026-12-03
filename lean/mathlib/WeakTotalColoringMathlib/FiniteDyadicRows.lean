import WeakTotalColoringMathlib.DyadicLayerAvoidance

namespace WeakTotalColoring
namespace DyadicLayers

universe u v w

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

structure Row (n : ℕ) (A : Type u) where
  statistic : (Fin n → A) → ℝ
  parameters : Finset (Fin n)
  start : ℕ
  levels : ℕ
  fresh : ℕ → Finset (Fin n)

namespace Row

variable {n : ℕ} {A : Type u}

def prior (r : Row n A) (j : ℕ) : Finset (Fin n) := r.parameters ∪ (Finset.range j).biUnion r.fresh

@[simp] theorem prior_zero (r : Row n A) : r.prior 0 = r.parameters := by simp [prior]

theorem prior_succ (r : Row n A) (j : ℕ) : r.prior (j + 1) = r.prior j ∪ r.fresh j := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hp | hKnown
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    · obtain ⟨m, hm, hiFresh⟩ := Finset.mem_biUnion.mp hKnown
      have hm' := Finset.mem_range.mp hm
      by_cases h : m = j
      · subst m
        exact Finset.mem_union_right _ hiFresh
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hiFresh⟩))
  · intro hi
    rcases Finset.mem_union.mp hi with hKnown | hNew
    · rcases Finset.mem_union.mp hKnown with hp | hOld
      · exact Finset.mem_union_left _ hp
      · obtain ⟨m, hm, hiFresh⟩ := Finset.mem_biUnion.mp hOld
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)), hiFresh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hNew⟩)

def layer (r : Row n A) (j : ℕ) : Layer n A :=
  ⟨r.prior j, r.fresh j, r.statistic, r.start + j⟩

def count (r : Row n A) (j : ℕ) : ℝ := ((r.fresh j).card : ℝ)

theorem prior_card_le (r : Row n A) (j : ℕ) :
    ((r.prior j).card : ℝ) ≤ (r.parameters.card : ℝ) + prefixCount r.count j := by
  induction j with
  | zero => simp [prefixCount]
  | succ j ih =>
    rw [prior_succ, prefixCount_succ]
    have h : ((r.prior j ∪ r.fresh j).card : ℝ) ≤ ((r.prior j).card : ℝ) + r.count j := by
      dsimp only [count]
      exact_mod_cast Finset.card_union_le (r.prior j) (r.fresh j)
    linarith only [h, ih]

theorem sum_increment_eq (r : Row n A) (draws : Fin n → FiniteProbability A) (x : Fin n → A)
    (m : ℕ) :
    (∑ j ∈ Finset.range m, increment draws (r.prior j) (r.fresh j) r.statistic x) =
      revealedMean draws (r.prior m) r.statistic x - revealedMean draws r.parameters r.statistic x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, increment, prior_succ]
    ring

/-- Once all relevant coordinates are fixed, the completion average is the statistic itself. -/
theorem revealedMean_eq_statistic (r : Row n A) (draws : Fin n → FiniteProbability A)
    (hDetermined : ∀ x y : Fin n → A, (∀ i ∈ r.prior r.levels, x i = y i) → r.statistic x = r.statistic y)
    (x : Fin n → A) : revealedMean draws (r.prior r.levels) r.statistic x = r.statistic x := by
  unfold revealedMean
  rw [← RealFiniteProbability.expectation_const (independentTrials draws).toReal (r.statistic x)]
  apply (independentTrials draws).toReal.expectation_congr_of_almostSure
  intro row _ _
  exact hDetermined _ _ (fun j hj => by simp [splice, hj])

theorem error_le_layer_sum (r : Row n A) (draws : Fin n → FiniteProbability A)
    (hDetermined : ∀ x y : Fin n → A, (∀ i ∈ r.prior r.levels, x i = y i) → r.statistic x = r.statistic y)
    (B beta offset : ℝ) (x : Fin n → A)
    (hGood : ∀ j < r.levels, (r.fresh j).Nonempty →
      |increment draws (r.prior j) (r.fresh j) r.statistic x| ≤ (r.layer j).threshold B beta offset) :
    |r.statistic x - revealedMean draws r.parameters r.statistic x| ≤
      ∑ j ∈ Finset.range r.levels, (r.layer j).threshold B beta offset := by
  rw [← r.revealedMean_eq_statistic draws hDetermined, ← r.sum_increment_eq draws x r.levels]
  calc
    _ ≤ ∑ j ∈ Finset.range r.levels, |increment draws (r.prior j) (r.fresh j) r.statistic x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hFresh : (r.fresh j).Nonempty
      · exact hGood j (Finset.mem_range.mp hj) hFresh
      · have hEmpty : r.fresh j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFresh
        simp [increment, layer, Layer.threshold, hEmpty]

/-- The constant in Lemma 3.8 after summing all the nonempty layer tolerances. -/
theorem layer_sum_le (r : Row n A) (B beta betaRow C offset : ℝ)
    (hB : 0 ≤ B) (hBetaRow : 0 < betaRow) (hC : 0 ≤ C) (hOffset : 0 ≤ offset)
    (hWidth : dyadic r.start ≤ 2 * betaRow)
    (hSum : (∑ j ∈ Finset.range r.levels, r.count j * dyadic (r.start + j)) ≤ 2 * C) :
    (∑ j ∈ Finset.range r.levels, (r.layer j).threshold B beta offset) ≤
      2 * Real.sqrt (C * betaRow * (B * ((r.start : ℝ) + 1) + offset +
        5 * C * beta ^ 2 / betaRow + 5 * (r.parameters.card : ℝ) * beta ^ 2)) := by
  let height (j : ℕ) := B * ((r.start + j : ℕ) : ℝ) + 5 * beta ^ 2 * prefixCount r.count (j + 1) +
    (5 * beta ^ 2 * (r.parameters.card : ℝ) + offset)
  have hCompare : (∑ j ∈ Finset.range r.levels, (r.layer j).threshold B beta offset) ≤
      ∑ j ∈ Finset.range r.levels, dyadic (r.start + j) * Real.sqrt (r.count j * height j / 2) := by
    apply Finset.sum_le_sum
    intro j _
    have hRead : (((r.layer j).reads).card : ℝ) ≤
        (r.parameters.card : ℝ) + prefixCount r.count (j + 1) := by
      change ((r.prior j ∪ r.fresh j).card : ℝ) ≤ _
      rw [← prior_succ]
      exact prior_card_le r _
    unfold Layer.threshold
    apply mul_le_mul_of_nonneg_left _ (dyadic_pos _).le
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by norm_num)
    change r.count j * ((r.layer j).exponent B beta + offset) ≤ r.count j * height j
    apply mul_le_mul_of_nonneg_left _ (by dsimp only [count]; positivity)
    have h := mul_le_mul_of_nonneg_left hRead (show 0 ≤ 5 * beta ^ 2 by positivity)
    change B * ((r.start + j : ℕ) : ℝ) + 5 * beta ^ 2 * (((r.layer j).reads).card : ℝ) + offset ≤ height j
    dsimp only [height]
    linarith only [h]
  exact hCompare.trans (sum_dyadic_layer_thresholds_le r.start r.levels r.count C beta betaRow B
    (r.parameters.card : ℝ) offset (fun j => by dsimp only [count]; positivity) hC hBetaRow hB
    (by positivity) hOffset hWidth hSum)

end Row

variable {n : ℕ} {A : Type u} {R : Type v}

/-- Exactly the nonempty layers of the tested rows. -/
def rowEvents (rows : Finset R) (row : R → Row n A) : Finset (R × ℕ) :=
  rows.biUnion fun r => ((Finset.range (row r).levels).filter (fun j => ((row r).fresh j).Nonempty)).image
    (fun j => (r, j))

theorem mem_rowEvents (rows : Finset R) (row : R → Row n A) (r : R) (j : ℕ) :
    (r, j) ∈ rowEvents rows row ↔ r ∈ rows ∧ j < (row r).levels ∧ ((row r).fresh j).Nonempty := by
  constructor
  · intro h
    obtain ⟨r', hr', hLayer⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j', hJ', hEq⟩ := Finset.mem_image.mp hLayer
    have hr : r' = r := congrArg Prod.fst hEq
    have hj : j' = j := congrArg Prod.snd hEq
    subst r'
    subst j'
    exact ⟨hr', Finset.mem_range.mp (Finset.mem_filter.mp hJ').1, (Finset.mem_filter.mp hJ').2⟩
  · rintro ⟨hr, hj, hNonempty⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hNonempty⟩, rfl⟩⟩

/-- Finite Lemma 3.8 with certified layer read counts and row sums.
The chosen scope of a layer is its parameters and all layers through the current level. -/
theorem exists_dyadic_row_bounds_of_read_counts {J : Type w}
    (draws : ℕ → FiniteProbability A) (default : A)
    (rows : Finset R) (row : R → Row n A) (rowSum rowEntry : R → ℝ)
    (k₀ K : ℕ) (S B beta offset : ℝ)
    (hK₀ : 1 ≤ k₀) (hS : 0 ≤ S) (hB : 4 ≤ B) (hBeta : beta ^ 2 ≤ 1)
    (hBetaLower : dyadic (k₀ + 1) < beta) (hOffset : 0 < offset) (hExpOffset : 2 ≤ Real.exp offset)
    (hNormalization : 16 * S ≤ Real.exp ((k₀ : ℝ) * (B - 4)))
    (hLevel : ∀ r ∈ rows, k₀ ≤ (row r).start ∧ (row r).start + (row r).levels ≤ k₀ + K)
    (hRowSum : ∀ r ∈ rows, 0 ≤ rowSum r ∧
      (∑ j ∈ Finset.range (row r).levels, (row r).count j * dyadic ((row r).start + j)) ≤ 2 * rowSum r)
    (hRowWidth : ∀ r ∈ rows, 0 < rowEntry r → dyadic (row r).start ≤ 2 * rowEntry r)
    (hZero : ∀ r ∈ rows, rowEntry r = 0 → (row r).levels = 0)
    (hDetermined : ∀ r ∈ rows, ∀ x y : Fin n → A,
      (∀ i ∈ (row r).prior (row r).levels, x i = y i) → (row r).statistic x = (row r).statistic y)
    (hOsc : ∀ r ∈ rows, ∀ j < (row r).levels, ∀ i ∈ (row r).fresh j,
      ∀ x y : Fin n → A, (∀ k ≠ i, x k = y k) →
        (row r).statistic x ≤ (row r).statistic y + dyadic ((row r).start + j))
    (hReadCount : ∀ i : Fin n, ∀ j ∈ Finset.range K,
      (((rowEvents rows row).filter (fun p =>
        i ∈ ((row p.1).layer p.2).reads ∧ (row p.1).start + p.2 = k₀ + j)).card : ℝ) ≤
        S * (2 : ℝ) ^ (k₀ + j))
    (auxiliary : Finset J) (auxRead : J → Finset (Fin n))
    (auxBad : J → (Fin n → A) → Bool) (auxWeight : J → ℝ)
    (hAuxRead : ∀ i ∈ auxiliary, (auxRead i).Nonempty)
    (hAuxLocal : ∀ i ∈ auxiliary, FiniteProbability.DependsOn (auxBad i) (fun j => j ∈ auxRead i))
    (hAuxWeight : ∀ i ∈ auxiliary, 0 ≤ auxWeight i)
    (hAuxBudget : ∀ j : Fin n, (∑ i ∈ auxiliary.filter (fun i => j ∈ auxRead i), auxWeight i) ≤ beta ^ 2 / 4)
    (hAuxMass : ∀ i ∈ auxiliary, ((independentTrials (fun j : Fin n => draws j.val)).mass (auxBad i) : ℝ) ≤
      auxWeight i * Real.exp (-(beta ^ 2 * ((auxRead i).card : ℝ)))) :
    ∃ x : Fin n → A,
      (∀ r ∈ rows,
        let error := (row r).statistic x - revealedMean (fun i => draws i.val) (row r).parameters (row r).statistic x
        (0 < rowEntry r → |error| ≤ 2 * Real.sqrt (rowSum r * rowEntry r *
          (B * (((row r).start : ℝ) + 1) + offset + 5 * rowSum r * beta ^ 2 / rowEntry r +
            5 * ((row r).parameters.card : ℝ) * beta ^ 2))) ∧ (rowEntry r = 0 → error = 0)) ∧
      (∀ i ∈ auxiliary, auxBad i x = false) := by
  let events := rowEvents rows row
  let layer (p : R × ℕ) := (row p.1).layer p.2
  let weight (p : R × ℕ) := (layer p).weight B beta
  have hFresh (p : R × ℕ) (hp : p ∈ events) : (layer p).fresh.Nonempty :=
    ((mem_rowEvents rows row p.1 p.2).mp hp).2.2
  have hOsc' (p : R × ℕ) (hp : p ∈ events) := by
    obtain ⟨hr, hj, hf⟩ := (mem_rowEvents rows row p.1 p.2).mp hp
    exact hOsc p.1 hr p.2 hj
  have hBudget (i : Fin n) : (∑ p ∈ events.filter (fun p => i ∈ (layer p).reads), weight p) < beta ^ 2 / 4 := by
    let touches := events.filter (fun p => i ∈ (layer p).reads)
    apply sum_layer_weights_lt touches (fun p => (layer p).level) weight k₀ K S B beta
      hK₀ hS hB hBetaLower hNormalization
    · intro p hp
      obtain ⟨hr, hj, _⟩ := (mem_rowEvents rows row p.1 p.2).mp (Finset.mem_filter.mp hp).1
      obtain ⟨lo, hi⟩ := hLevel p.1 hr
      change k₀ ≤ (row p.1).start + p.2 ∧ (row p.1).start + p.2 < k₀ + K
      omega
    · intro p _
      unfold weight Layer.weight
      apply Real.exp_le_exp.mpr
      have hTerm : 0 ≤ 4 * beta ^ 2 * (((layer p).reads).card : ℝ) := by positivity
      linarith only [hTerm]
    · intro j hj
      change (((events.filter (fun p => i ∈ (layer p).reads)).filter
        (fun p => (row p.1).start + p.2 = k₀ + j)).card : ℝ) ≤ _
      rw [Finset.filter_filter]
      exact hReadCount i j hj
  obtain ⟨x, hGood, hAux⟩ := exists_avoiding_layers_and_auxiliary draws default events layer auxiliary
    auxRead auxBad auxWeight B beta offset (by linarith) hBeta hOffset hExpOffset
    hFresh hOsc' hBudget hAuxRead hAuxLocal hAuxWeight hAuxBudget hAuxMass
  refine ⟨x, ?_, hAux⟩
  intro r hr
  constructor
  · intro hPositive
    apply ((row r).error_le_layer_sum (fun i => draws i.val) (hDetermined r hr) B beta offset x ?_).trans
      ((row r).layer_sum_le B beta (rowEntry r) (rowSum r) offset (by linarith) hPositive
        (hRowSum r hr).1 hOffset.le (hRowWidth r hr hPositive) (hRowSum r hr).2)
    intro j hj hNonempty
    exact hGood (r, j) ((mem_rowEvents rows row r j).mpr ⟨hr, hj, hNonempty⟩)
  · intro hEntry
    have hR := (row r).revealedMean_eq_statistic (fun i => draws i.val) (hDetermined r hr) x
    rw [hZero r hr hEntry, Row.prior_zero] at hR
    exact sub_eq_zero.mpr hR.symm

end
end DyadicLayers
end WeakTotalColoring
