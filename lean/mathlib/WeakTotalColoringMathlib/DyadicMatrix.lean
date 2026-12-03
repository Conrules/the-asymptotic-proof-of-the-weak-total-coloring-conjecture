import WeakTotalColoringMathlib.FiniteDyadicRows

namespace WeakTotalColoring
namespace DyadicLayers

universe u v

noncomputable section
open scoped Classical BigOperators

theorem dyadic_antitone : Antitone dyadic := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [dyadic, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))

@[simp] theorem dyadic_eq_inv_pow (j : ℕ) : dyadic j = ((2 : ℝ) ^ j)⁻¹ := by
  simp only [dyadic, one_div, inv_pow]

variable {n : ℕ} {A : Type u} {R : Type v}

namespace Row

/-- Each tested coordinate belongs to the dyadic layer specified by its positive entry. -/
def ValidLayers (row : Row n A) (entry : Fin n → ℝ) : Prop :=
  ∀ j < row.levels, ∀ i ∈ row.fresh j,
    dyadic (row.start + j + 1) < entry i ∧ entry i ≤ dyadic (row.start + j)

theorem disjoint_layers (row : Row n A) (entry : Fin n → ℝ) (valid : row.ValidLayers entry) :
    ((Finset.range row.levels : Finset ℕ) : Set ℕ).PairwiseDisjoint row.fresh := by
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro k hki hkj
  have hI := valid i (Finset.mem_range.mp hi) k hki
  have hJ := valid j (Finset.mem_range.mp hj) k hkj
  rcases lt_or_gt_of_ne ne with h | h
  · have hD : dyadic (row.start + j) ≤ dyadic (row.start + i + 1) := dyadic_antitone (by omega)
    exact (not_lt_of_ge (hJ.2.trans hD)) hI.1
  · have hD : dyadic (row.start + i) ≤ dyadic (row.start + j + 1) := dyadic_antitone (by omega)
    exact (not_lt_of_ge (hI.2.trans hD)) hJ.1

/-- The first Cauchy–Schwarz factor is at most twice the total row mass. -/
theorem weighted_count_le (row : Row n A) (entry : Fin n → ℝ) (C : ℝ)
    (nonneg : ∀ i, 0 ≤ entry i) (sum_le : (∑ i, entry i) ≤ C) (valid : row.ValidLayers entry) :
    (∑ j ∈ Finset.range row.levels, row.count j * dyadic (row.start + j)) ≤ 2 * C := by
  calc
    _ ≤ ∑ j ∈ Finset.range row.levels, 2 * ∑ i ∈ row.fresh j, entry i := by
      apply Finset.sum_le_sum
      intro j hj
      have hConst : row.count j * dyadic (row.start + j) =
          ∑ _ ∈ row.fresh j, dyadic (row.start + j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [hConst, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h := (valid j (Finset.mem_range.mp hj) i hi).1
      rw [dyadic_succ] at h
      linarith only [h]
    _ = 2 * ∑ i ∈ (Finset.range row.levels).biUnion row.fresh, entry i := by
      rw [Finset.sum_biUnion (row.disjoint_layers entry valid), Finset.mul_sum]
    _ ≤ 2 * ∑ i, entry i := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nonneg i)
    _ ≤ _ := mul_le_mul_of_nonneg_left sum_le (by norm_num)

end Row

theorem statistic_depends_of_zero_oscillations (statistic : (Fin n → A) → ℝ)
    (known : Finset (Fin n)) (x y : Fin n → A) (hSame : ∀ i ∈ known, x i = y i)
    (hIrrelevant : ∀ i, i ∉ known → ∀ a b : Fin n → A,
      (∀ j ≠ i, a j = b j) → statistic a = statistic b) :
    statistic x = statistic y := by
  have h (s : Finset (Fin n)) : statistic (splice s x y) = statistic y := by
    induction s using Finset.induction_on with
    | empty =>
      have hEmpty : splice ∅ x y = y := by funext i; simp [splice]
      rw [hEmpty]
    | @insert i s notMem ih =>
      have hRest (j : Fin n) (ne : j ≠ i) : splice (insert i s) x y j = splice s x y j := by
        by_cases hmem : j ∈ s <;> simp [splice, hmem, ne]
      by_cases hi : i ∈ known
      · have hEq : splice (insert i s) x y = splice s x y := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [splice, notMem, hSame i hi]
          · exact hRest j hji
        rwa [hEq]
      · rw [hIrrelevant i hi _ _ hRest]
        exact ih
  have hFull : splice Finset.univ x y = x := by funext i; simp [splice]
  exact hFull ▸ h Finset.univ

/-- At a fixed level, each reading test comes from either a parameter of its row
or an entry above the next dyadic cutoff. Column sums bound the number of such entries. -/
theorem rowEvents_read_count_le (rows : Finset R) (rowspec : R → Row n A) (entry : R → Fin n → ℝ)
    (C h : ℝ) (hNonneg : ∀ r ∈ rows, ∀ i, 0 ≤ entry r i)
    (hColumn : ∀ i, (∑ r ∈ rows, entry r i) ≤ C)
    (hParam : ∀ i, ((rows.filter (fun r => i ∈ (rowspec r).parameters)).card : ℝ) ≤ h)
    (hValid : ∀ r ∈ rows, (rowspec r).ValidLayers (entry r)) (i : Fin n) (k : ℕ) :
    (((rowEvents rows rowspec).filter (fun p =>
      i ∈ ((rowspec p.1).layer p.2).reads ∧ (rowspec p.1).start + p.2 = k)).card : ℝ) ≤
      (2 * C + h + 1) * (2 : ℝ) ^ k := by
  let touches := (rowEvents rows rowspec).filter (fun p =>
    i ∈ ((rowspec p.1).layer p.2).reads ∧ (rowspec p.1).start + p.2 = k)
  let parameter := rows.filter (fun r => i ∈ (rowspec r).parameters)
  let large := rows.filter (fun r => dyadic (k + 1) < entry r i)
  have hImage : touches.image Prod.fst ⊆ parameter ∪ large := by
    intro r hr
    obtain ⟨⟨r', j⟩, ht, he⟩ := Finset.mem_image.mp hr
    change r' = r at he
    subst r'
    obtain ⟨hEvent, hRead, hLevel⟩ := Finset.mem_filter.mp ht
    obtain ⟨hRow, hJ, _⟩ := (mem_rowEvents rows rowspec r j).mp hEvent
    change i ∈ (rowspec r).prior j ∪ (rowspec r).fresh j at hRead
    rw [← Row.prior_succ] at hRead
    rcases Finset.mem_union.mp hRead with hp | hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRow, hp⟩)
    · obtain ⟨t, ht, hi⟩ := Finset.mem_biUnion.mp hs
      have ht' := Finset.mem_range.mp ht
      change (rowspec r).start + j = k at hLevel
      have band := (hValid r hRow t (by omega) i hi).1
      have d : dyadic (k + 1) ≤ dyadic ((rowspec r).start + t + 1) := dyadic_antitone (by omega)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hRow, d.trans_lt band⟩)
  have hInj : Set.InjOn Prod.fst (touches : Set (R × ℕ)) := by
    rintro ⟨r, j⟩ hp ⟨q, l⟩ hq he
    change r = q at he
    subst q
    have a : (rowspec r).start + j = k := (Finset.mem_filter.mp hp).2.2
    have b : (rowspec r).start + l = k := (Finset.mem_filter.mp hq).2.2
    have j_eq : j = l := by omega
    rw [j_eq]
  have hCard : (touches.card : ℝ) ≤ (parameter.card : ℝ) + (large.card : ℝ) := by
    have h := (Finset.card_le_card hImage).trans (Finset.card_union_le parameter large)
    rw [Finset.card_image_of_injOn hInj] at h
    exact_mod_cast h
  have hBudget : (large.card : ℝ) * dyadic (k + 1) ≤ C := by
    calc
      _ = ∑ _ ∈ large, dyadic (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ large, entry r i :=
        Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.le)
      _ ≤ ∑ r ∈ rows, entry r i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r hr _ => hNonneg r hr i)
      _ ≤ C := hColumn i
  rw [dyadic_eq_inv_pow, ← div_eq_mul_inv] at hBudget
  have hLarge : (large.card : ℝ) ≤ C * (2 : ℝ) ^ (k + 1) :=
    (div_le_iff₀ (pow_pos (by norm_num) _)).mp hBudget
  have hParam' : (parameter.card : ℝ) ≤ h := hParam i
  have hH : 0 ≤ h := (Nat.cast_nonneg parameter.card).trans hParam'
  have hOne : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hLarge
  change (touches.card : ℝ) ≤ _
  nlinarith only [hCard, hParam', hLarge, mul_nonneg (show 0 ≤ h + 1 by linarith) (sub_nonneg.mpr hOne)]

end
end DyadicLayers
end WeakTotalColoring
