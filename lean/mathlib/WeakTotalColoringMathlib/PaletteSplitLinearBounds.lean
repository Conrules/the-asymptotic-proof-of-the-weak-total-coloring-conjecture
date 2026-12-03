import WeakTotalColoringMathlib.PaletteSplitLinear

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))
    (parent : V → A) (sideSize : A → Bool → ℝ) (weight : V → V → ℝ)

theorem linearCoeff_sum_eq (r : V × Bool) :
    (∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize weight r y) =
      (∑ y ∈ sameParent G parent r.1, weight r.1 y) / sideSize (parent r.1) r.2 := by
  simp only [linearCoeff, sameParent, Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp

omit [DecidableEq V] in
theorem linearCoeff_symm (symm : ∀ x y, weight x y = weight y x) (b : Bool) (x y : V) :
    linearCoeff parent sideSize weight (x,b) y = linearCoeff parent sideSize weight (y,b) x := by
  by_cases same : parent y = parent x
  · simp only [linearCoeff, same, if_pos, symm]
  · simp only [linearCoeff, same, Ne.symm same, if_false]

theorem linearEntry_rowSum_le (r : V × Bool) (nonneg : ∀ y, 0 ≤ linearCoeff parent sideSize weight r y) :
    (∑ i : Coin (G := G) (D := D), linearEntry old regular partner parent sideSize weight r i) ≤
      ∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize weight r y := by
  simp_rw [linearEntry_eq_sum_indicator, Finset.sum_comm (s := (Finset.univ : Finset (Coin (G := G) (D := D))))
    (t := G.vertices.toFinset)]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_eq_single (coinAt old regular partner y)]
  · split
    · exact le_rfl
    · exact nonneg y
  · intro i _ hi
    rw [if_neg (fun h => hi ((mem_readEndpoints old regular partner _ _).mp h).1.symm)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

variable (parentSize : A → ℝ) (active : A → Prop)

theorem linearCoeff_sum_le_eight
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (rowMass : ∀ x, active (parent x) → (∑ y ∈ sameParent G parent x, weight x y) ≤ 2 * parentSize (parent x))
    (r : V × Bool) (hr : active (parent r.1)) :
    (∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize weight r y) ≤ 8 := by
  rw [linearCoeff_sum_eq]
  apply (div_le_iff₀ (positive _ _)).mpr
  exact (rowMass r.1 hr).trans (by linarith only [largeSide _ hr r.2])

theorem linearEntry_rowSum_le_eight
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (rowMass : ∀ x, active (parent x) → (∑ y ∈ sameParent G parent x, weight x y) ≤ 2 * parentSize (parent x))
    (nonneg : ∀ x y, 0 ≤ weight x y) (r : V × Bool) (hr : r ∈ linearRows G parent active) :
    (∑ i : Coin (G := G) (D := D), linearEntry old regular partner parent sideSize weight r i) ≤ 8 := by
  refine (linearEntry_rowSum_le old regular partner parent sideSize weight r
    (fun y => linearCoeff_nonneg parent sideSize weight r y (positive _ _) nonneg)).trans ?_
  exact linearCoeff_sum_le_eight parent sideSize weight parentSize active positive largeSide rowMass r
    ((mem_linearRows parent active r).mp hr)

theorem linearCoeff_column_le_sixteen
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (rowMass : ∀ x, active (parent x) → (∑ y ∈ sameParent G parent x, weight x y) ≤ 2 * parentSize (parent x))
    (nonneg : ∀ x y, 0 ≤ weight x y) (symm : ∀ x y, weight x y = weight y x) (y : V) :
    (∑ r ∈ linearRows G parent active, linearCoeff parent sideSize weight r y) ≤ 16 := by
  let roots := G.vertices.toFinset.filter (fun x => active (parent x))
  by_cases hy : active (parent y)
  · have hSide (b : Bool) : (∑ x ∈ roots, linearCoeff parent sideSize weight (x,b) y) ≤ 8 := by
      calc
        _ ≤ ∑ x ∈ G.vertices.toFinset, linearCoeff parent sideSize weight (x,b) y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => linearCoeff_nonneg parent sideSize weight (x,b) y (positive _ _) nonneg)
        _ = ∑ x ∈ G.vertices.toFinset, linearCoeff parent sideSize weight (y,b) x :=
          Finset.sum_congr rfl (fun x _ => linearCoeff_symm parent sideSize weight symm b x y)
        _ ≤ _ := linearCoeff_sum_le_eight parent sideSize weight parentSize active positive largeSide rowMass (y,b) hy
    change (∑ r ∈ roots ×ˢ (Finset.univ : Finset Bool), linearCoeff parent sideSize weight r y) ≤ _
    rw [Finset.sum_product, Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Bool, (8 : ℝ) := Finset.sum_le_sum (fun b _ => hSide b)
      _ = _ := by norm_num [Finset.sum_const]
  · have hZero (r : V × Bool) (hr : r ∈ linearRows G parent active) :
        linearCoeff parent sideSize weight r y = 0 := by
      have ne : parent y ≠ parent r.1 := fun eq => hy (eq.symm ▸ (mem_linearRows parent active r).mp hr)
      exact if_neg ne
    rw [Finset.sum_eq_zero hZero]
    norm_num

theorem linearEntry_column_le_thirty_two (involutive : Function.Involutive partner)
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (rowMass : ∀ x, active (parent x) → (∑ y ∈ sameParent G parent x, weight x y) ≤ 2 * parentSize (parent x))
    (nonneg : ∀ x y, 0 ≤ weight x y) (symm : ∀ x y, weight x y = weight y x)
    (i : Coin (G := G) (D := D)) :
    (∑ r ∈ linearRows G parent active, linearEntry old regular partner parent sideSize weight r i) ≤ 32 := by
  let endpoints := readEndpoints old regular partner i
  change (∑ r ∈ linearRows G parent active, ∑ y ∈ endpoints, linearCoeff parent sideSize weight r y) ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ endpoints, (16 : ℝ) := Finset.sum_le_sum (fun y _ =>
      linearCoeff_column_le_sixteen parent sideSize weight parentSize active positive largeSide rowMass nonneg symm y)
    _ = (endpoints.card : ℝ) * 16 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h : (endpoints.card : ℝ) ≤ 2 := by exact_mod_cast readEndpoints_card_le old regular partner involutive i
      linarith only [h]

theorem linearEntry_le_eight_over_size (involutive : Function.Involutive partner) (s : ℝ) (sPos : 0 < s)
    (positive : ∀ a b, 0 < sideSize a b)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (largeParent : ∀ a, active a → s ≤ parentSize a)
    (weightBound : ∀ x y, weight x y ≤ 1) (r : V × Bool) (hr : r ∈ linearRows G parent active)
    (i : Coin (G := G) (D := D)) :
    linearEntry old regular partner parent sideSize weight r i ≤ 8 / s := by
  let endpoints := readEndpoints old regular partner i
  have hActive := (mem_linearRows parent active r).mp hr
  have hS := (largeParent _ hActive).trans (largeSide _ hActive r.2)
  have hCoef (y : V) : linearCoeff parent sideSize weight r y ≤ 4 / s := by
    unfold linearCoeff
    split
    · apply (div_le_iff₀ (positive _ _)).mpr
      have hOne : (1 : ℝ) ≤ 4 / s * sideSize (parent r.1) r.2 := by
        calc
          _ ≤ (4 * sideSize (parent r.1) r.2) / s := (le_div_iff₀ sPos).mpr (by simpa using hS)
          _ = _ := by ring
      exact (weightBound _ _).trans hOne
    · exact div_nonneg (by norm_num) sPos.le
  change (∑ y ∈ endpoints, linearCoeff parent sideSize weight r y) ≤ _
  calc
    _ ≤ ∑ _ ∈ endpoints, (4 / s : ℝ) := Finset.sum_le_sum (fun y _ => hCoef y)
    _ = (endpoints.card : ℝ) * (4 / s) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (4 / s) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast readEndpoints_card_le old regular partner involutive i) (by positivity)
    _ = _ := by ring

end
end WeakTotalColoring.PaletteAveraging
