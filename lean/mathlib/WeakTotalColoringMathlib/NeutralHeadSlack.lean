import WeakTotalColoringMathlib.OccupancyPotential
import WeakTotalColoringMathlib.RationalRealProbability
import WeakTotalColoringMathlib.Talagrand

namespace WeakTotalColoring.NeutralSelection

open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {Ω : Type w} [DecidableEq V] [DecidableEq C]

/-- The cells that share a fixed old head form a matching between the
current rows and columns. -/
structure HeadMatching (rows : Finset V) (colors : Finset C) where
  cells : Finset (V × C)
  inside : cells ⊆ rows ×ˢ colors
  rowInjective : Set.InjOn Prod.fst (cells : Set (V × C))
  colorInjective : Set.InjOn Prod.snd (cells : Set (V × C))

namespace HeadMatching

variable {rows : Finset V} {colors : Finset C} (head : HeadMatching rows colors)

def survivors (rowSelected : V → Ω → Bool) (colorSelected : C → Ω → Bool) (bits : Ω) : Nat :=
  (head.cells.filter fun cell => !(rowSelected cell.1 bits || colorSelected cell.2 bits)).card

private theorem cell_expectation (P : FiniteProbability Ω) (a b : Ω → Bool) :
    P.toReal.expectation (fun w => if !(a w || b w) then (1:ℝ) else 0) =
      1 - (P.mass a : ℝ) - (P.mass b : ℝ) + (P.mass (fun w => a w && b w) : ℝ) := by
  have eq : (fun w => if !(a w || b w) then (1:ℝ) else 0) =
      fun w => (1:ℝ) - (if a w then 1 else 0) - (if b w then 1 else 0) +
        (if a w && b w then 1 else 0) := by
    funext w
    cases a w <;> cases b w <;> norm_num
  rw [eq, RealFiniteProbability.expectation_add, Talagrand.expectation_sub,
    Talagrand.expectation_sub, RealFiniteProbability.expectation_const]
  simp only [FiniteProbability.expectation_toReal_indicator]

omit [DecidableEq C] [DecidableEq V] in
private theorem projection_lower {A : Type u} {K : Type v} [DecidableEq K]
    (s : Finset A) (target : Finset K) (project : A → K) (into : ∀ x ∈ s, project x ∈ target)
    (injective : Set.InjOn project (s : Set A)) (r : K → ℝ) (cap total : ℝ)
    (perKey : ∀ k ∈ target, r k ≤ cap) (sum : (∑ k ∈ target, r k) = total) :
    total - cap*((target.card : ℝ)-s.card) ≤ ∑ x ∈ s, r (project x) := by
  let image := s.image project
  have sub : image ⊆ target := Finset.image_subset_iff.mpr into
  have card : image.card = s.card := Finset.card_image_of_injOn injective
  have outside : ((target \ image).card : ℝ) = (target.card : ℝ)-s.card := by
    have c := Finset.card_sdiff_add_card_eq_card sub
    have cast : ((target \ image).card : ℝ) + (image.card : ℝ) = (target.card : ℝ) := by exact_mod_cast c
    rw [card] at cast
    linarith only [cast]
  have part : (∑ k ∈ target \ image, r k) + (∑ x ∈ s, r (project x)) = total := by
    rw [← Finset.sum_image (fun _ hx _ hy eq => injective hx hy eq), Finset.sum_sdiff sub, sum]
  have beyond : (∑ k ∈ target \ image, r k) ≤ cap*((target.card : ℝ)-s.card) := by
    calc
      _ ≤ ∑ _ ∈ target \ image, cap := Finset.sum_le_sum (fun k here => perKey k (Finset.mem_sdiff.mp here).1)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, outside, mul_comm]
  linarith only [part,beyond]

/-- The exact neutral-removal slack bound for a fixed head. The row and
column laws need only be independent on the cells containing that head. -/
theorem expected_survivors_le (balanced : colors.card = rows.card) (P : FiniteProbability Ω)
    (rowSelected : V → Ω → Bool) (colorSelected : C → Ω → Bool)
    (p q μ : ℝ) (q0 : 0 ≤ q)
    (rowBound : ∀ x ∈ rows, (P.mass (rowSelected x) : ℝ) ≤ p)
    (colorBound : ∀ c ∈ colors, (P.mass (colorSelected c) : ℝ) ≤ q)
    (rowTotal : (∑ x ∈ rows, (P.mass (rowSelected x) : ℝ)) = μ)
    (colorTotal : (∑ c ∈ colors, (P.mass (colorSelected c) : ℝ)) = μ)
    (independent : ∀ cell ∈ head.cells, (P.mass (fun w => rowSelected cell.1 w && colorSelected cell.2 w) : ℝ) =
      (P.mass (rowSelected cell.1) : ℝ)*(P.mass (colorSelected cell.2) : ℝ)) :
    P.toReal.expectation (fun w => (head.survivors rowSelected colorSelected w : ℝ)) ≤
      (rows.card : ℝ)-(2-q)*μ-(1-(p+q))*((rows.card : ℝ)-head.cells.card) := by
  let rowMass := fun x => (P.mass (rowSelected x) : ℝ)
  let colorMass := fun c => (P.mass (colorSelected c) : ℝ)
  let joint := fun cell : V × C => (P.mass (fun w => rowSelected cell.1 w && colorSelected cell.2 w) : ℝ)
  have rowOf (e : V × C) (inside : e ∈ head.cells) : e.1 ∈ rows :=
    (Finset.mem_product.mp (head.inside inside)).1
  have colorOf (e : V × C) (inside : e ∈ head.cells) : e.2 ∈ colors :=
    (Finset.mem_product.mp (head.inside inside)).2
  have lowerRow := projection_lower head.cells rows Prod.fst rowOf head.rowInjective rowMass p μ rowBound rowTotal
  have lowerColor := projection_lower head.cells colors Prod.snd colorOf head.colorInjective colorMass q μ
    colorBound colorTotal
  rw [balanced] at lowerColor
  have upperRow : (∑ e ∈ head.cells, rowMass e.1) ≤ μ := by
    rw [← Finset.sum_image (fun _ hx _ hy eq => head.rowInjective hx hy eq), ← rowTotal]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr rowOf)
    intro x _ _
    change 0 ≤ (P.mass (rowSelected x) : ℝ)
    exact_mod_cast FiniteProbability.mass_nonneg P (rowSelected x)
  have jointBound : (∑ e ∈ head.cells, joint e) ≤ q*μ := by
    calc
      _ ≤ ∑ e ∈ head.cells, q*rowMass e.1 := by
        apply Finset.sum_le_sum
        intro e he
        rw [show joint e = rowMass e.1 * colorMass e.2 from independent e he, mul_comm]
        apply mul_le_mul_of_nonneg_right (colorBound e.2 (colorOf e he))
        change 0 ≤ (P.mass (rowSelected e.1) : ℝ)
        exact_mod_cast FiniteProbability.mass_nonneg P (rowSelected e.1)
      _ = q*(∑ e ∈ head.cells, rowMass e.1) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left upperRow q0
  have split (w : Ω) : (head.survivors rowSelected colorSelected w : ℝ) =
      ∑ cell ∈ head.cells, if !(rowSelected cell.1 w || colorSelected cell.2 w) then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [survivors]
  simp_rw [split, OccupancyPotential.expectation_sum, cell_expectation]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (head.cells.card:ℝ)-(∑ e ∈ head.cells, rowMass e.1) -
    (∑ e ∈ head.cells, colorMass e.2) + (∑ e ∈ head.cells, joint e) ≤ _
  calc
    _ ≤ (head.cells.card:ℝ)-(μ-p*((rows.card:ℝ)-head.cells.card)) -
        (μ-q*((rows.card:ℝ)-head.cells.card)) + q*μ := by linarith only [lowerRow, lowerColor, jointBound]
    _ = _ := by ring

end HeadMatching

end
end WeakTotalColoring.NeutralSelection
