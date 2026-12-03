import WeakTotalColoringMathlib.KempeSplitMoments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))

def readEndpoints (i : Coin (G := G) (D := D)) : Finset V :=
  (MixingPotentials.endpoints old regular partner i).toFinset

theorem mem_readEndpoints (i : Coin (G := G) (D := D)) (x : V) :
    x ∈ readEndpoints old regular partner i ↔ coinAt old regular partner x = i ∧ moves old regular partner x := by
  rw [readEndpoints, List.mem_toFinset, MixingPotentials.mem_endpoints]
  exact Iff.rfl

theorem readEndpoints_card_le (involutive : Function.Involutive partner) (i : Coin (G := G) (D := D)) :
    (readEndpoints old regular partner i).card ≤ 2 :=
  (List.toFinset_card_le _).trans (MixingPotentials.endpoints_length_le_two _ _ _ involutive i)

theorem readEndpoints_eq_filter (i : Coin (G := G) (D := D)) :
    readEndpoints old regular partner i =
      G.vertices.toFinset.filter (fun x => x ∈ readEndpoints old regular partner i) := by
  ext x
  simp [G.mem_vertices]

theorem nextValue_oscillation (after : Fin (D + 1) → ℝ) (unit : ∀ c, 0 ≤ after c ∧ after c ≤ 1)
    (i : Coin (G := G) (D := D)) (x : V) (a b : Coin (G := G) (D := D) → Bool)
    (same : ∀ j ≠ i, a j = b j) :
    nextValue old regular partner after x a ≤ nextValue old regular partner after x b +
      (if x ∈ readEndpoints old regular partner i then 1 else 0) := by
  by_cases used : x ∈ readEndpoints old regular partner i
  · have hUpper : nextValue old regular partner after x a ≤ 1 := (unit _).2
    have hLower : 0 ≤ nextValue old regular partner after x b := (unit _).1
    rw [if_pos used]
    linarith only [hUpper,hLower]
  · rw [if_neg used, add_zero]
    apply le_of_eq
    by_cases hMove : moves old regular partner x
    · have hIndex : coinAt old regular partner x ≠ i := fun eq =>
        used ((mem_readEndpoints old regular partner i x).mpr ⟨eq,hMove⟩)
      exact congrArg (bitValue old regular partner after x) (same _ hIndex)
    · have he : partner (old.missingColor regular x) = old.missingColor regular x := of_not_not hMove
      simp [nextValue, bitValue, he]

def sameParent (G : Graph V) (parent : V → A) (x : V) : Finset V :=
  G.vertices.toFinset.filter (fun y => parent y = parent x)

theorem mem_sameParent (parent : V → A) (x y : V) :
    y ∈ sameParent G parent x ↔ parent y = parent x := by
  simp [sameParent, G.mem_vertices]

def linearRows (G : Graph V) (parent : V → A) (active : A → Prop) : Finset (V × Bool) :=
  (G.vertices.toFinset.filter (fun x => active (parent x))).product Finset.univ

theorem mem_linearRows (parent : V → A) (active : A → Prop) (r : V × Bool) :
    r ∈ linearRows G parent active ↔ active (parent r.1) := by
  simp [linearRows, G.mem_vertices]

variable (parent : V → A) (sideSize : A → Bool → ℝ) (weight : V → V → ℝ)

def linearCoeff (r : V × Bool) (y : V) : ℝ :=
  if parent y = parent r.1 then weight r.1 y / sideSize (parent r.1) r.2 else 0

def linearStatistic (after : Bool → Fin (D + 1) → ℝ) (r : V × Bool)
    (bits : Coin (G := G) (D := D) → Bool) : ℝ :=
  ∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize weight r y *
    nextValue old regular partner (after r.2) y bits

def linearEntry (r : V × Bool) (i : Coin (G := G) (D := D)) : ℝ :=
  ∑ y ∈ readEndpoints old regular partner i, linearCoeff parent sideSize weight r y

omit [DecidableEq V] in
theorem linearCoeff_nonneg (r : V × Bool) (y : V) (positive : 0 < sideSize (parent r.1) r.2)
    (nonneg : ∀ x y, 0 ≤ weight x y) : 0 ≤ linearCoeff parent sideSize weight r y := by
  unfold linearCoeff
  split
  · exact div_nonneg (nonneg _ _) positive.le
  · exact le_rfl

theorem linearEntry_eq_sum_indicator (r : V × Bool) (i : Coin (G := G) (D := D)) :
    linearEntry old regular partner parent sideSize weight r i =
      ∑ y ∈ G.vertices.toFinset,
        (if y ∈ readEndpoints old regular partner i then linearCoeff parent sideSize weight r y else 0) := by
  rw [linearEntry, ← Finset.sum_filter, ← readEndpoints_eq_filter]

theorem linearStatistic_oscillation (after : Bool → Fin (D + 1) → ℝ)
    (unit : ∀ b c, 0 ≤ after b c ∧ after b c ≤ 1)
    (positive : ∀ r : V × Bool, 0 < sideSize (parent r.1) r.2) (nonneg : ∀ x y, 0 ≤ weight x y)
    (r : V × Bool) (i : Coin (G := G) (D := D)) (a b : Coin (G := G) (D := D) → Bool)
    (same : ∀ j ≠ i, a j = b j) :
    linearStatistic old regular partner parent sideSize weight after r a ≤
      linearStatistic old regular partner parent sideSize weight after r b +
        linearEntry old regular partner parent sideSize weight r i := by
  rw [linearEntry_eq_sum_indicator]
  unfold linearStatistic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have h := mul_le_mul_of_nonneg_left (nextValue_oscillation old regular partner (after r.2) (unit r.2) i y a b same)
    (linearCoeff_nonneg parent sideSize weight r y (positive r) nonneg)
  simpa only [mul_add, mul_ite, mul_one, mul_zero] using h

theorem linearStatistic_expectation (after : Bool → Fin (D + 1) → ℝ) (r : V × Bool) :
    (realLaw G D).expectation (linearStatistic old regular partner parent sideSize weight after r) =
      ∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize weight r y *
        priorValue old regular partner (after r.2) y := by
  let f (y : V) (bits : Coin (G := G) (D := D) → Bool) :=
    linearCoeff parent sideSize weight r y * nextValue old regular partner (after r.2) y bits
  have hSum (s : Finset V) :
      (realLaw G D).expectation (fun b => ∑ y ∈ s, f y b) = ∑ y ∈ s, (realLaw G D).expectation (f y) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha, expectation_add, ih]
  change (realLaw G D).expectation (fun b => ∑ y ∈ G.vertices.toFinset, f y b) = _
  rw [hSum]
  apply Finset.sum_congr rfl
  intro y _
  change (realLaw G D).expectation (fun bits => linearCoeff parent sideSize weight r y *
    nextValue old regular partner (after r.2) y bits) = _
  rw [expectation_mul, nextValue_expectation]

end
end WeakTotalColoring.PaletteAveraging
