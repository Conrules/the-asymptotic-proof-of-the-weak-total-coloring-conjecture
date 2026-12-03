import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import WeakTotalColoringMathlib.OccupancyPotential

namespace WeakTotalColoring.OccupancyPotential

open scoped Classical BigOperators

noncomputable section

universe u v

variable {A : Type u} {K : Type v} [Field K]

/-- Occupancy potential on an arbitrary set of active leaves. The
offset counts certain leaves already assigned the color. -/
def rowMoment (p : A → K) (row : Finset A) (offset : Nat) : K :=
  ∑ s ∈ row.powerset, ((∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i)) / (offset + s.card + 1)

theorem rowMoment_univ [Fintype A] (p : A → K) : rowMoment p Finset.univ 0 = potential p := by
  simp [rowMoment, potential, selectionWeight, Finset.compl_eq_univ_sdiff]

theorem rowMoment_insert (p : A → K) (row : Finset A) (offset : Nat) {a : A} (ha : a ∉ row) :
    rowMoment p (insert a row) offset =
      (1 - p a) * rowMoment p row offset + p a * rowMoment p row (offset + 1) := by
  simp only [rowMoment, Finset.sum_powerset_insert ha, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro s hs
    have ht : a ∉ s := fun ht => ha (Finset.mem_powerset.mp hs ht)
    have hdiff : insert a row \ s = insert a (row \ s) := by
      ext i
      by_cases eq : i = a
      · subst i; simp [ht]
      · simp [eq]
    rw [hdiff, Finset.prod_insert (fun h => ha (Finset.mem_sdiff.mp h).1)]
    ring
  · apply Finset.sum_congr rfl
    intro s hs
    have ht : a ∉ s := fun ht => ha (Finset.mem_powerset.mp hs ht)
    have hdiff : insert a row \ insert a s = row \ s := by
      ext i
      by_cases eq : i = a
      · subst i; simp [ha]
      · simp [eq]
    rw [hdiff, Finset.prod_insert ht, Finset.card_insert_of_notMem ht]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

theorem rowMoment_congr (p q : A → K) (row : Finset A) (offset : Nat)
    (agree : ∀ i ∈ row, p i = q i) : rowMoment p row offset = rowMoment q row offset := by
  unfold rowMoment
  apply Finset.sum_congr rfl
  intro s hs
  have selected : (∏ i ∈ s, p i) = ∏ i ∈ s, q i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact agree i (Finset.mem_powerset.mp hs hi)
  have unselected : (∏ i ∈ row \ s, (1 - p i)) = ∏ i ∈ row \ s, (1 - q i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [agree i (Finset.mem_sdiff.mp hi).1]
  rw [selected, unselected]

theorem rowMoment_filter (p : A → K) (row : Finset A) (offset : Nat) (keep : A → Prop)
    [DecidablePred keep] :
    rowMoment (fun i => if keep i then p i else 0) row offset = rowMoment p (row.filter keep) offset := by
  induction row using Finset.induction_on generalizing offset with
  | empty => simp [rowMoment]
  | @insert a row ha ih =>
    rw [rowMoment_insert _ _ _ ha, Finset.filter_insert]
    by_cases yes : keep a
    · simp only [yes, if_true]
      rw [rowMoment_insert _ _ _ (fun h => ha (Finset.mem_filter.mp h).1), ih, ih]
    · simp [yes, ih]

theorem rowMoment_indicator [Fintype A] (row selected : Finset A) :
    rowMoment (K := K) (fun i => if i ∈ selected then 1 else 0) row 0 =
      1 / ((row ∩ selected).card + 1) := by
  have filtered : (Finset.univ.filter fun i => i ∈ row) = row := Finset.filter_univ_mem row
  rw [← filtered, ← rowMoment_filter, rowMoment_univ, filtered]
  have indicators : (fun i : A => if i ∈ row then (if i ∈ selected then (1 : K) else 0) else 0) =
      fun i => if i ∈ row ∩ selected then 1 else 0 := by
    funext i
    by_cases hRow : i ∈ row <;> by_cases hSelected : i ∈ selected <;> simp [hRow, hSelected]
  rw [indicators]
  exact potential_indicator (row ∩ selected)

theorem rowMoment_indicator_filter (row : Finset A) (chosen : A → Prop) [DecidablePred chosen] (offset : Nat) :
    rowMoment (K := K) (fun i => if chosen i then 1 else 0) row offset =
      1 / (offset + (row.filter chosen).card + 1) := by
  induction row using Finset.induction_on generalizing offset with
  | empty => simp [rowMoment]
  | @insert a row ha ih =>
    rw [rowMoment_insert _ _ _ ha, Finset.filter_insert]
    by_cases yes : chosen a
    · have out : a ∉ row.filter chosen := fun present => ha (Finset.mem_filter.mp present).1
      simp only [yes, if_true, sub_self, zero_mul, one_mul, zero_add, ih, Finset.card_insert_of_notMem out,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp [yes, ih]

section Ordered

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem rowMoment_nonneg (p : A → R) (row : Finset A) (offset : Nat)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) : 0 ≤ rowMoment p row offset := by
  apply Finset.sum_nonneg
  intro s _
  have hweight : 0 ≤ (∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hp i))
    (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hp' i)))
  exact div_nonneg hweight (by positivity)

theorem rowMoment_le_one (p : A → R) (row : Finset A) (offset : Nat)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) : rowMoment p row offset ≤ 1 := by
  induction row using Finset.induction_on generalizing offset with
  | empty =>
    simp only [rowMoment, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.cast_zero,
      Finset.prod_empty, Finset.empty_sdiff, mul_one, add_zero]
    exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  | @insert a row ha ih =>
    rw [rowMoment_insert _ _ _ ha]
    calc
      _ ≤ (1 - p a) * 1 + p a * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hp' a)))
        (mul_le_mul_of_nonneg_left (ih _) (hp a))
      _ = _ := by ring

theorem rowMoment_offset_le (p : A → R) (row : Finset A) {offset offset' : Nat}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (h : offset ≤ offset') :
    rowMoment p row offset' ≤ rowMoment p row offset := by
  unfold rowMoment
  apply Finset.sum_le_sum
  intro s _
  have hweight : 0 ≤ (∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hp i))
    (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hp' i)))
  apply div_le_div_of_nonneg_left hweight (by positivity)
  gcongr

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_row_selectionWeight (p : A → R) (row : Finset A) :
    (∑ s ∈ row.powerset, (∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i)) = 1 := by
  rw [← Finset.prod_add]
  simp

private theorem rowMoment_offset_fall_eq (p : A → R) (row : Finset A) (k : Nat) :
    rowMoment p row k - rowMoment p row (k + 1) =
      ∑ s ∈ row.powerset, ((∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i)) /
        ((k + s.card + 1) * (k + s.card + 2)) := by
  rw [rowMoment, rowMoment, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let v := (∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i)
  let d : R := (k : R) + (s.card : R) + 1
  have dp : 0 < d := by dsimp [d]; positivity
  have dp' : 0 < d + 1 := by positivity
  have denom : (↑(k + 1) : R) + ↑s.card + 1 = d + 1 := by simp only [Nat.cast_add, Nat.cast_one, d]; ring
  have denom' : (k : R) + ↑s.card + 2 = d + 1 := by dsimp [d]; ring
  change v / d - v / (↑(k + 1) + ↑s.card + 1) = v / (d * (↑k + ↑s.card + 2))
  rw [denom, denom']
  field_simp [dp.ne', dp'.ne']
  ring

/-- The loss due to one certain added leaf lies between zero and one half. -/
theorem rowMoment_offset_fall_le_half (p : A → R) (row : Finset A) (k : Nat)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    rowMoment p row k - rowMoment p row (k + 1) ≤ 1 / 2 := by
  rw [rowMoment_offset_fall_eq]
  calc
    _ ≤ ∑ s ∈ row.powerset, ((∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i)) / 2 := by
      apply Finset.sum_le_sum
      intro s _
      have hw : 0 ≤ (∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i) :=
        mul_nonneg (Finset.prod_nonneg (fun i _ => hp i))
          (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hp' i)))
      apply div_le_div_of_nonneg_left hw (by positivity)
      have h₀ : (1 : R) ≤ (k : R) + ↑s.card + 1 := le_add_of_nonneg_left (by positivity)
      have h₁ : (2 : R) ≤ (k : R) + ↑s.card + 2 := le_add_of_nonneg_left (by positivity)
      simpa using mul_le_mul h₀ h₁ (by positivity : (0 : R) ≤ 2) (by positivity : 0 ≤ (k : R) + ↑s.card + 1)
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_row_selectionWeight]

theorem rowMoment_offset_fall_antitone (p : A → R) (row : Finset A) {k l : Nat}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (h : k ≤ l) :
    rowMoment p row l - rowMoment p row (l + 1) ≤ rowMoment p row k - rowMoment p row (k + 1) := by
  rw [rowMoment_offset_fall_eq, rowMoment_offset_fall_eq]
  apply Finset.sum_le_sum
  intro s _
  have hw : 0 ≤ (∏ i ∈ s, p i) * ∏ i ∈ row \ s, (1 - p i) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hp i))
      (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hp' i)))
  apply div_le_div_of_nonneg_left hw (by positivity)
  have hc : (k : R) ≤ (l : R) := Nat.cast_le.mpr h
  gcongr

/-- Removing a leaf other than the distinguished one only increases
its share, even before the color assignment is fixed. -/
theorem rowMoment_drop_le (p : A → R) (row : Finset A) (offset : Nat) {a : A} (ha : a ∉ row)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    rowMoment p (insert a row) offset ≤ rowMoment p row offset := by
  rw [rowMoment_insert _ _ _ ha]
  calc
    _ ≤ (1 - p a) * rowMoment p row offset + p a * rowMoment p row offset := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (rowMoment_offset_le p row hp hp' (Nat.le_succ _)) (hp a)
    _ = _ := by ring

theorem rowMoment_le_of_subset (p : A → R) (small large : Finset A) (offset : Nat)
    (inclusion : small ⊆ large) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    rowMoment p large offset ≤ rowMoment p small offset := by
  induction large using Finset.induction_on generalizing small offset with
  | empty => rw [Finset.subset_empty.mp inclusion]
  | @insert a large ha ih =>
    by_cases hSmall : a ∈ small
    · have hSub : small.erase a ⊆ large := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (inclusion hx'.2)).resolve_left hx'.1
      rw [← Finset.insert_erase hSmall, rowMoment_insert _ _ _ ha,
        rowMoment_insert _ _ _ (Finset.notMem_erase a small)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ hSub) (sub_nonneg.mpr (hp' a)))
        (mul_le_mul_of_nonneg_left (ih _ _ hSub) (hp a))
    · have hSub : small ⊆ large := by
        intro x hx
        exact (Finset.mem_insert.mp (inclusion hx)).resolve_left (fun eq => hSmall (eq ▸ hx))
      exact (rowMoment_drop_le p large offset ha hp hp').trans (ih _ _ hSub)

theorem rowMoment_antitone (p q : A → R) (row : Finset A) (offset : Nat)
    (hp : ∀ i, 0 ≤ p i) (hq' : ∀ i, q i ≤ 1) (compare : ∀ i, p i ≤ q i) :
    rowMoment q row offset ≤ rowMoment p row offset := by
  have hp' : ∀ i, p i ≤ 1 := fun i => (compare i).trans (hq' i)
  have hq : ∀ i, 0 ≤ q i := fun i => (hp i).trans (compare i)
  induction row using Finset.induction_on generalizing offset with
  | empty => simp [rowMoment]
  | @insert a row ha ih =>
    rw [rowMoment_insert _ _ _ ha, rowMoment_insert _ _ _ ha]
    calc
      _ ≤ (1 - q a) * rowMoment p row offset + q a * rowMoment p row (offset + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hq' a)))
          (mul_le_mul_of_nonneg_left (ih _) (hq a))
      _ ≤ _ := by
        have drop := rowMoment_offset_le p row hp hp' (Nat.le_succ offset)
        nlinarith only [mul_nonneg (sub_nonneg.mpr (compare a)) (sub_nonneg.mpr drop)]

/-- Changing the retention probabilities changes the potential by
at most the sum of the absolute probability changes on the row. -/
theorem abs_rowMoment_sub_le (p q : A → R) (row : Finset A) (offset : Nat)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp' : ∀ i, p i ≤ 1) (hq' : ∀ i, q i ≤ 1) :
    |rowMoment p row offset - rowMoment q row offset| ≤ ∑ i ∈ row, |p i - q i| := by
  induction row using Finset.induction_on generalizing offset with
  | empty => simp [rowMoment]
  | @insert a row ha ih =>
    rw [rowMoment_insert _ _ _ ha, rowMoment_insert _ _ _ ha, Finset.sum_insert ha]
    let p₀ := rowMoment p row offset
    let p₁ := rowMoment p row (offset + 1)
    let q₀ := rowMoment q row offset
    let q₁ := rowMoment q row (offset + 1)
    let error := ∑ i ∈ row, |p i - q i|
    have qRange : |q₁ - q₀| ≤ 1 := abs_le.mpr
      ⟨by linarith [rowMoment_nonneg q row (offset + 1) hq hq', rowMoment_le_one q row offset hq hq'],
       by linarith [rowMoment_le_one q row (offset + 1) hq hq', rowMoment_nonneg q row offset hq hq']⟩
    have x := ih offset
    have y := ih (offset + 1)
    change |(1 - p a) * p₀ + p a * p₁ - ((1 - q a) * q₀ + q a * q₁)| ≤ |p a - q a| + error
    calc
      _ = |((1 - p a) * (p₀ - q₀) + p a * (p₁ - q₁)) + (p a - q a) * (q₁ - q₀)| := by congr 1; ring
      _ ≤ |(1 - p a) * (p₀ - q₀)| + |p a * (p₁ - q₁)| + |(p a - q a) * (q₁ - q₀)| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (1 - p a) * error + p a * error + |p a - q a| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hp' a)), abs_of_nonneg (hp a)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left x (sub_nonneg.mpr (hp' a)))
          (mul_le_mul_of_nonneg_left y (hp a))) (mul_le_of_le_one_right (abs_nonneg _) qRange)
      _ = _ := by ring

end Ordered

end

end WeakTotalColoring.OccupancyPotential
