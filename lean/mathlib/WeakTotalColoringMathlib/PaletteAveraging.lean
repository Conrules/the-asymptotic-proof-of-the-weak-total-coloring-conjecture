import Mathlib.Data.Fin.Rev
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators

variable {n : ℕ}

structure Round (n : ℕ) where
  partner : Equiv.Perm (Fin n)
  involutive : Function.Involutive partner

def average (round : Round n) (f : Fin n → Rat) (i : Fin n) : Rat :=
  (f i + f (round.partner i)) / 2

private theorem exists_sorting_perm (f : Fin n → Rat) :
    ∃ perm : Equiv.Perm (Fin n), Monotone (f ∘ perm) := by
  let compare (a b : Fin n) := decide (f a ≤ f b)
  let row := (List.finRange n).mergeSort compare
  have perm : row.Perm (List.finRange n) := List.mergeSort_perm _ _
  have len : row.length = n := perm.length_eq.trans List.length_finRange
  have nodup : row.Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  let index (i : Fin n) : Fin row.length := ⟨i.val, len.symm ▸ i.isLt⟩
  let color (i : Fin n) := row.get (index i)
  have inj : Function.Injective color := by
    intro i j eq
    have hEq : index i = index j := nodup.get_inj_iff.mp eq
    have hValue := congrArg (fun i : Fin row.length => i.val) hEq
    exact Fin.ext hValue
  let result := Equiv.ofBijective color ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨result, ?_⟩
  have hSort : row.Pairwise (fun a b => compare a b = true) := List.pairwise_mergeSort
    (fun _ _ _ hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b => by
      rcases le_total (f a) (f b) with h | h
      · simp [h]
      · simp [h])
    (List.finRange n)
  intro i j h
  rcases lt_or_eq_of_le h with hlt | rfl
  · have hi : index i < index j := hlt
    exact of_decide_eq_true (hSort.rel_get_of_lt hi)
  · exact le_rfl

/-- Pairing the smallest and largest entries, and so on, contracts the
maximum pairwise difference by one half. The median is fixed when the
palette has an odd number of colors. -/
theorem exists_halving_round (f : Fin n → Rat) (width : Rat)
    (bounds : ∀ a b, |f a - f b| ≤ width) :
    ∃ r : Round n, ∀ a b, |average r f a - average r f b| ≤ width / 2 := by
  obtain ⟨perm, order⟩ := exists_sorting_perm f
  let partner := (perm.symm.trans Fin.revPerm).trans perm
  let round : Round n := ⟨partner, by
    intro i
    change perm ((perm.symm (perm (perm.symm i).rev)).rev) = i
    simp⟩
  refine ⟨round, ?_⟩
  have hSorted (a b : Fin n) (hab : a ≤ b) :
      |average round f (perm a) - average round f (perm b)| ≤ width / 2 := by
    have hv := order hab
    have hu := order (Fin.rev_le_rev.mpr hab)
    have h₁ := (abs_le.mp (bounds (perm a) (perm b))).1
    have h₂ := (abs_le.mp (bounds (perm a.rev) (perm b.rev))).2
    change f (perm a) ≤ f (perm b) at hv
    change f (perm b.rev) ≤ f (perm a.rev) at hu
    unfold average
    have hPartner (x : Fin n) : round.partner (perm x) = perm x.rev := by
      change perm (perm.symm (perm x)).rev = _
      rw [Equiv.symm_apply_apply]
    rw [hPartner, hPartner]
    apply abs_le.mpr
    constructor <;> linarith only [hv, hu, h₁, h₂]
  intro a b
  obtain ⟨i, rfl⟩ := perm.surjective a
  obtain ⟨j, rfl⟩ := perm.surjective b
  rcases le_total i j with h | h
  · exact hSorted i j h
  · rw [abs_sub_comm]
    exact hSorted j i h

theorem average_sum (r : Round n) (f : Fin n → Rat) :
    (∑ i, average r f i) = ∑ i, f i := by
  have hp : (∑ i, f (r.partner i)) = ∑ i, f i := Equiv.sum_comp r.partner f
  calc
    _ = (∑ i, (f i + f (r.partner i))) / 2 := by simp only [average, div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by rw [Finset.sum_add_distrib, hp]; ring

theorem average_unit (r : Round n) (f : Fin n → Rat) (unit : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∀ i, 0 ≤ average r f i ∧ average r f i ≤ 1 := by
  intro i
  have h := unit i
  have h' := unit (r.partner i)
  unfold average
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

def averageSchedule : List (Round n) → (Fin n → Rat) → Fin n → Rat
  | [], f => f
  | r :: tail, f => averageSchedule tail (average r f)

theorem averageSchedule_sum (rounds : List (Round n)) (f : Fin n → Rat) :
    (∑ i, averageSchedule rounds f i) = ∑ i, f i := by
  induction rounds generalizing f with
  | nil => rfl
  | cons r tail ih => exact (ih (average r f)).trans (average_sum r f)

theorem averageSchedule_unit (rounds : List (Round n)) (f : Fin n → Rat) (unit : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∀ i, 0 ≤ averageSchedule rounds f i ∧ averageSchedule rounds f i ≤ 1 := by
  induction rounds generalizing f with
  | nil => exact unit
  | cons r tail ih => exact ih _ (average_unit r f unit)

theorem exists_averaging_schedule (rounds : ℕ) (f : Fin n → Rat) (width : Rat)
    (bounds : ∀ a b, |f a - f b| ≤ width) :
    ∃ schedule : List (Round n), schedule.length = rounds ∧
      ∀ a b, |averageSchedule schedule f a - averageSchedule schedule f b| ≤ width / (2 : Rat) ^ rounds := by
  induction rounds generalizing f width with
  | zero => exact ⟨[], rfl, fun a b => by simpa [averageSchedule] using bounds a b⟩
  | succ r ih =>
    obtain ⟨first, hFirst⟩ := exists_halving_round f width bounds
    obtain ⟨rest, hLen, hRest⟩ := ih (average first f) (width / 2) hFirst
    refine ⟨first :: rest, by simp [hLen], fun a b => ?_⟩
    change |averageSchedule rest (average first f) a - averageSchedule rest (average first f) b| ≤ _
    rw [pow_succ, show (2 : Rat) ^ r * 2 = 2 * (2 : Rat) ^ r by ring, div_mul_eq_div_div]
    exact hRest a b

theorem value_near_mean (positive : 0 < n) (f : Fin n → Rat) (width : Rat)
    (bounds : ∀ a b, |f a - f b| ≤ width) (i : Fin n) :
    |f i - (∑ j, f j) / (n : Rat)| ≤ width := by
  have hn : 0 < (n : Rat) := by exact_mod_cast positive
  have hLeft : (∑ _ : Fin n, (f i - width)) ≤ ∑ j, f j := Finset.sum_le_sum (fun j _ => by
    have h := (abs_le.mp (bounds i j)).2
    linarith only [h])
  have hRight : (∑ j, f j) ≤ ∑ _ : Fin n, (f i + width) := Finset.sum_le_sum (fun j _ => by
    have h := (abs_le.mp (bounds i j)).1
    linarith only [h])
  have h₁ : f i - width ≤ (∑ j, f j) / (n : Rat) := (le_div_iff₀ hn).mpr (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hLeft)
  have h₂ : (∑ j, f j) / (n : Rat) ≤ f i + width := (div_le_iff₀ hn).mpr (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hRight)
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

/-- Averaging the indicator of either child in a split gives its
probability vector when the corresponding rounds are used in reverse order. -/
theorem exists_child_averaging_schedule (positive : 0 < n) (child : Finset (Fin n)) (rounds : ℕ) :
    ∃ schedule : List (Round n), schedule.length = rounds ∧
      ∀ i, |averageSchedule schedule (fun j => if j ∈ child then 1 else 0) i - (child.card : Rat) / (n : Rat)| ≤
        1 / (2 : Rat) ^ rounds := by
  let f (j : Fin n) : Rat := if j ∈ child then 1 else 0
  have hWidth (a b : Fin n) : |f a - f b| ≤ 1 := by
    by_cases ha : a ∈ child <;> by_cases hb : b ∈ child <;> norm_num [f, ha, hb]
  obtain ⟨schedule, hLen, hErr⟩ := exists_averaging_schedule rounds f 1 hWidth
  refine ⟨schedule, hLen, fun i => ?_⟩
  have h := value_near_mean positive (averageSchedule schedule f) _ hErr i
  rw [averageSchedule_sum] at h
  have hSum : (∑ j, f j) = (child.card : Rat) := by
    dsimp [f]
    rw [← Finset.sum_filter]
    simp
  rw [hSum] at h
  exact h

end
end WeakTotalColoring.PaletteAveraging
