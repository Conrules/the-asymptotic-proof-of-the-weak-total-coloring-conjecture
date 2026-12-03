import WeakTotalColoring.Conditioning
import WeakTotalColoring.Options
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace WeakTotalColoring.FiniteProbability

open scoped Classical BigOperators

noncomputable section

universe u v

variable {Ω : Type u} {A : Type v}

/-- Resample a draw from the conditioned law precisely when the
original draw fails the admissibility test. -/
def resampleIfRejected (P : FiniteProbability Ω) (test : Ω → Bool)
    (positive : 0 < P.mass test) : FiniteProbability (Ω × Ω) :=
  P.bind fun x => if test x then point (x,x) else (P.condition test positive).map fun y => (x,y)

theorem resample_first (P : FiniteProbability Ω) (test : Ω → Bool)
    (positive : 0 < P.mass test) (f : Ω → ℚ) :
    (resampleIfRejected P test positive).expectation (fun x => f x.1) = P.expectation f := by
  unfold resampleIfRejected
  rw [expectation_bind]
  apply congrArg P.expectation
  funext x
  cases test x <;> simp [expectation_point, expectation_map, expectation_const]

/-- Resampling on rejection has exactly the conditioned law as its
second marginal, for every observable. -/
theorem resample_second (P : FiniteProbability Ω) (test : Ω → Bool)
    (positive : 0 < P.mass test) (f : Ω → ℚ) :
    (resampleIfRejected P test positive).expectation (fun x => f x.2) =
      (P.condition test positive).expectation f := by
  let Q := P.condition test positive
  let μ := Q.expectation f
  unfold resampleIfRejected
  rw [expectation_bind]
  have row (x : Ω) :
      ((if test x then point (x,x) else Q.map fun y => (x,y)).expectation (fun z => f z.2)) =
        (if test x then f x else 0) + ((if !test x then 1 else 0) * μ) := by
    cases test x <;> simp [expectation_map, expectation_point, μ]
  change P.expectation (fun x =>
    (if test x then point (x,x) else Q.map fun y => (x,y)).expectation (fun z => f z.2)) = μ
  simp_rw [row]
  rw [expectation_add, expectation_mul_right, expectation_indicator, P.mass_not,
    mask_expectation_eq_mass_mul_condition P test positive f]
  change P.mass test * μ + (1 - P.mass test) * μ = μ
  ring

theorem resample_mismatch_le [DecidableEq Ω] (P : FiniteProbability Ω) (test : Ω → Bool)
    (positive : 0 < P.mass test) :
    (resampleIfRejected P test positive).mass (fun x => decide (x.1 ≠ x.2)) ≤
      P.mass (fun x => !test x) := by
  unfold resampleIfRejected mass
  rw [expectation_bind]
  apply P.expectation_mono
  intro x
  cases ht : test x
  · simpa only [ht, Bool.false_eq_true, if_false, Bool.not_false, if_true, expectation_map, mass]
      using (P.condition test positive).mass_le_one (fun y => decide (x ≠ y))
  · simp [ht, expectation_point]

theorem product_mass_and (P : FiniteProbability Ω) (Q : FiniteProbability A)
    (a : Ω → Bool) (b : A → Bool) :
    (P.product Q).mass (fun x => a x.1 && b x.2) = P.mass a * Q.mass b := by
  rw [mass_product]
  have row (x : Ω) : Q.mass (fun y => a x && b y) =
      (if a x then 1 else 0) * Q.mass b := by
    cases a x <;> simp [mass_const]
  simp_rw [row]
  rw [expectation_mul_right, expectation_indicator]

/-- Independent groups remain independent after separate positive
conditioning of each group. -/
theorem expectation_condition_product (P : FiniteProbability Ω) (Q : FiniteProbability A)
    (a : Ω → Bool) (b : A → Bool) (apos : 0 < P.mass a) (bpos : 0 < Q.mass b)
    (positive : 0 < (P.product Q).mass (fun x => a x.1 && b x.2)) (f : Ω × A → ℚ) :
    ((P.product Q).condition (fun x => a x.1 && b x.2) positive).expectation f =
      ((P.condition a apos).product (Q.condition b bpos)).expectation f := by
  rw [expectation_condition, product_mass_and, expectation_product, expectation_product]
  have row (x : Ω) : Q.expectation (fun y => if a x && b y then f (x,y) else 0) =
      Q.mass b * (if a x then (Q.condition b bpos).expectation (fun y => f (x,y)) else 0) := by
    cases hx : a x
    · simp [expectation_const]
    · simpa only [hx, Bool.true_and, if_true] using
        mask_expectation_eq_mass_mul_condition Q b bpos (fun y => f (x,y))
  simp_rw [row]
  rw [expectation_mul_left, mask_expectation_eq_mass_mul_condition P a apos]
  field_simp [apos.ne', bpos.ne']


/-- A newly observed event must come from a rejected initial draw and
a fresh draw satisfying that event. -/
theorem resample_insertion_le (P : FiniteProbability Ω) (test hit : Ω → Bool)
    (positive : 0 < P.mass test) :
    (resampleIfRejected P test positive).mass (fun x => !hit x.1 && hit x.2) ≤
      P.mass (fun x => !test x) * (P.condition test positive).mass hit := by
  let Q := P.condition test positive
  let c := Q.mass hit
  unfold resampleIfRejected mass
  rw [expectation_bind, ← expectation_mul_right]
  apply P.expectation_mono
  intro x
  cases ht : test x <;> cases hh : hit x
  · simp [ht, hh, expectation_map]
  · simp only [ht, hh, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false, Bool.false_and,
      expectation_map, expectation_const, if_true, one_mul]
    exact Q.mass_nonneg hit
  · simp [ht, hh, expectation_point]
  · simp [ht, hh, expectation_point]

/-- An observed event from the original draw can disappear only when
that draw failed the conditioning test. -/
theorem resample_removal_le (P : FiniteProbability Ω) (test hit : Ω → Bool)
    (positive : 0 < P.mass test) :
    (resampleIfRejected P test positive).mass (fun x => hit x.1 && !hit x.2) ≤
      P.mass (fun x => hit x && !test x) := by
  unfold resampleIfRejected mass
  rw [expectation_bind]
  apply P.expectation_mono
  intro x
  cases ht : test x <;> cases hh : hit x
  · simp [ht, hh, expectation_const]
  · simpa [ht, hh, expectation_map, mass] using
      (P.condition test positive).mass_le_one (fun y => !hit y)
  · simp [ht, hh, expectation_point]
  · simp [ht, hh, expectation_point]

/-- The conditioned draw passes the test, and a passing original draw
is copied exactly. -/
theorem resample_almostSure (P : FiniteProbability Ω) (test : Ω → Bool)
    (positive : 0 < P.mass test) :
    (resampleIfRejected P test positive).AlmostSure
      (fun x => test x.2 = true ∧ (test x.1 = true → x.2 = x.1)) := by
  unfold resampleIfRejected
  apply almostSure_bind
  intro z _ _
  cases pass : test z.1
  · simp only [Bool.false_eq_true, if_false]
    apply almostSure_map
    intro y hy _
    change y ∈ ((P.support.filter fun row => test row.1).map
      (fun row => (row.1, (P.mass test)⁻¹ * row.2))) at hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    exact ⟨(List.mem_filter.mp hr).2, fun contradiction => False.elim (by simp [pass] at contradiction)⟩
  · simp only [if_true]
    intro y hy _
    change y ∈ [((z.1,z.1),1)] at hy
    rw [List.mem_singleton.mp hy]
    exact ⟨pass, fun _ => rfl⟩

/-- A one-observable comparison under a coupling is bounded by its
probability of disagreement. -/
theorem abs_mass_sub_le_disagreement (P : FiniteProbability Ω) (a b : Ω → Bool) :
    |P.mass a - P.mass b| ≤ P.mass (fun x => decide (a x ≠ b x)) := by
  have sided (c d : Ω → Bool) :
      P.mass c ≤ P.mass d + P.mass (fun x => decide (c x ≠ d x)) := by
    unfold mass
    rw [← expectation_add]
    apply P.expectation_mono
    intro x
    cases hc : c x <;> cases hd : d x <;> simp [hc, hd]
  have swap : (fun x => decide (b x ≠ a x)) = fun x => decide (a x ≠ b x) := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [ne_comm])
  apply abs_le.mpr
  constructor
  · have h := sided b a
    rw [swap] at h
    linarith only [h]
  · linarith only [sided a b]

theorem mass_mono_of_almostSure (P : FiniteProbability Ω) (a b : Ω → Bool)
    (h : P.AlmostSure (fun ω => a ω = true → b ω = true)) : P.mass a ≤ P.mass b := by
  apply P.expectation_mono_of_almostSure
  refine h.mono (q := fun ω => (if a ω then (1 : ℚ) else 0) ≤ (if b ω then 1 else 0)) ?_
  intro ω implication
  cases ha : a ω <;> cases hb : b ω <;> simp_all

theorem mass_exists_bool_finset_le {I : Type*} (P : FiniteProbability Ω)
    (S : Finset I) (test : I → Ω → Bool) :
    P.mass (fun ω => decide (∃ i ∈ S, test i ω = true)) ≤ ∑ i ∈ S, P.mass (test i) := by
  have union := P.mass_any_le (S.toList.map test)
  simp only [List.any_map, Function.comp_def, List.map_map] at union
  rw [← List.sum_toFinset _ (Finset.nodup_toList S), Finset.toList_toFinset] at union
  have eq : (fun ω => decide (∃ i ∈ S, test i ω = true)) =
      fun ω => S.toList.any (fun i => test i ω) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    simp
  rw [eq]
  exact union

end

end WeakTotalColoring.FiniteProbability

