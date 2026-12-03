import WeakTotalColoringMathlib.UniformFinset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

namespace WeakTotalColoring
namespace SlotReplacement

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

universe u v

/-- A finite law with a guaranteed number of legal alternatives when
one coordinate is changed and all others are held fixed. -/
structure Law (S : Type u) (X : Type v) [DecidableEq S] where
  outcomes : Finset (S → X)
  nonempty : outcomes.Nonempty
  alternatives : S → (S → X) → Finset X
  minimum : S → ℕ
  positive : ∀ j, 0 < minimum j
  enough : ∀ j a, a ∈ outcomes → minimum j ≤ (alternatives j a).card
  replace : ∀ j a, a ∈ outcomes → ∀ x ∈ alternatives j a, Function.update a j x ∈ outcomes

variable {S : Type u} {X : Type v} [DecidableEq S] (L : Law S X)

def Law.probability : FiniteProbability (S → X) := uniformFinset L.outcomes L.nonempty

def ReadsOutside (places : Finset S) (event : (S → X) → Bool) : Prop :=
  ∀ a b, (∀ j ∉ places, a j = b j) → event a = event b

def prescribed (places : Finset S) (wanted : S → X) (outcome : S → X) : Bool :=
  decide (∀ j ∈ places, outcome j = wanted j)

omit [DecidableEq S] in
theorem prescribed_eq_true (places : Finset S) (wanted outcome : S → X) :
    prescribed places wanted outcome = true ↔ ∀ j ∈ places, outcome j = wanted j :=
  ⟨of_decide_eq_true,decide_eq_true⟩

/-- Cross-multiplied conditional atom bound obtained by an injection
from forced outcomes and their legal replacements into the conditioning
event. The conditioning event need not have positive probability. -/
theorem Law.card_forcing_one_mul_le (j : S) (wanted : X) (event : (S → X) → Bool)
    (away : ReadsOutside {j} event) :
    (L.outcomes.filter (fun a => a j = wanted ∧ event a = true)).card * L.minimum j ≤
      (L.outcomes.filter (fun a => event a = true)).card := by
  let forced := L.outcomes.filter (fun a => a j = wanted ∧ event a = true)
  let allowed := L.outcomes.filter (fun a => event a = true)
  let pairs := forced.sigma (L.alternatives j)
  let replace (p : Σ _ : S → X, X) := Function.update p.1 j p.2
  have hMap : Set.MapsTo replace (pairs : Set (Σ _ : S → X, X)) allowed := by
    intro p hp
    obtain ⟨hForced,hChoice⟩ := Finset.mem_sigma.mp hp
    obtain ⟨listed, _, hEvent⟩ := Finset.mem_filter.mp hForced
    have hAgree : ∀ k ∉ ({j} : Finset S), p.1 k = replace p k := by
      intro k hk
      exact (Function.update_of_ne (fun he => hk (Finset.mem_singleton.mpr he)) _ _).symm
    exact Finset.mem_filter.mpr ⟨L.replace j p.1 listed p.2 hChoice,(away p.1 _ hAgree).symm.trans hEvent⟩
  have hInj : (pairs : Set (Σ _ : S → X, X)).InjOn replace := by
    intro p hp q hq same
    have hChoice : p.2 = q.2 := by simpa [replace] using congrFun same j
    have pForced := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2.1
    have qForced := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2.1
    have hOut : p.1 = q.1 := by
      funext k
      by_cases eq : k = j
      · subst k
        exact pForced.trans qForced.symm
      · simpa [replace,Function.update_of_ne eq] using congrFun same k
    exact Sigma.ext hOut (heq_of_eq hChoice)
  calc
    _ = ∑ _ ∈ forced, L.minimum j := by
      change forced.card * L.minimum j = _
      rw [Finset.sum_const,nsmul_eq_mul]
      rfl
    _ ≤ ∑ a ∈ forced, (L.alternatives j a).card := Finset.sum_le_sum (fun a ha =>
      L.enough j a (Finset.mem_filter.mp ha).1)
    _ = pairs.card := (Finset.card_sigma _ _).symm
    _ ≤ allowed.card := Finset.card_le_card_of_injOn replace hMap hInj

theorem Law.mass_forcing_one_le (j : S) (wanted : X) (event : (S → X) → Bool)
    (away : ReadsOutside {j} event) :
    L.probability.mass (fun a => decide (a j = wanted) && event a) ≤
      (1/(L.minimum j:ℚ)) * L.probability.mass event := by
  unfold Law.probability
  rw [uniformFinset_mass,uniformFinset_mass]
  have hEq : L.outcomes.filter (fun a => (decide (a j = wanted) && event a) = true) =
      L.outcomes.filter (fun a => a j = wanted ∧ event a = true) := by
    ext a
    simp
  rw [hEq]
  have hM : (0:ℚ) < L.minimum j := by exact_mod_cast L.positive j
  have hCount :
      (((L.outcomes.filter (fun a => a j = wanted ∧ event a = true)).card : ℚ)) * (L.minimum j:ℚ) ≤
        ((L.outcomes.filter (fun a => event a = true)).card : ℚ) := by
    exact_mod_cast L.card_forcing_one_mul_le j wanted event away
  have hRatio := (le_div_iff₀ hM).mpr hCount
  refine (div_le_div_of_nonneg_right hRatio (Nat.cast_nonneg _)).trans_eq ?_
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- Prescribing values at multiple slots costs the product of the
individual inverse replacement floors, even after conditioning on an
event depending only on the other slots. -/
theorem Law.mass_forcing_le (places : Finset S) (wanted : S → X) (event : (S → X) → Bool)
    (away : ReadsOutside places event) :
    L.probability.mass (fun a => prescribed places wanted a && event a) ≤
      (∏ j ∈ places, 1/(L.minimum j:ℚ)) * L.probability.mass event := by
  induction places using Finset.induction_on with
  | empty =>
    simp [prescribed]
  | @insert j places hj ih =>
    let condition := fun a => prescribed places wanted a && event a
    have hEq : (fun a => prescribed (insert j places) wanted a && event a) =
        fun a => decide (a j = wanted j) && condition a := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp only [prescribed_eq_true,condition,Bool.and_eq_true_iff,decide_eq_true_eq,Finset.mem_insert]
      constructor
      · rintro ⟨h,hE⟩
        exact ⟨h j (.inl rfl),fun k hk => h k (.inr hk),hE⟩
      · rintro ⟨hJ,h,hE⟩
        exact ⟨fun k hk => hk.elim (fun he => he.symm ▸ hJ) (h k),hE⟩
    have here : ReadsOutside {j} condition := by
      intro a b agree
      have hEvent : event a = event b :=
        away a b (fun k hk => agree k (fun hit =>
          hk (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hit)))))
      have hForce : prescribed places wanted a = prescribed places wanted b := by
        apply Bool.eq_iff_iff.mpr
        rw [prescribed_eq_true,prescribed_eq_true]
        have hAt (k : S) (hk : k ∈ places) : a k = b k :=
          agree k (fun same => hj ((Finset.mem_singleton.mp same) ▸ hk))
        exact ⟨fun h k hk => (hAt k hk).symm.trans (h k hk),fun h k hk => (hAt k hk).trans (h k hk)⟩
      simp [condition,hEvent,hForce]
    have rest : ReadsOutside places event :=
      fun a b agree => away a b (fun k hk => agree k (fun found => hk (Finset.mem_insert_of_mem found)))
    have hPos : (0:ℚ) ≤ 1/(L.minimum j:ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    rw [hEq,Finset.prod_insert hj]
    exact (L.mass_forcing_one_le j (wanted j) condition here).trans
      ((mul_le_mul_of_nonneg_left (ih rest) hPos).trans_eq (mul_assoc _ _ _).symm)

end
end SlotReplacement
end WeakTotalColoring
