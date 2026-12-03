import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring.FiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u v

variable {I : Type v} {n : ℕ} {domain : Fin n → Type u}

private theorem one_sub_sum_le_product (set : Finset I) (weight : I → ℚ)
    (valid : ∀ i ∈ set, 0 ≤ weight i ∧ weight i ≤ 1) :
    1 - ∑ i ∈ set, weight i ≤ ∏ i ∈ set, (1 - weight i) := by
  induction set using Finset.induction_on with
  | empty => simp
  | @insert i set fresh ih =>
    have hI := valid i (Finset.mem_insert_self _ _)
    have hSet (j : I) (hj : j ∈ set) := valid j (Finset.mem_insert_of_mem hj)
    have hSum := Finset.sum_nonneg (f := weight) (fun j hj => (hSet j hj).1)
    rw [Finset.sum_insert fresh, Finset.prod_insert fresh]
    calc
      _ ≤ (1-weight i) * (1-∑ j ∈ set, weight j) := by
        nlinarith only [mul_nonneg hI.1 hSum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hSet) (sub_nonneg.mpr hI.2)

theorem quarter_budget_product {S : Type u} [DecidableEq S]
    (tests : Finset I) (read : I → Finset S) (weight : I → ℚ)
    (valid : ∀ i ∈ tests, 0 ≤ weight i ∧ weight i ≤ 1)
    (budget : ∀ j, (∑ i ∈ tests.filter (fun i => j ∈ read i), weight i) ≤ 1/4)
    (coordinates : Finset S) :
    (3/4:ℚ)^coordinates.card ≤ ∏ i ∈ tests.filter (fun i => ∃ j ∈ coordinates, j ∈ read i),
      (1-weight i) := by
  let touching (s : Finset S) := tests.filter (fun i => ∃ j ∈ s, j ∈ read i)
  let atCoord (j : S) := tests.filter (fun i => j ∈ read i)
  let factor (i : I) := 1-weight i
  change _ ≤ ∏ i ∈ touching coordinates, factor i
  induction coordinates using Finset.induction_on with
  | empty => simp [touching]
  | @insert j coordinates fresh ih =>
    have hUnion : touching (insert j coordinates) = touching coordinates ∪ atCoord j := by
      ext i
      simp only [touching, atCoord, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hi,k,rfl | hk,hm⟩
        · exact .inr ⟨hi,hm⟩
        · exact .inl ⟨hi,k,hk,hm⟩
      · rintro (⟨hi,k,hk,hm⟩ | ⟨hi,hm⟩)
        · exact ⟨hi,k,.inr hk,hm⟩
        · exact ⟨hi,j,.inl rfl,hm⟩
    have hLeft : 0 ≤ ∏ i ∈ touching coordinates, factor i := Finset.prod_nonneg (fun i hi =>
      sub_nonneg.mpr (valid i (Finset.mem_filter.mp hi).1).2)
    have hRight : (3/4:ℚ) ≤ ∏ i ∈ atCoord j, factor i := by
      have h := one_sub_sum_le_product (atCoord j) weight
        (fun i hi => valid i (Finset.mem_filter.mp hi).1)
      linarith only [h,budget j]
    have hFull : 0 ≤ ∏ i ∈ touching coordinates ∪ atCoord j, factor i := by
      apply Finset.prod_nonneg
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi <;> exact
        sub_nonneg.mpr (valid i (Finset.mem_filter.mp hi).1).2
    have hInter : ∏ i ∈ touching coordinates ∩ atCoord j, factor i ≤ 1 := by
      apply Finset.prod_le_one
      · intro i hi
        exact sub_nonneg.mpr (valid i (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1).2
      · intro i hi
        exact sub_le_self _ (valid i (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1).1
    rw [Finset.card_insert_of_notMem fresh, pow_succ, hUnion]
    calc
      _ ≤ (∏ i ∈ touching coordinates, factor i) * ∏ i ∈ atCoord j, factor i :=
        mul_le_mul ih hRight (by norm_num) hLeft
      _ = (∏ i ∈ touching coordinates ∪ atCoord j, factor i) *
          ∏ i ∈ touching coordinates ∩ atCoord j, factor i := Finset.prod_union_inter.symm
      _ ≤ _ := mul_le_of_le_one_right hFull hInter

theorem avoidanceWeight_finset_prod (weight : I → ℚ) (indices : List I) (nodup : indices.Nodup) :
    avoidanceWeight weight indices = ∏ i ∈ indices.toFinset, (1-weight i) := by
  rw [List.prod_toFinset _ nodup]
  induction indices with
  | nil => rfl
  | cons i indices ih => simp [avoidanceWeight, ih (List.Nodup.of_cons nodup)]

/-- A coordinate version of the asymmetric Local Lemma with rational
parameters. Each coordinate can carry parameter mass at most one quarter.
The outcome belongs to the support of the original product distribution. -/
theorem exists_supported_avoiding_of_quarter_budget
    (trials : (j : Fin n) → FiniteProbability (domain j)) (tests : Finset I)
    (read : I → Finset (Fin n)) (bad : I → ((j : Fin n) → domain j) → Bool) (weight : I → ℚ)
    (nonempty : ∀ i ∈ tests, (read i).Nonempty)
    (locality : ∀ i ∈ tests, DependsOn (bad i) (fun j => j ∈ read i))
    (positive : ∀ i ∈ tests, 0 < weight i)
    (budget : ∀ j, (∑ i ∈ tests.filter (fun i => j ∈ read i), weight i) ≤ 1/4)
    (mass : ∀ i ∈ tests, (independentTrials trials).mass (bad i) ≤ weight i * (3/4:ℚ)^(read i).card) :
    ∃ (row : (j : Fin n) → domain j) (p : ℚ), (row,p) ∈ (independentTrials trials).support ∧
      0 < p ∧ ∀ i ∈ tests, bad i row = false := by
  classical
  let law := independentTrials trials
  let indices := tests.toList
  let related (i j : I) : Bool := decide (∃ k ∈ read i, k ∈ read j)
  have listed (i : I) : i ∈ indices ↔ i ∈ tests := Finset.mem_toList
  have nodup : indices.Nodup := Finset.nodup_toList _
  have small (i : I) (hi : i ∈ tests) : weight i ≤ 1/4 := by
    obtain ⟨j,hj⟩ := nonempty i hi
    have here : i ∈ tests.filter (fun i => j ∈ read i) := Finset.mem_filter.mpr ⟨hi,hj⟩
    refine le_trans (Finset.single_le_sum (f := weight) (fun a ha => ?_) here) (budget j)
    exact (positive a (Finset.mem_filter.mp ha).1).le
  have nearby (i : I) : (indices.filter (related i)).toFinset =
      tests.filter (fun j => ∃ k ∈ read i, k ∈ read j) := by
    ext j
    simp [related, listed]
  have hMass (i : I) (hi : i ∈ indices) :
      law.mass (bad i) ≤ weight i * avoidanceWeight weight (indices.filter (related i)) := by
    rw [avoidanceWeight_finset_prod _ _ (nodup.filter _), nearby]
    apply (mass i ((listed i).mp hi)).trans
    apply mul_le_mul_of_nonneg_left _ (positive i ((listed i).mp hi)).le
    apply (quarter_budget_product tests read weight (fun j hj =>
      ⟨(positive j hj).le, (small j hj).trans (by norm_num)⟩) budget (read i)).trans_eq
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter]
  have hAvoid : 0 < law.avoidance bad indices := by
    apply law.lovasz_local_lemma_of_independent bad indices related weight nodup
      (fun i hi => ⟨positive i ((listed i).mp hi), (small i ((listed i).mp hi)).trans_lt (by norm_num)⟩) _ hMass
    intro i hi S _ hS hiNot hNon
    apply occurrence_factors_of_local_dependencies trials bad indices related (fun a b => b ∈ read a)
      (fun i hi => locality i ((listed i).mp hi)) _ i hi S hS hiNot hNon
    intro a _ b _ _ no k ha hb
    have h : related a b = true := decide_eq_true ⟨k,ha,hb⟩
    rw [h] at no
    contradiction
  by_contra! none
  have hZero : law.mass (avoids bad indices) = 0 := by
    calc
      _ = law.expectation (fun _ => 0) := by
        apply law.expectation_congr_of_almostSure
        intro row hRow hPos
        obtain ⟨i,hi,no⟩ := none row.1 row.2 hRow hPos
        have fail : avoids bad indices row.1 = false := Bool.eq_false_iff.mpr
          (fun good => no ((avoids_eq_true _ _ _).mp good i ((listed i).mpr hi)))
        simp only [fail, Bool.false_eq_true, if_false]
      _ = 0 := law.expectation_const 0
  change 0 < law.mass (avoids bad indices) at hAvoid
  rw [hZero] at hAvoid
  exact (lt_irrefl _ hAvoid).elim

end
end WeakTotalColoring.FiniteProbability
