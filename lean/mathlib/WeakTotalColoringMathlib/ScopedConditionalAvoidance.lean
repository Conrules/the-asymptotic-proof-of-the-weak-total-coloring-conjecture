import WeakTotalColoringMathlib.OptionAtomicAvoidance

namespace WeakTotalColoring.FiniteProbability

noncomputable section
open scoped Classical BigOperators

universe u v w
variable {Ω : Type u} {I : Type v} {S : Type w}

/-- The asymmetric Local Lemma for a quarter-budget on each slot,
using conditional event bounds rather than independent slot choices. -/
theorem exists_supported_avoiding_of_conditional_quarter_budget [DecidableEq S]
    (law : FiniteProbability Ω) (tests : Finset I) (read : I → Finset S)
    (bad : I → Ω → Bool) (parameter rate : I → ℚ)
    (nonempty : ∀ i ∈ tests, (read i).Nonempty)
    (positive : ∀ i ∈ tests, 0 < parameter i)
    (budget : ∀ j, (∑ i ∈ tests.filter (fun i => j ∈ read i), parameter i) ≤ 1/4)
    (sufficient : ∀ i ∈ tests, rate i ≤ parameter i * (3/4:ℚ)^(read i).card)
    (conditional : ∀ i ∈ tests, ∀ avoided : List I,
      (∀ j ∈ avoided, j ∈ tests ∧ Disjoint (read i) (read j)) →
      law.occurrence bad i avoided ≤ rate i * law.avoidance bad avoided) :
    ∃ row ∈ law.support, ∀ i ∈ tests, bad i row.1 = false := by
  let indices := tests.toList
  let adjacent (i j : I) := decide (∃ k ∈ read i, k ∈ read j)
  have hListed (i : I) : i ∈ indices ↔ i ∈ tests := Finset.mem_toList
  have hNodup : indices.Nodup := Finset.nodup_toList _
  have hSmall (i : I) (hi : i ∈ tests) : parameter i ≤ 1/4 := by
    obtain ⟨j,hj⟩ := nonempty i hi
    have hHere : i ∈ tests.filter (fun i => j ∈ read i) := Finset.mem_filter.mpr ⟨hi,hj⟩
    exact (Finset.single_le_sum (f := parameter)
      (fun k hk => (positive k (Finset.mem_filter.mp hk).1).le) hHere).trans (budget j)
  have hFilter (i : I) : (indices.filter (adjacent i)).toFinset =
      tests.filter (fun j => ∃ k ∈ read i, k ∈ read j) := by
    ext j
    simp [hListed,adjacent]
  have hRate (i : I) (hi : i ∈ tests) :
      rate i ≤ parameter i * avoidanceWeight parameter (indices.filter (adjacent i)) := by
    rw [avoidanceWeight_finset_prod _ _ (hNodup.filter _), hFilter]
    refine (sufficient i hi).trans (mul_le_mul_of_nonneg_left ?_ (positive i hi).le)
    exact quarter_budget_product tests read parameter
      (fun j hj => ⟨(positive j hj).le,(hSmall j hj).trans (by norm_num)⟩) budget (read i)
  have hAvoid : 0 < law.avoidance bad indices := by
    apply law.lovasz_local_lemma bad indices adjacent parameter hNodup
      (fun i hi => ⟨positive i ((hListed i).mp hi), (hSmall i ((hListed i).mp hi)).trans_lt (by norm_num)⟩)
    intro i hi S _ hSub _ hAway hPositive
    have hDisjoint (j : I) (hj : j ∈ S) : j ∈ tests ∧ Disjoint (read i) (read j) := by
      refine ⟨(hListed j).mp (hSub hj),Finset.disjoint_left.mpr ?_⟩
      intro k hki hkj
      have hOverlap : adjacent i j = true := decide_eq_true ⟨k,hki,hkj⟩
      have hNo := hAway j hj
      rw [hOverlap] at hNo
      exact Bool.noConfusion hNo
    exact (conditional i ((hListed i).mp hi) S hDisjoint).trans
      (mul_le_mul_of_nonneg_right (hRate i ((hListed i).mp hi)) hPositive.le)
  obtain ⟨row,listed,avoid⟩ := law.exists_of_mass_pos (avoids bad indices) hAvoid
  exact ⟨row,listed,fun i hi => (avoids_eq_true _ _ _).mp avoid i ((hListed i).mpr hi)⟩

end
end WeakTotalColoring.FiniteProbability
