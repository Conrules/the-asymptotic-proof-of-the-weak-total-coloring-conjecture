import WeakTotalColoringMathlib.SlotReplacement
import WeakTotalColoringMathlib.ScopedConditionalAvoidance

namespace WeakTotalColoring.SlotReplacement

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

universe u v w
variable {S : Type u} {X : Type v} {I : Type w} [DecidableEq S]

def Law.atomParameter (L : Law S X) (places : Finset S) : ℚ :=
  ∏ j ∈ places, 2/(L.minimum j : ℚ)

theorem Law.atomParameter_pos (L : Law S X) (places : Finset S) : 0 < L.atomParameter places := by
  unfold Law.atomParameter
  exact Finset.prod_pos (fun j _ => div_pos (by norm_num) (by exact_mod_cast L.positive j))

theorem Law.atomRate_eq (L : Law S X) (places : Finset S) :
    (∏ j ∈ places, 1/(L.minimum j : ℚ)) = L.atomParameter places * (1/2:ℚ)^places.card := by
  unfold Law.atomParameter
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

omit [DecidableEq S] in
theorem prescribed_congr {places : Finset S} {wanted a b : S → X}
    (agree : ∀ j ∈ places, a j = b j) : prescribed places wanted a = prescribed places wanted b := by
  apply Bool.eq_iff_iff.mpr
  rw [prescribed_eq_true, prescribed_eq_true]
  exact ⟨fun h j hj => (agree j hj).symm.trans (h j hj), fun h j hj => (agree j hj).trans (h j hj)⟩

/-- Simultaneously avoid finite prescribed-cell events under the legal
replacement law. Dependencies are intersections of the prescribed slot
sets. The law need not be an independent product. -/
theorem Law.exists_avoiding_prescriptions (L : Law S X) (tests : Finset I)
    (read : I → Finset S) (wanted : I → S → X)
    (nonempty : ∀ i ∈ tests, (read i).Nonempty)
    (budget : ∀ j, (∑ i ∈ tests.filter (fun i => j ∈ read i), L.atomParameter (read i)) ≤ 1/4) :
    ∃ a ∈ L.outcomes, ∀ i ∈ tests, prescribed (read i) (wanted i) a = false := by
  let bad (i : I) : (S → X) → Bool := prescribed (read i) (wanted i)
  let rate (i : I) : ℚ := ∏ j ∈ read i, 1/(L.minimum j : ℚ)
  have sufficient (i : I) (_ : i ∈ tests) : rate i ≤ L.atomParameter (read i) * (3/4:ℚ)^(read i).card := by
    dsimp only [rate]
    rw [L.atomRate_eq (read i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (L.atomParameter_pos _).le
  have conditional (i : I) (_ : i ∈ tests) (avoided : List I)
      (unrelated : ∀ j ∈ avoided, j ∈ tests ∧ Disjoint (read i) (read j)) :
      L.probability.occurrence bad i avoided ≤ rate i * L.probability.avoidance bad avoided := by
    have outside : ReadsOutside (read i) (avoids bad avoided) := by
      intro a b agree
      have same (j : I) (hj : j ∈ avoided) : bad j a = bad j b :=
        prescribed_congr (fun k hk => agree k (fun hki => (Finset.disjoint_left.mp (unrelated j hj).2) hki hk))
      apply Bool.eq_iff_iff.mpr
      rw [avoids_eq_true,avoids_eq_true]
      exact ⟨fun h j hj => (same j hj).symm.trans (h j hj), fun h j hj => (same j hj).trans (h j hj)⟩
    exact L.mass_forcing_le (read i) (wanted i) (avoids bad avoided) outside
  obtain ⟨row,hRow,good⟩ := exists_supported_avoiding_of_conditional_quarter_budget L.probability
    tests read bad (fun i => L.atomParameter (read i)) rate nonempty (fun i _ => L.atomParameter_pos _) budget
    sufficient conditional
  exact ⟨row.1,uniformFinset_support _ _ hRow,good⟩

end
end WeakTotalColoring.SlotReplacement
