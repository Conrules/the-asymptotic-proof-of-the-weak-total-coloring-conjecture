import WeakTotalColoringMathlib.OccupancyRows

namespace WeakTotalColoring.OccupancyPotential

open RealFiniteProbability
open scoped Classical BigOperators

noncomputable section

universe u
variable {A : Type u}

private theorem prod_expectation_fiber (P : RealFiniteProbability Bool) (items : Finset A)
    (f : A → Bool → ℝ)
    (unique : ∀ a ∈ items, ∀ b ∈ items, f a false ≠ f a true → f b false ≠ f b true → a = b) :
    P.expectation (fun bit => ∏ a ∈ items, f a bit) = ∏ a ∈ items, P.expectation (f a) := by
  by_cases someChange : ∃ a ∈ items, f a false ≠ f a true
  · obtain ⟨a, ha, changes⟩ := someChange
    have fixed (b : A) (hb : b ∈ items.erase a) (bit : Bool) : f b bit = f b false := by
      have h := Finset.mem_erase.mp hb
      cases bit with
      | false => rfl
      | true =>
        by_contra bad
        exact h.1 (unique b h.2 a ha (Ne.symm bad) changes)
    have split (bit : Bool) : (∏ b ∈ items, f b bit) = (∏ b ∈ items.erase a, f b false) * f a bit := by
      rw [← Finset.prod_erase_mul _ _ ha]
      exact congrArg (fun x => x * f a bit) (Finset.prod_congr rfl (fun b hb => fixed b hb bit))
    rw [funext split, expectation_mul, ← Finset.prod_erase_mul _ _ ha]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    rw [show f b = (fun _ => f b false) from funext (fixed b hb), expectation_const]
  · have fixed (b : A) (hb : b ∈ items) (bit : Bool) : f b bit = f b false := by
      cases bit with
      | false => rfl
      | true =>
        by_contra bad
        exact someChange ⟨b, hb, Ne.symm bad⟩
    have fixedProd : (fun bit => ∏ a ∈ items, f a bit) = fun _ => ∏ a ∈ items, f a false := by
      funext bit
      exact Finset.prod_congr rfl fun b hb => fixed b hb bit
    rw [fixedProd, expectation_const]
    apply Finset.prod_congr rfl
    intro b hb
    rw [show f b = (fun _ => f b false) from funext (fixed b hb), expectation_const]

/-- Distinct coin coordinates factor multilinear products as long as
each coordinate has at most one genuinely varying factor. -/
theorem expectation_prod_keyed {m : Nat} (draw : Fin m → RealFiniteProbability Bool)
    (row : Finset A) (key : A → Fin m) (f : A → Bool → ℝ)
    (unique : ∀ a ∈ row, ∀ b ∈ row, key a = key b →
      f a false ≠ f a true → f b false ≠ f b true → a = b) :
    (independentTrials draw).expectation (fun bits => ∏ a ∈ row, f a (bits (key a))) =
      ∏ a ∈ row, (draw (key a)).expectation (f a) := by
  let factor (c : Fin m) (bit : Bool) := ∏ a ∈ row.filter (fun a => key a = c), f a bit
  calc
    _ = (independentTrials draw).expectation (fun bits => ∏ c, factor c (bits c)) := by
      apply congrArg ((independentTrials draw).expectation)
      funext bits
      rw [← Finset.prod_fiberwise row key (fun a => f a (bits (key a)))]
      apply Finset.prod_congr rfl
      intro c _
      apply Finset.prod_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = ∏ c, (draw c).expectation (factor c) := expectation_product_independentTrials draw factor
    _ = ∏ c, ∏ a ∈ row.filter (fun a => key a = c), (draw (key a)).expectation (f a) := by
      apply Finset.prod_congr rfl
      intro c _
      rw [prod_expectation_fiber (draw c) _ f]
      · apply Finset.prod_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      · intro a ha b hb hva hvb
        obtain ⟨ha₀, ha₁⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb₀, hb₁⟩ := Finset.mem_filter.mp hb
        exact unique a ha₀ b hb₀ (ha₁.trans hb₁.symm) hva hvb
    _ = _ := Finset.prod_fiberwise _ _ _

private theorem rowWeight_piecewise (p : A → ℝ) {row selected : Finset A} (hs : selected ⊆ row) :
    ((∏ i ∈ selected, p i) * ∏ i ∈ row \ selected, (1 - p i)) =
      ∏ i ∈ row, if i ∈ selected then p i else 1 - p i := by
  rw [Finset.prod_ite]
  have yes : row.filter (fun i => i ∈ selected) = selected := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hs h, h⟩⟩
  have no : row.filter (fun i => i ∉ selected) = row \ selected := by
    ext i
    simp
  rw [yes, no]

private theorem expectation_one_sub (law : RealFiniteProbability Bool) (f : Bool → ℝ) :
    law.expectation (fun b => 1 - f b) = 1 - law.expectation f := by
  rw [show (fun b => 1 - f b) = (fun b => 1 + (-1) * f b) by funext b; ring,
    expectation_add, expectation_const, expectation_mul, neg_one_mul, ← sub_eq_add_neg]

/-- The exact star-row conditional mean after the active leaves are
filtered so that they read different varying coins. -/
theorem expectation_rowMoment_keyed {m : Nat} (draw : Fin m → RealFiniteProbability Bool)
    (row : Finset A) (offset : Nat) (key : A → Fin m) (p : A → Bool → ℝ)
    (unique : ∀ a ∈ row, ∀ b ∈ row, key a = key b →
      p a false ≠ p a true → p b false ≠ p b true → a = b) :
    (independentTrials draw).expectation (fun bits => rowMoment (fun a => p a (bits (key a))) row offset) =
      rowMoment (fun a => (draw (key a)).expectation (p a)) row offset := by
  simp only [rowMoment, expectation_sum, div_eq_inv_mul, expectation_mul]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  simp only [rowWeight_piecewise _ (Finset.mem_powerset.mp hs)]
  let f (a : A) (b : Bool) := if a ∈ s then p a b else 1 - p a b
  change (independentTrials draw).expectation (fun bits => ∏ a ∈ row, f a (bits (key a))) = _
  rw [expectation_prod_keyed draw row key f]
  · apply Finset.prod_congr rfl
    intro a _
    by_cases yes : a ∈ s
    · simp [f, yes]
    · simp [f, yes, expectation_one_sub]
  · intro a ha b hb same da db
    have changing {y : A} (different : f y false ≠ f y true) : p y false ≠ p y true := by
      intro eq
      exact different (by simp [f, eq])
    exact unique a ha b hb same (changing da) (changing db)

end

end WeakTotalColoring.OccupancyPotential
