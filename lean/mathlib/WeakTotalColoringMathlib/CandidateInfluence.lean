import WeakTotalColoringMathlib.FiniteDyadicConcentration

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical BigOperators

/-- The candidate tests count indicator occurrences. A conditioning coordinate is separate
from the variables charged for changing the count. -/
structure CandidateTests (n : ℕ) (R : Type u) (I : Type v) where
  rows : Finset R
  items : Finset I
  rowItems : R → Finset I
  read : I → Finset (Fin n)
  parameters : R → Finset (Fin n)
  indicator : I → (Fin n → Bool) → Bool
  listed : ∀ r ∈ rows, rowItems r ⊆ items
  depends : ∀ i ∈ items, FiniteProbability.DependsOn (indicator i) (fun j => j ∈ read i)

namespace CandidateTests

variable {n : ℕ} {R : Type u} {I : Type v} (d : CandidateTests n R I)

def count (r : R) (bits : Fin n → Bool) : ℕ :=
  ((d.rowItems r).filter (fun i => d.indicator i bits = true)).card

def influences (r : R) (j : Fin n) : Finset I :=
  (d.rowItems r).filter (fun i => j ∈ d.read i)

def readingItems (j : Fin n) : Finset I := d.items.filter (fun i => j ∈ d.read i)

def rowsUsing (i : I) : Finset R := d.rows.filter (fun r => i ∈ d.rowItems r)

theorem mem_rowsUsing {i : I} {r : R} : r ∈ d.rowsUsing i ↔ r ∈ d.rows ∧ i ∈ d.rowItems r :=
  Finset.mem_filter

def entry (D : ℝ) (r : R) (j : Fin n) : ℝ :=
  if j ∈ d.parameters r then 0 else ((d.influences r j).card : ℝ) / D

def normalizedCount (D : ℝ) (r : R) (bits : Fin n → Bool) : ℝ := (d.count r bits : ℝ) / D

theorem entry_nonneg {D : ℝ} (hD : 0 < D) (r : R) (j : Fin n) : 0 ≤ d.entry D r j := by
  unfold entry
  split <;> positivity

theorem entry_eq_zero {D : ℝ} {r : R} {j : Fin n} (h : j ∈ d.parameters r) : d.entry D r j = 0 := if_pos h

theorem entry_le_influence {D : ℝ} (hD : 0 < D) (r : R) (j : Fin n) :
    d.entry D r j ≤ ((d.influences r j).card : ℝ) / D := by
  unfold entry
  split
  · positivity
  · exact le_rfl

/-- Flipping one input changes the count by at most the indicators in this row that read it. -/
theorem count_oscillation (r : R) (hr : r ∈ d.rows) (j : Fin n) (x y : Fin n → Bool)
    (agree : ∀ k ≠ j, x k = y k) :
    d.count r x ≤ d.count r y + (d.influences r j).card := by
  let selected (bits : Fin n → Bool) := (d.rowItems r).filter (fun i => d.indicator i bits = true)
  have hSubset : selected x ⊆ selected y ∪ d.influences r j := by
    intro i hi
    obtain ⟨listed, counted⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases read : j ∈ d.read i
    · exact Or.inr (Finset.mem_filter.mpr ⟨listed, read⟩)
    · have hSame := d.depends i (d.listed r hr listed) x y
        (fun k hk => agree k (fun eq => read (eq ▸ hk)))
      exact Or.inl (Finset.mem_filter.mpr ⟨listed, hSame ▸ counted⟩)
  exact (Finset.card_le_card hSubset).trans (Finset.card_union_le _ _)

theorem normalizedCount_oscillation {D : ℝ} (hD : 0 < D) (r : R) (hr : r ∈ d.rows)
    (j : Fin n) (hParam : j ∉ d.parameters r) (x y : Fin n → Bool) (agree : ∀ k ≠ j, x k = y k) :
    d.normalizedCount D r x ≤ d.normalizedCount D r y + d.entry D r j := by
  have h : (d.count r x : ℝ) ≤ (d.count r y : ℝ) + ((d.influences r j).card : ℝ) := by
    exact_mod_cast d.count_oscillation r hr j x y agree
  simp only [normalizedCount, entry, if_neg hParam, ← add_div]
  exact div_le_div_of_nonneg_right h hD.le

private theorem card_filter_eq_sum {A : Type v} (s : Finset A) (condition : A → Prop) [DecidablePred condition] :
    ((s.filter condition).card : ℝ) = ∑ i ∈ s, if condition i then 1 else 0 := by
  rw [← Finset.sum_filter condition (fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The row incidence sum counts all variables read by the row's indicators, with multiplicity. -/
theorem sum_influences (r : R) :
    (∑ j : Fin n, ((d.influences r j).card : ℝ)) = ∑ i ∈ d.rowItems r, ((d.read i).card : ℝ) := by
  calc
    (∑ j : Fin n, ((d.influences r j).card : ℝ)) =
        ∑ j : Fin n, ∑ i ∈ d.rowItems r, if j ∈ d.read i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      exact card_filter_eq_sum _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← card_filter_eq_sum]
      simp

/-- A tested row containing at most R indicators, each reading at most T variables,
has normalized row mass at most R T / D. -/
theorem row_mass_le {D : ℝ} (hD : 0 < D) (r : R) (T : ℕ)
    (reads_le : ∀ i ∈ d.rowItems r, (d.read i).card ≤ T) :
    (∑ j, d.entry D r j) ≤ ((d.rowItems r).card : ℝ) * (T : ℝ) / D := by
  calc
    _ ≤ ∑ j : Fin n, ((d.influences r j).card : ℝ) / D :=
      Finset.sum_le_sum (fun j _ => d.entry_le_influence hD r j)
    _ = (∑ i ∈ d.rowItems r, ((d.read i).card : ℝ)) / D := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, d.sum_influences]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hD.le
      calc
        _ ≤ ∑ _ ∈ d.rowItems r, (T : ℝ) := Finset.sum_le_sum (fun i hi => by exact_mod_cast reads_le i hi)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The column incidence sum counts each item reading the coordinate once per tested row
in which it contributes an indicator. -/
theorem sum_influences_column (j : Fin n) :
    (∑ r ∈ d.rows, ((d.influences r j).card : ℝ)) =
      ∑ i ∈ d.readingItems j, ((d.rowsUsing i).card : ℝ) := by
  have hRead (r : R) (hr : r ∈ d.rows) : d.influences r j = (d.readingItems j).filter (fun i => i ∈ d.rowItems r) := by
    ext i
    simp only [influences, readingItems, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hRead⟩
      exact ⟨⟨d.listed r hr hi, hRead⟩, hi⟩
    · rintro ⟨⟨_, hRead⟩, hi⟩
      exact ⟨hi, hRead⟩
  calc
    (∑ r ∈ d.rows, ((d.influences r j).card : ℝ)) =
        ∑ r ∈ d.rows, ∑ i ∈ d.readingItems j, if i ∈ d.rowItems r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hRead r hr, card_filter_eq_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact (card_filter_eq_sum d.rows (fun r => i ∈ d.rowItems r)).symm

theorem column_mass_le {D : ℝ} (hD : 0 < D) (j : Fin n) (T : ℕ)
    (uses_le : ∀ i ∈ d.readingItems j, (d.rowsUsing i).card ≤ T) :
    (∑ r ∈ d.rows, d.entry D r j) ≤ ((d.readingItems j).card : ℝ) * (T : ℝ) / D := by
  calc
    _ ≤ ∑ r ∈ d.rows, ((d.influences r j).card : ℝ) / D :=
      Finset.sum_le_sum (fun r _ => d.entry_le_influence hD r j)
    _ = (∑ i ∈ d.readingItems j, ((d.rowsUsing i).card : ℝ)) / D := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, d.sum_influences_column]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hD.le
      calc
        _ ≤ ∑ _ ∈ d.readingItems j, (T : ℝ) := Finset.sum_le_sum (fun i hi => by exact_mod_cast uses_le i hi)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The exact finite influence matrix produces simultaneous conditional count deviations.
The geometric hypotheses here are incidence caps for each row, each variable, and each pair. -/
theorem exists_simultaneous_count_concentration (draws : ℕ → FiniteProbability Bool)
    (D C h B beta offset : ℝ) (hD : 0 < D) (hC : 1 ≤ C) (hParamNonneg : 0 ≤ h)
    (hB : 4 ≤ B) (hBeta : 0 < beta) (hBetaSmall : beta ≤ 1 / 4)
    (hOffset : 0 < offset) (hExpOffset : 2 ≤ Real.exp offset)
    (hNormalize : 16 * (2 * C + h + 1) ≤ Real.exp ((DyadicLayers.bandIndex beta : ℝ) * (B - 4)))
    (variablesPerItem rowsPerItem : ℕ)
    (hReads : ∀ i ∈ d.items, (d.read i).card ≤ variablesPerItem)
    (hUses : ∀ i ∈ d.items, (d.rowsUsing i).card ≤ rowsPerItem)
    (hRows : ∀ r ∈ d.rows, ((d.rowItems r).card : ℝ) * (variablesPerItem : ℝ) ≤ C * D)
    (hCols : ∀ j, ((d.readingItems j).card : ℝ) * (rowsPerItem : ℝ) ≤ C * D)
    (hEntry : ∀ r ∈ d.rows, ∀ j ∉ d.parameters r, ((d.influences r j).card : ℝ) ≤ beta * D)
    (hParameters : ∀ j, ((d.rows.filter (fun r => j ∈ d.parameters r)).card : ℝ) ≤ h) :
    ∃ bits : Fin n → Bool, ∀ r ∈ d.rows,
      |d.normalizedCount D r bits -
        DyadicLayers.revealedMean (fun j => draws j.val) (d.parameters r) (d.normalizedCount D r) bits| ≤
        2 * Real.sqrt (C * beta * (B * ((DyadicLayers.bandIndex beta : ℝ) + 1) + offset +
          5 * C * beta ^ 2 / beta + 5 * ((d.parameters r).card : ℝ) * beta ^ 2)) := by
  have row (r : R) (hr : r ∈ d.rows) : (∑ j, d.entry D r j) ≤ C :=
    (d.row_mass_le hD r variablesPerItem (fun i hi => hReads i (d.listed r hr hi))).trans
      ((div_le_iff₀ hD).mpr (hRows r hr))
  have col (j : Fin n) : (∑ r ∈ d.rows, d.entry D r j) ≤ C :=
    (d.column_mass_le hD j rowsPerItem (fun i hi => hUses i (Finset.mem_filter.mp hi).1)).trans
      ((div_le_iff₀ hD).mpr (hCols j))
  have small (r : R) (hr : r ∈ d.rows) (j : Fin n) : d.entry D r j ≤ beta := by
    by_cases hj : j ∈ d.parameters r
    · rw [d.entry_eq_zero hj]
      exact hBeta.le
    · simpa only [entry, if_neg hj] using (div_le_iff₀ hD).mpr (hEntry r hr j hj)
  obtain ⟨bits, hCounts, _⟩ := DyadicLayers.exists_dyadic_concentrated_outcome draws false d.rows
    (d.normalizedCount D) d.parameters (d.entry D) (fun _ => C) (fun _ => beta)
    C h B beta offset hC hParamNonneg hB hBeta hBetaSmall hOffset hExpOffset hNormalize
    (fun r _ j => d.entry_nonneg hD r j) (fun r hr => ⟨hBeta.le, le_rfl, small r hr⟩)
    row col hParameters (fun _ _ _ hi => d.entry_eq_zero hi)
    (fun r hr j hj x y agree => d.normalizedCount_oscillation hD r hr j hj x y agree)
    (∅ : Finset Unit) (fun _ => ∅) (fun _ _ => false) (fun _ => 0)
    (by simp) (by simp) (by simp) (by intro j; simp only [Finset.filter_empty, Finset.sum_empty]; positivity)
    (by simp)
  exact ⟨bits, fun r hr => (hCounts r hr).1 hBeta⟩

end CandidateTests

end
end WeakTotalColoring
