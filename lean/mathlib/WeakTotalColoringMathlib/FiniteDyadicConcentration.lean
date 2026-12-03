import WeakTotalColoringMathlib.DyadicBands

namespace WeakTotalColoring
namespace DyadicLayers

universe u v w

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

/-- Lemma 3.8 for finite indexed products with rational sampling weights.
The dyadic indices are defined by their adjacent-width inequalities. Exponential normalization
specifies the rate and offset without requiring logarithms in the finite probability development. -/
theorem exists_dyadic_concentrated_outcome {n : ℕ} {A : Type u} {R : Type v} {J : Type w}
    (draws : ℕ → FiniteProbability A) (default : A)
    (rows : Finset R) (statistic : R → (Fin n → A) → ℝ) (parameters : R → Finset (Fin n))
    (entry : R → Fin n → ℝ) (rowSum rowEntry : R → ℝ)
    (C h B beta offset : ℝ)
    (hC : 1 ≤ C) (hParamNonneg : 0 ≤ h) (hB : 4 ≤ B)
    (hBeta : 0 < beta) (hBetaSmall : beta ≤ 1 / 4)
    (hOffset : 0 < offset) (hExpOffset : 2 ≤ Real.exp offset)
    (hNormalization : 16 * (2 * C + h + 1) ≤ Real.exp (((bandIndex beta : ℕ) : ℝ) * (B - 4)))
    (hEntryNonneg : ∀ r ∈ rows, ∀ i, 0 ≤ entry r i)
    (hRowEntry : ∀ r ∈ rows, 0 ≤ rowEntry r ∧ rowEntry r ≤ beta ∧ ∀ i, entry r i ≤ rowEntry r)
    (hRowSum : ∀ r ∈ rows, (∑ i, entry r i) ≤ rowSum r)
    (hColumn : ∀ i, (∑ r ∈ rows, entry r i) ≤ C)
    (hParamCap : ∀ i, ((rows.filter (fun r => i ∈ parameters r)).card : ℝ) ≤ h)
    (hParamZero : ∀ r ∈ rows, ∀ i ∈ parameters r, entry r i = 0)
    (hOsc : ∀ r ∈ rows, ∀ i ∉ parameters r, ∀ x y : Fin n → A,
      (∀ j ≠ i, x j = y j) → statistic r x ≤ statistic r y + entry r i)
    (auxiliary : Finset J) (auxRead : J → Finset (Fin n))
    (auxBad : J → (Fin n → A) → Bool) (auxWeight : J → ℝ)
    (hAuxRead : ∀ i ∈ auxiliary, (auxRead i).Nonempty)
    (hAuxLocal : ∀ i ∈ auxiliary, FiniteProbability.DependsOn (auxBad i) (fun j => j ∈ auxRead i))
    (hAuxWeight : ∀ i ∈ auxiliary, 0 ≤ auxWeight i)
    (hAuxBudget : ∀ j : Fin n, (∑ i ∈ auxiliary.filter (fun i => j ∈ auxRead i), auxWeight i) ≤ beta ^ 2 / 4)
    (hAuxMass : ∀ i ∈ auxiliary, ((independentTrials (fun j : Fin n => draws j.val)).mass (auxBad i) : ℝ) ≤
      auxWeight i * Real.exp (-(beta ^ 2 * ((auxRead i).card : ℝ)))) :
    ∃ x : Fin n → A,
      (∀ r ∈ rows,
        let error := statistic r x - revealedMean (fun i => draws i.val) (parameters r) (statistic r) x
        (0 < rowEntry r → |error| ≤ 2 * Real.sqrt (rowSum r * rowEntry r *
          (B * (((bandIndex (rowEntry r) : ℕ) : ℝ) + 1) + offset + 5 * rowSum r * beta ^ 2 / rowEntry r +
            5 * ((parameters r).card : ℝ) * beta ^ 2))) ∧ (rowEntry r = 0 → error = 0)) ∧
      (∀ i ∈ auxiliary, auxBad i x = false) := by
  let k₀ := bandIndex beta
  let S := 2 * C + h + 1
  let top (r : R) := max (bandIndex (rowEntry r)) ((Finset.univ : Finset (Fin n)).sup fun i => bandIndex (entry r i))
  let K := rows.sup top + 1
  let start (r : R) := if 0 < rowEntry r then bandIndex (rowEntry r) else k₀
  let levels (r : R) := if 0 < rowEntry r then k₀ + K - start r else 0
  let fresh (r : R) (j : ℕ) := Finset.univ.filter
    (fun i : Fin n => 0 < entry r i ∧ bandIndex (entry r i) = start r + j)
  let row (r : R) : Row n A := ⟨statistic r, parameters r, start r, levels r, fresh r⟩
  have hK : 0 < K := by dsimp only [K]; omega
  have hTop (r : R) (hr : r ∈ rows) : top r < k₀ + K := by
    have h := Finset.le_sup (f := top) hr
    dsimp only [K]
    omega
  have hStart (r : R) (hr : r ∈ rows) : k₀ ≤ start r ∧ start r < k₀ + K := by
    by_cases hp : 0 < rowEntry r
    · simp only [start, if_pos hp]
      exact ⟨bandIndex_le_of_le hp (hRowEntry r hr).2.1, (le_max_left _ _).trans_lt (hTop r hr)⟩
    · simp only [start, if_neg hp]
      omega
  have hLevels (r : R) (hr : r ∈ rows) : k₀ ≤ (row r).start ∧ (row r).start + (row r).levels ≤ k₀ + K := by
    change k₀ ≤ start r ∧ start r + levels r ≤ _
    obtain ⟨lower, upper⟩ := hStart r hr
    refine ⟨lower, ?_⟩
    by_cases hp : 0 < rowEntry r <;> simp only [levels, hp, if_true, if_false] <;> omega
  have hValid (r : R) (hr : r ∈ rows) : (row r).ValidLayers (entry r) := by
    intro j _ i hi
    change i ∈ fresh r j at hi
    obtain ⟨_, hPos, hIndex⟩ := Finset.mem_filter.mp hi
    have hAtMost : entry r i ≤ 1 := by
      have h := ((hRowEntry r hr).2.2 i).trans ((hRowEntry r hr).2.1.trans hBetaSmall)
      linarith
    change dyadic (start r + j + 1) < entry r i ∧ entry r i ≤ dyadic (start r + j)
    rw [← hIndex]
    exact ⟨bandIndex_lower hPos, bandIndex_upper hPos hAtMost⟩
  have hCaptured (r : R) (hr : r ∈ rows) (i : Fin n) (hPos : 0 < entry r i) :
      i ∈ (row r).prior (row r).levels := by
    have hp := hPos.trans_le ((hRowEntry r hr).2.2 i)
    have lo : start r ≤ bandIndex (entry r i) := by
      simpa only [start, if_pos hp] using bandIndex_le_of_le hPos ((hRowEntry r hr).2.2 i)
    have high : bandIndex (entry r i) < k₀ + K := by
      have hi := Finset.le_sup (f := fun a : Fin n => bandIndex (entry r a)) (Finset.mem_univ i)
      exact (hi.trans (le_max_right _ _)).trans_lt (hTop r hr)
    let j := bandIndex (entry r i) - start r
    have hJ : j < levels r := by
      dsimp only [j, levels]
      rw [if_pos hp]
      omega
    have hEq : bandIndex (entry r i) = start r + j := by dsimp only [j]; omega
    have hf : i ∈ fresh r j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPos, hEq⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hJ, hf⟩)
  have hTotal (r : R) (hr : r ∈ rows) :
      0 ≤ rowSum r ∧ (∑ j ∈ Finset.range (row r).levels,
        (row r).count j * dyadic ((row r).start + j)) ≤ 2 * rowSum r :=
    ⟨(Finset.sum_nonneg (fun i _ => hEntryNonneg r hr i)).trans (hRowSum r hr),
      (row r).weighted_count_le (entry r) (rowSum r) (hEntryNonneg r hr) (hRowSum r hr) (hValid r hr)⟩
  have hWidth (r : R) (_ : r ∈ rows) (hp : 0 < rowEntry r) : dyadic (row r).start ≤ 2 * rowEntry r := by
    have h := bandIndex_lower hp
    rw [dyadic_succ] at h
    change dyadic (start r) ≤ _
    rw [show start r = bandIndex (rowEntry r) by simp [start, hp]]
    linarith only [h]
  have hZero (r : R) (_ : r ∈ rows) (hz : rowEntry r = 0) : (row r).levels = 0 := by
    change levels r = 0
    simp [levels, hz]
  have hDetermined (r : R) (hr : r ∈ rows) (x y : Fin n → A)
      (hSame : ∀ i ∈ (row r).prior (row r).levels, x i = y i) : (row r).statistic x = (row r).statistic y := by
    apply statistic_depends_of_zero_oscillations (statistic r) ((row r).prior (row r).levels) x y hSame
    intro i hi a b agree
    have hAt : i ∉ parameters r := fun hm => hi (Finset.mem_union_left _ hm)
    have hZeroEntry : entry r i = 0 := le_antisymm
      (le_of_not_gt (fun h => hi (hCaptured r hr i h))) (hEntryNonneg r hr i)
    have hab := hOsc r hr i hAt a b agree
    have hba := hOsc r hr i hAt b a (fun j hj => (agree j hj).symm)
    rw [hZeroEntry, add_zero] at hab hba
    exact le_antisymm hab hba
  have hOsc' (r : R) (hr : r ∈ rows) (j : ℕ) (hj : j < (row r).levels)
      (i : Fin n) (hi : i ∈ (row r).fresh j) (x y : Fin n → A) (agree : ∀ k ≠ i, x k = y k) :
      (row r).statistic x ≤ (row r).statistic y + dyadic ((row r).start + j) := by
    have h := hValid r hr j hj i hi
    have hPositive := (dyadic_pos _).trans h.1
    have hAt : i ∉ parameters r := fun hm => (ne_of_gt hPositive) (hParamZero r hr i hm)
    exact (hOsc r hr i hAt x y agree).trans (add_le_add le_rfl h.2)
  have hRead (i : Fin n) (j : ℕ) (_ : j ∈ Finset.range K) :
      (((rowEvents rows row).filter (fun p =>
        i ∈ ((row p.1).layer p.2).reads ∧ (row p.1).start + p.2 = k₀ + j)).card : ℝ) ≤
        S * (2 : ℝ) ^ (k₀ + j) :=
    rowEvents_read_count_le rows row entry C h hEntryNonneg hColumn hParamCap hValid i (k₀ + j)
  have hBetaSq : beta ^ 2 ≤ 1 := by
    have hβ : beta ≤ 1 := by linarith
    have h := pow_le_one₀ hBeta.le hβ (n := 2)
    exact h
  obtain ⟨x, hRows, hAux⟩ := exists_dyadic_row_bounds_of_read_counts draws default rows row rowSum rowEntry
    k₀ K S B beta offset ((by decide : 1 ≤ 2).trans (two_le_bandIndex hBeta hBetaSmall))
    (by dsimp only [S]; linarith) hB hBetaSq (bandIndex_lower hBeta) hOffset hExpOffset hNormalization
    hLevels hTotal hWidth hZero hDetermined hOsc' hRead auxiliary auxRead auxBad auxWeight
    hAuxRead hAuxLocal hAuxWeight hAuxBudget hAuxMass
  refine ⟨x, ?_, hAux⟩
  intro r hr
  refine ⟨?_, (hRows r hr).2⟩
  intro hp
  simpa only [row, start, if_pos hp] using (hRows r hr).1 hp

end
end DyadicLayers
end WeakTotalColoring
