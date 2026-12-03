import WeakTotalColoringMathlib.CandidateMeans

namespace WeakTotalColoring

universe u v w z

noncomputable section
open scoped Classical BigOperators
open FiniteProbability MainOperationExperiment

/-- Geometric occurrence caps for the scaled matrix used in §11. -/
structure CandidateOccurrenceCaps {m : ℕ} {R : Type u} {I : Type v} (tests : CandidateTests m R I)
    (D C h beta : ℝ) where
  coordinatesPerItem : ℕ
  testsPerItem : ℕ
  itemCoordinates : ∀ i ∈ tests.items, (tests.read i).card ≤ coordinatesPerItem
  itemTests : ∀ i ∈ tests.items, (tests.rowsUsing i).card ≤ testsPerItem
  rowSize : ∀ r ∈ tests.rows, ((tests.rowItems r).card : ℝ) * (coordinatesPerItem : ℝ) ≤ C * D
  columnSize : ∀ j, ((tests.readingItems j).card : ℝ) * (testsPerItem : ℝ) ≤ C * D
  overlapSize : ∀ r ∈ tests.rows, ∀ j ∉ tests.parameters r, ((tests.influences r j).card : ℝ) ≤ beta * D
  parameterMultiplicity : ∀ j, ((tests.rows.filter (fun r => j ∈ tests.parameters r)).card : ℝ) ≤ h

namespace CandidateHostData

variable {a n : ℕ} {Label : Type u} {d : MainOperationExperiment n Label (Fin a → Bool)}
    {S : Type v} {T : Type w} {O : Type z} (data : CandidateHostData d S T O)

def conditionalCountMean (ambient : Fin a → FiniteProbability Bool) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i) (D : ℝ)
    (r : S ⊕ T) (bits : SamplingBits a n) : ℝ :=
  DyadicLayers.revealedMean (d.flatTrials ambient nonneg small) (data.tests.parameters r)
    (data.tests.normalizedCount D r) bits

private theorem restrict_degree_le (active : Fin n → Bool) (s : S) :
    (data.host.restrictItems active).degree s ≤ data.host.degree s := by
  rw [MultiHypergraph.restrict_degree]
  unfold MultiHypergraph.degree MultiHypergraph.incident
  have h := List.length_filter_le active (data.host.items.filter (fun i => data.host.contains i s))
  simpa only [List.filter_filter] using h

private theorem restrict_codegree_le (active : Fin n → Bool) (s t : S) :
    (data.host.restrictItems active).codegree s t ≤ data.host.codegree s t := by
  rw [MultiHypergraph.restrict_codegree]
  unfold MultiHypergraph.codegree MultiHypergraph.incident
  have h := List.length_filter_le active
    ((data.host.items.filter (fun i => data.host.contains i s)).filter (fun i => data.host.contains i t))
  simpa only [List.filter_filter, Bool.and_comm] using h

/-- The candidate-input conclusion of §11 from the geometric incidence and codegree caps,
the exact conditioned target means, the shared and reserve mean margins, and the numerical
dyadic error bound. The selected host is the restriction by the actual retained indicators. -/
theorem exists_candidate_input_of_means (ambient : Fin a → FiniteProbability Bool) {scale : Rat}
    (nonneg : 0 ≤ scale) (small : ∀ i, scale < d.denominator i)
    (D C h B beta offset error c₀ : ℝ)
    (hD : 0 < D) (hC : 1 ≤ C) (hParamNonneg : 0 ≤ h) (hB : 4 ≤ B)
    (hBeta : 0 < beta) (hBetaSmall : beta ≤ 1 / 4) (hOffset : 0 < offset)
    (hExpOffset : 2 ≤ Real.exp offset)
    (hNormalize : 16 * (2 * C + h + 1) ≤ Real.exp ((DyadicLayers.bandIndex beta : ℝ) * (B - 4)))
    (caps : CandidateOccurrenceCaps data.tests D C h beta)
    (hError : ∀ r ∈ data.tests.rows,
      2 * Real.sqrt (C * beta * (B * ((DyadicLayers.bandIndex beta : ℝ) + 1) + offset +
        5 * C * beta ^ 2 / beta + 5 * ((data.tests.parameters r).card : ℝ) * beta ^ 2)) ≤ error)
    (targetSlots sharedSlots : Finset S) (hTargetListed : targetSlots ⊆ data.testedSlots)
    (hSharedListed : sharedSlots ⊆ data.testedSlots)
    (hTargetMean : ∀ s ∈ targetSlots, ∀ bits,
      data.conditionalCountMean ambient nonneg small D (Sum.inl s) bits = (scale : ℝ))
    (hSharedMean : ∀ s ∈ sharedSlots, ∀ bits,
      data.conditionalCountMean ambient nonneg small D (Sum.inl s) bits ≤ (scale : ℝ) - error)
    (hReserveMean : ∀ t ∈ data.reserveTargets, ∀ bits,
      c₀ + error ≤ data.conditionalCountMean ambient nonneg small D (Sum.inr t) bits)
    (hPrivate : ∀ s, s ∉ targetSlots → s ∉ sharedSlots → data.host.degree s ≤ 1)
    (hPrivateScale : 1 ≤ (scale : ℝ) * D)
    (k codegreeCap : ℕ) (hUniform : data.host.IsUniform k)
    (hCodegree : ∀ s t, s ≠ t → data.host.codegree s t ≤ codegreeCap) :
    ∃ bits : SamplingBits a n,
      let active := fun i => d.retainedOnBits i bits
      let retained := data.host.restrictItems active
      retained.IsUniform k ∧
      (∀ s ∈ targetSlots, ((scale : ℝ) - error) * D ≤ (retained.degree s : ℝ) ∧
        (retained.degree s : ℝ) ≤ ((scale : ℝ) + error) * D) ∧
      (∀ s, s ∉ targetSlots → (retained.degree s : ℝ) ≤ (scale : ℝ) * D) ∧
      (∀ t ∈ data.reserveTargets, c₀ * D ≤ (data.legalReserveCount t bits : ℝ)) ∧
      (∀ s t, s ≠ t → retained.codegree s t ≤ codegreeCap) ∧
      (∀ i j, active i = true → active j = true → ∀ label,
        label ∈ d.labels i → label ∈ d.labels j → i = j) := by
  let draws (j : ℕ) : FiniteProbability Bool :=
    if hj : j < a + (n + n) then d.flatTrials ambient nonneg small ⟨j, hj⟩ else point false
  have hDraws : (fun i : Fin (a + (n + n)) => draws i.val) = d.flatTrials ambient nonneg small := by
    funext i
    simp [draws, i.isLt]
  obtain ⟨bits, hCounts⟩ := data.tests.exists_simultaneous_count_concentration draws
    D C h B beta offset hD hC hParamNonneg hB hBeta hBetaSmall hOffset hExpOffset hNormalize
    caps.coordinatesPerItem caps.testsPerItem caps.itemCoordinates caps.itemTests
    caps.rowSize caps.columnSize caps.overlapSize caps.parameterMultiplicity
  have hDeviation (r : S ⊕ T) (hr : r ∈ data.tests.rows) :
      |data.tests.normalizedCount D r bits - data.conditionalCountMean ambient nonneg small D r bits| ≤ error := by
    have hc := (hCounts r hr).trans (hError r hr)
    rw [hDraws] at hc
    exact hc
  let active : Fin n → Bool := fun i => d.retainedOnBits i bits
  let H := data.host.restrictItems active
  refine ⟨bits, data.host.restrict_uniform hUniform _, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hdev := hDeviation (Sum.inl s) (data.slot_listed s (hTargetListed hs))
    rw [hTargetMean s hs bits, CandidateTests.normalizedCount, data.count_slot] at hdev
    have hd := abs_le.mp hdev
    change ((scale : ℝ) - error) * D ≤ (H.degree s : ℝ) ∧
      (H.degree s : ℝ) ≤ ((scale : ℝ) + error) * D
    exact ⟨(le_div_iff₀ hD).mp (by linarith only [hd.1]), (div_le_iff₀ hD).mp (by linarith only [hd.2])⟩
  · intro s hs
    by_cases hs' : s ∈ sharedSlots
    · have hdev := hDeviation (Sum.inl s) (data.slot_listed s (hSharedListed hs'))
      rw [CandidateTests.normalizedCount, data.count_slot] at hdev
      have hu := (abs_le.mp hdev).2
      have hm := hSharedMean s hs' bits
      change (H.degree s : ℝ) ≤ _
      exact (div_le_iff₀ hD).mp (by linarith only [hu, hm])
    · have hbase : H.degree s ≤ 1 := (data.restrict_degree_le active s).trans (hPrivate s hs hs')
      exact (show (H.degree s : ℝ) ≤ 1 by exact_mod_cast hbase).trans hPrivateScale
  · intro t ht
    have hdev := hDeviation (Sum.inr t) (data.target_listed t ht)
    rw [CandidateTests.normalizedCount, data.count_reserves] at hdev
    have hl := (abs_le.mp hdev).1
    have hm := hReserveMean t ht bits
    exact (le_div_iff₀ hD).mp (by linarith only [hl, hm])
  · intro s t hne
    exact (data.restrict_codegree_le active s t).trans (hCodegree s t hne)
  · intro i j hi hj label hli hlj
    exact d.retained_label_unique hi hj hli hlj

end CandidateHostData

end
end WeakTotalColoring
