import WeakTotalColoring.MatchingProjection
import WeakTotalColoringMathlib.FilledRoundInputs
import WeakTotalColoringMathlib.NibbleHostGeometry
import WeakTotalColoringMathlib.NibbleSequentialPlan

namespace WeakTotalColoring.Talagrand.NibbleConcentration

open Nibble ConflictCleanup DegreeCompletion
open scoped Classical
noncomputable section

universe u v

/-- Fill the degree deficits and run the sequential choice of seeds.
Coverage is lost on projection only at initially filled slots. -/
theorem matching_after_cleanup_sequential {k d n rowSize multiplicity : Nat} (zero : Fin k) (d0 : 0 < d)
    {γ : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1)
    {Slot : Type u} {Test : Type v}
    (H : MultiHypergraph Slot (Fin n)) (sample : ConflictCleanup H)
    (tests : List Test) (testsDistinct : tests.Nodup) (row : Test → List Slot)
    (uniform : H.IsUniform k)
    (disjoint : ∀ i j, sample.conflict.adjacent i j = true → ∀ s, H.contains i s = true → H.contains j s = false)
    (degreeCap : sample.degreeLimit = ⌊(1+γ/2)*(d : ℝ)⌋₊)
    (size : ∀ t ∈ tests, (row t).length ≤ rowSize) (distinct : ∀ t ∈ tests, (row t).Nodup)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (plan : SequentialPlan k sample.mixedLimit
      (k * ⌊(1+γ/2)*(d : ℝ)⌋₊ + sample.conflictLimit) rowSize ⌊(1+γ/2)*(d : ℝ)⌋₊ multiplicity)
    (initialHeight : plan.h 0 = (d : Rat)) (initialGamma : plan.gamma 0 = γ)
    (conflictCap : (sample.conflictLimit : ℝ) ≤ (plan.w 0 : ℝ) * (d : ℝ)) :
    ∃ chosen : List (Fin n), H.IsMatching chosen ∧
      chosen.Pairwise (fun i j => sample.conflict.adjacent i j = false) ∧
      ∀ t ∈ tests, (H.uncoveredIn chosen (row t) : ℝ) ≤
        (1 - (plan.epsilon : ℝ)/2) ^ plan.rounds * ((row t).length : ℝ) +
          plan.error / ((plan.epsilon : ℝ)/2) +
          (lowSlotCount H (row t) ⌈(1-γ/2)*(d : ℝ)⌉₊ sample.kept : ℝ) := by
  let slotCap := ⌊(1+γ/2)*(d : ℝ)⌋₊
  let cap := k * slotCap + sample.conflictLimit
  let threshold := ⌈(1-γ/2)*(d : ℝ)⌉₊
  let F := sample.filledHost zero d threshold
  let C := sample.filledConflicts zero d threshold
  let slots := indexedItemSlots F
  let cNeighbors := indexedConflictNeighbors F C
  let neighbors := indexedNeighbors F C
  have k0 : 0 < k := Nat.zero_lt_of_lt zero.isLt
  have dR0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have slotPos : 0 < slotCap := d0.trans_le (Nat.le_floor (by
    nlinarith only [mul_nonneg γ0 dR0.le] : (d : ℝ) ≤ (1+γ/2)*(d : ℝ)))
  have cap0 : 0 < cap := Nat.lt_of_lt_of_le (Nat.mul_pos k0 slotPos) (Nat.le_add_right _ _)
  have uniformF : F.IsUniform k := sample.filledHost_uniform zero d threshold uniform
  have slotBound (s : CopiedSlot Slot k d) : F.degree s ≤ slotCap :=
    (sample.filled_slot_degree_band zero γ0 degreeCap s).1
  have conflictBound (i) : (F.items.filter (C.adjacent i)).length ≤ sample.conflictLimit :=
    sample.filledHost_conflict_degree_le zero d threshold i
  have rightNeighbors (i j) : j ∈ cNeighbors i ↔ (indexedRelations F C).conflicts i j :=
    mem_indexedConflictNeighbors F C i j
  have cBound (i) : (cNeighbors i).length ≤ cap := by
    change (indexedConflictNeighbors F C i).length ≤ cap
    rw [indexedConflictNeighbors_length]
    exact (conflictBound _).trans (Nat.le_add_left _ _)
  have adjacent (i j) : j ∈ neighbors i ↔ (indexedRelations F C).Neighbor i j :=
    mem_indexedNeighbors F C i j
  have bounded (i) : (neighbors i).length ≤ cap := indexedNeighbors_length_le F C uniformF slotBound conflictBound i
  have geometry (state : State (indexedRelations F C)) :
      RoundHostGeometry state Finset.univ (indexedIncident F) slots k sample.mixedLimit :=
    geometry_of_filled_host H sample zero d threshold uniform disjoint state
  let initial := State.initial (R := indexedRelations F C) (fun _ => True)
  have initialGood (test : DegreeTest F.items.length (CopiedSlot Slot k d)) :
      test.Passes (indexedIncident F) (plan.h 0 : ℝ) (plan.gamma 0) (plan.w 0 : ℝ) initial := by
    rw [initialHeight, initialGamma, Rat.cast_natCast]
    apply indexed_initialGood F C
    · intro s
      exact (sample.filled_slot_degree_band zero γ0 degreeCap s).2
    · intro i
      exact (by exact_mod_cast conflictBound i : ((F.items.filter (C.adjacent i)).length : ℝ) ≤
        (sample.conflictLimit : ℝ)).trans conflictCap
  have anchors (s : CopiedSlot Slot k d) : ∃ i, s ∈ slots i :=
    indexed_anchor_exists F s (sample.filled_slot_degree_positive zero γ0 γ1 d0 s)
  let tests' := cartesian tests (words k d)
  have rows' (t) (ht : t ∈ tests') : (copiedRow row t).length ≤ rowSize := by
    rw [copiedRow_length]
    exact size t.1 (mem_cartesian.mp ht).1
  have distinct' (t) (ht : t ∈ tests') : (copiedRow row t).Nodup :=
    copiedRow_nodup row t (distinct t.1 (mem_cartesian.mp ht).1)
  have times' (s : CopiedSlot Slot k d) : (testsAtSlot tests' (copiedRow row) s).length ≤ multiplicity := by
    change (testsAtSlot (cartesian tests (words k d)) (copiedRow row) s).length ≤ _
    rw [copied_test_multiplicity tests testsDistinct (words k d) words_nodup mem_words row s]
    exact times s.1
  obtain ⟨chosen, matching, compatible, coverage⟩ := matching_via_sequential_plan F.indexed (F.indexedConflicts C)
    plan cNeighbors rightNeighbors cBound (indexedConflictNeighbors_nodup F C) neighbors adjacent cap0 bounded
    initial slots geometry k0 (F.indexed_isUniform uniformF) anchors initialGood tests'
    (cartesian_nodup testsDistinct words_nodup) (copiedRow row)
    (fun s => (F.indexed_degree s).trans_le (slotBound s)) rows' distinct' times'
  let copy : Word k d := fun _ => zero
  obtain ⟨original, m, c, cost⟩ := sample.project_filled_indexed_matching zero d threshold copy chosen matching compatible
  refine ⟨original, m, c, ?_⟩
  intro t ht
  have hTest : (t, copy) ∈ tests' := mem_cartesian.mpr ⟨ht, mem_words copy⟩
  have bound := coverage (t, copy) hTest
  have hCost : (H.uncoveredIn original (row t) : ℝ) ≤
      (F.indexed.uncoveredIn chosen (copiedRow row (t, copy)) : ℝ) +
        (lowSlotCount H (row t) threshold sample.kept : ℝ) := by
    exact_mod_cast cost (row t) (distinct t ht)
  rw [copiedRow_length] at bound
  exact hCost.trans (add_le_add bound le_rfl)

end
end WeakTotalColoring.Talagrand.NibbleConcentration
