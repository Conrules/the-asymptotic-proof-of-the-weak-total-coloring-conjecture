import WeakTotalColoring.MatchingProjection
import WeakTotalColoringMathlib.FilledRoundInputs
import WeakTotalColoringMathlib.MatchingRowSelection
import WeakTotalColoringMathlib.NibbleHostGeometry
import WeakTotalColoringMathlib.NibbleRoundPlan
import WeakTotalColoringMathlib.NibbleRowMeans

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section
open scoped Classical
open Nibble ConflictCleanup DegreeCompletion

universe u v

/-- Run the full calibrated iteration on the second completed host and
project the resulting matching back. Each test loses at most the
prescribed matching error and the number of slots filled in its row. -/
theorem eventually_matching_after_cleanup {k d : Nat} (zero : Fin k) (d0 : 0 < d)
    {γ w : ℚ} (γ0 : 0 ≤ (γ : ℝ)) (γ1 : (γ : ℝ) ≤ 1) (w0 : 0 ≤ (w : ℝ))
    {loss : ℝ} (loss0 : 0 < loss) (A a : Nat)
    (plan : RoundPlan k 2 d (k*⌊(1+(γ : ℝ)/2)*(d : ℝ)⌋₊ + ⌊(w : ℝ)*(d : ℝ)⌋₊) γ w loss) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {S : Type u} {n : Nat} {Test : Type v}
        (H : MultiHypergraph S (Fin n)) (sample : ConflictCleanup H)
        (tests : List Test), tests.Nodup → ∀ row : Test → List S,
      H.IsUniform k →
      (∀ i j, sample.conflict.adjacent i j = true → ∀ s,
        H.contains i s = true → H.contains j s = false) →
      sample.degreeLimit = ⌊(1+(γ : ℝ)/2)*(d : ℝ)⌋₊ →
      sample.conflictLimit = ⌊(w : ℝ)*(d : ℝ)⌋₊ → sample.mixedLimit = 2 →
      (∀ t ∈ tests, (row t).length ≤ A*D) → (∀ t ∈ tests, (row t).Nodup) →
      (∀ s, (testsAtSlot tests row s).length ≤ D^a) →
      ∃ chosen : List (Fin n), H.IsMatching chosen ∧
        chosen.Pairwise (fun i j => sample.conflict.adjacent i j = false) ∧
        ∀ t ∈ tests, (H.uncoveredIn chosen (row t) : ℝ) ≤
          (loss*(A : ℝ)+loss)*(D : ℝ) +
            (lowSlotCount H (row t) ⌈(1-(γ : ℝ)/2)*(d : ℝ)⌉₊ sample.kept : ℝ) := by
  let slotCap := ⌊(1+(γ : ℝ)/2)*(d : ℝ)⌋₊
  let conflictCap := ⌊(w : ℝ)*(d : ℝ)⌋₊
  let cap := k*slotCap+conflictCap
  let threshold := ⌈(1-(γ : ℝ)/2)*(d : ℝ)⌉₊
  have k0 : 0 < k := Nat.zero_lt_of_lt zero.isLt
  have dR0 : 0 < (d : ℝ) := by exact_mod_cast d0
  have slotPos : 0 < slotCap := d0.trans_le (Nat.le_floor (by
    nlinarith only [mul_nonneg γ0 dR0.le] : (d : ℝ) ≤ (1+(γ : ℝ)/2)*(d : ℝ)))
  have cap0 : 0 < cap := Nat.lt_of_lt_of_le (Nat.mul_pos k0 slotPos) (Nat.le_add_right _ _)
  obtain ⟨D₀, Dpos, select⟩ := eventually_matching_meets_rows_of_mean.{u,0,v}
    (show 0 ≤ loss*(A : ℝ) by positivity) loss0 plan.rounds A a k cap slotCap k0 cap0
  refine ⟨D₀, Dpos, ?_⟩
  intro D big S n Test H sample tests testsDistinct row uniform disjoint degreeEq conflictEq mixedEq size distinct times
  let F := sample.filledHost zero d threshold
  let C := sample.filledConflicts zero d threshold
  let slots := indexedItemSlots F
  let cNeighbors := indexedConflictNeighbors F C
  let neighbors := indexedNeighbors F C
  have uniformF : F.IsUniform k := sample.filledHost_uniform zero d threshold uniform
  have slotBound (s : CopiedSlot S k d) : F.degree s ≤ slotCap :=
    (sample.filled_slot_degree_band zero γ0 degreeEq s).1
  have conflictBound (i) : (F.items.filter (C.adjacent i)).length ≤ conflictCap :=
    (sample.filledHost_conflict_degree_le zero d threshold i).trans_eq conflictEq
  have rightNeighbors (i j) : j ∈ cNeighbors i ↔ (indexedRelations F C).conflicts i j :=
    mem_indexedConflictNeighbors F C i j
  have cBound (i) : (cNeighbors i).length ≤ cap := by
    change (indexedConflictNeighbors F C i).length ≤ cap
    rw [indexedConflictNeighbors_length]
    exact (conflictBound _).trans (Nat.le_add_left _ _)
  have adjacent (i j) : j ∈ neighbors i ↔ (indexedRelations F C).Neighbor i j :=
    mem_indexedNeighbors F C i j
  have bounded (i) : (neighbors i).length ≤ cap :=
    indexedNeighbors_length_le F C uniformF slotBound conflictBound i
  have geometry (state : State (indexedRelations F C)) : RoundHostGeometry state Finset.univ
      (indexedIncident F) slots k 2 := by
    rw [← mixedEq]
    exact geometry_of_filled_host H sample zero d threshold uniform disjoint state
  let initial := State.initial (R := indexedRelations F C) (fun _ => True)
  have initialGood (test : DegreeTest F.items.length (CopiedSlot S k d)) :
      test.Passes (indexedIncident F) (plan.h 0 : ℝ) (plan.γ 0) (plan.w 0 : ℝ) initial := by
    rw [plan.h_initial, plan.γ_initial, plan.w_initial, Rat.cast_natCast]
    apply indexed_initialGood F C
    · intro s
      exact (sample.filled_slot_degree_band zero γ0 degreeEq s).2
    · intro i
      exact (by exact_mod_cast conflictBound i : ((F.items.filter (C.adjacent i)).length : ℝ) ≤
        (conflictCap : ℝ)).trans (Nat.floor_le (by positivity))
  let fallback : RoundSeed cap := (false, fun _ => false)
  let rules := fun _ : Nat => seededRule cNeighbors (fun i j hi => (rightNeighbors i j).mp hi) cBound
  let draw := seededScheduleDraw (n := F.items.length) cap plan.rounds plan.h plan.w plan.ε
    plan.epsilon_nonneg plan.admissible fallback
  let trials := independentTimeSeeds draw plan.rounds
  have anchors (s : CopiedSlot S k d) : ∃ i, s ∈ slots i :=
    indexed_anchor_exists F s (sample.filled_slot_degree_positive zero γ0 γ1 d0 s)
  let tests' := cartesian tests (words k d)
  have rows' (t) (ht : t ∈ tests') : (copiedRow row t).length ≤ A*D := by
    rw [copiedRow_length]
    exact size t.1 (mem_cartesian.mp ht).1
  have distinct' (t) (ht : t ∈ tests') : (copiedRow row t).Nodup :=
    copiedRow_nodup row t (distinct t.1 (mem_cartesian.mp ht).1)
  have times' (s : CopiedSlot S k d) : (testsAtSlot tests' (copiedRow row) s).length ≤ D^a := by
    change (testsAtSlot (cartesian tests (words k d)) (copiedRow row) s).length ≤ _
    rw [copied_test_multiplicity tests testsDistinct (words k d) words_nodup mem_words row s]
    exact times s.1
  have mean (t) (ht : t ∈ tests') : (FiniteProbability.independentTrials trials).toReal.expectation
      (finalUncovered F.indexed rules initial plan.rounds fallback (copiedRow row t)) ≤
        (loss*(A : ℝ))*(D : ℝ) := by
    have rowBound := seeded_finalUncovered_expectation_le F.indexed (F.indexedConflicts C) cNeighbors
      rightNeighbors cBound (indexedConflictNeighbors_nodup F C) slots geometry neighbors adjacent cap cap0
      bounded initial plan.rounds fallback (copiedRow row t) (fun s _ => anchors s)
      plan.h plan.w plan.γ plan.ε plan.epsilon_nonneg plan.stay_nonneg plan.admissible initialGood
      plan.step plan.bands (fun _ => plan.Q) (fun _ => plan.θ) plan.η plan.eta_nonneg
      (fun _ _ => plan.cutoff) (fun _ _ => plan.mixed_le) plan.exception plan.large plan.failure
    dsimp only at rowBound
    push_cast at rowBound
    have qLe : (1-(plan.ε : ℝ)/2)^plan.rounds +
        (plan.rounds : ℝ)*((cap : ℝ)^(3*plan.rounds)*((k : ℝ)+1)*(plan.η : ℝ)) ≤ loss := by
      simpa only [mul_assoc] using plan.uncovered
    have h := rowBound.trans (mul_le_mul_of_nonneg_left qLe (by positivity))
    have r : ((copiedRow row t).length : ℝ) ≤ (A : ℝ)*(D : ℝ) := by exact_mod_cast rows' t ht
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right r loss0.le])
  obtain ⟨chosen, matching, compatible, coverage⟩ := select D big F.indexed (F.indexedConflicts C)
    initial rules fallback trials tests' (cartesian_nodup testsDistinct words_nodup) (copiedRow row)
    neighbors adjacent (F.indexed_isUniform uniformF) bounded
    (fun s => (F.indexed_degree s).trans_le (slotBound s)) rows' distinct' times' mean
  let copy : Word k d := fun _ => zero
  obtain ⟨original, m, c, cost⟩ := sample.project_filled_indexed_matching zero d threshold copy chosen matching compatible
  refine ⟨original, m, c, ?_⟩
  intro t ht
  have hTest : (t, copy) ∈ tests' := mem_cartesian.mpr ⟨ht, mem_words copy⟩
  have hCoverage := coverage (t, copy) hTest
  change (F.indexed.uncoveredIn chosen (copiedRow row (t, copy)) : ℝ) ≤ _ at hCoverage
  have hCost : (H.uncoveredIn original (row t) : ℝ) ≤
      (F.indexed.uncoveredIn chosen (copiedRow row (t, copy)) : ℝ) +
        (lowSlotCount H (row t) threshold sample.kept : ℝ) := by
    exact_mod_cast cost (row t) (distinct t ht)
  exact hCost.trans (add_le_add hCoverage le_rfl)

end
end WeakTotalColoring.Talagrand.NibbleConcentration
