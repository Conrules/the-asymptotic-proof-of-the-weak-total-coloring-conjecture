import WeakTotalColoringMathlib.NibbleRoundByRound

namespace WeakTotalColoring.Talagrand.NibbleConcentration

open Nibble ConflictCleanup
open scoped Classical
noncomputable section

universe u v

/-- Numerical conditions for a schedule which selects fresh successful
seeds separately round by round. -/
structure SequentialPlan (k ℓ cap rowSize slotCap multiplicity : Nat) where
  rounds : Nat
  h : Nat → Rat
  w : Nat → Rat
  gamma : Nat → ℝ
  epsilon : Rat
  cutoff : Nat
  theta : ℝ
  prob : Rat
  V : ℝ
  error : ℝ
  epsilon_pos : 0 < epsilon
  stay_nonneg : 0 ≤ 1 - epsilon / 2
  admissible : ∀ t < rounds, 0 < h t ∧ epsilon < h t ∧ epsilon * w t ≤ 1
  step : ∀ t < rounds, SmallRoundParameters (k : ℝ) (h t : ℝ) (gamma t) (epsilon : ℝ) (w t : ℝ)
  bands : ∀ t < rounds, RoundBandTransfer k (h t : ℝ) (gamma t) (w t : ℝ) (epsilon : ℝ)
    (h (t+1) : ℝ) (gamma (t+1)) (w (t+1) : ℝ)
  cutoff_min : 4 ≤ cutoff
  mixed_le : ℓ ≤ cutoff
  exception : ∀ t < rounds, localCountBound k (h t : ℝ) (w t : ℝ) * (cap : ℝ)^2 * ((k : ℝ)+1) *
    Real.exp (-(cutoff : ℝ)/4) ≤ theta
  large : ∀ t < rounds, 1000 * Real.sqrt ((localWitnessBound k cutoff : ℝ)*localCountBound k (h t : ℝ) (w t : ℝ)) +
    2000*(localWitnessBound k cutoff : ℝ) + 1000*theta*localCountBound k (h t : ℝ) (w t : ℝ) <
      oneRoundTolerance k (h t : ℝ) (gamma t) (epsilon : ℝ) (w t : ℝ)
  degree_failure : ∀ t < rounds, localFailureBound k cutoff (h t : ℝ) (gamma t) (epsilon : ℝ) (w t : ℝ) theta ≤
    (prob : ℝ)
  V_pos : 0 < V
  error_pos : 0 < error
  V_bound : (((rowSize * slotCap) * cap ^ 2 : Nat) : ℝ) * (((cap ^ 2 * k : Nat) : ℝ) ^ 2) ≤ V
  row_failure : 2 * Real.exp (-(2 * error ^ 2) / V) ≤ (prob : ℝ)
  local_lemma : 4 * prob * (((rowSize + 1) * (slotCap + 1) * (cap ^ 6 * (k + 1 + k * multiplicity)) : Nat) + 1 : Rat) ≤ 1

variable {n : Nat} {Slot : Type u} {Test : Type v}

/-- Deterministic contraction across selected rounds. The accumulated
additive error is bounded by the geometric sum, independently of the
length of the execution. -/
theorem matching_via_sequential_plan [DecidableEq Slot] [DecidableEq Test]
    (H : MultiHypergraph Slot (Fin n)) (conflict : ItemConflicts (Fin n))
    {k ℓ cap rowSize slotCap multiplicity : Nat}
    (plan : SequentialPlan k ℓ cap rowSize slotCap multiplicity)
    (conflictNeighbors : Fin n → List (Fin n))
    (rightNeighbors : ∀ i j, j ∈ conflictNeighbors i ↔ (H.nibbleRelations conflict).conflicts i j)
    (boundedConflict : ∀ i, (conflictNeighbors i).length ≤ cap)
    (conflictNodup : ∀ i, (conflictNeighbors i).Nodup)
    (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ (H.nibbleRelations conflict).Neighbor i j)
    (cap0 : 0 < cap) (bounded : ∀ i, (neighbors i).length ≤ cap)
    (initial : State (H.nibbleRelations conflict)) (slots : Fin n → Finset Slot)
    (geometry : ∀ state : State (H.nibbleRelations conflict),
      RoundHostGeometry state Finset.univ (fun i s => H.contains i s = true) slots k ℓ)
    (k0 : 0 < k) (uniform : H.IsUniform k) (anchors : ∀ z, ∃ i, z ∈ slots i)
    (initialGood : ∀ test : DegreeTest n Slot, test.Passes (fun i s => H.contains i s = true)
      (plan.h 0 : ℝ) (plan.gamma 0) (plan.w 0 : ℝ) initial)
    (tests : List Test) (testsDistinct : tests.Nodup) (row : Test → List Slot)
    (slotBound : ∀ s, H.degree s ≤ slotCap)
    (size : ∀ t ∈ tests, (row t).length ≤ rowSize) (distinct : ∀ t ∈ tests, (row t).Nodup)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity) :
    ∃ chosen, H.IsMatching chosen ∧ chosen.Pairwise (fun i j => conflict.adjacent i j = false) ∧
      ∀ t ∈ tests, (H.uncoveredIn chosen (row t) : ℝ) ≤
        (1 - (plan.epsilon : ℝ)/2)^plan.rounds * ((row t).length : ℝ) +
          plan.error / ((plan.epsilon : ℝ)/2) := by
  let incident := fun i s => H.contains i s = true
  let q : ℝ := 1 - (plan.epsilon : ℝ)/2
  let slack := plan.error / ((plan.epsilon : ℝ)/2)
  have eps : (0 : ℝ) < (plan.epsilon : ℝ) := by exact_mod_cast plan.epsilon_pos
  have frac : (0 : ℝ) < (plan.epsilon : ℝ)/2 := by positivity
  have nonnegQ : 0 ≤ q := by
    change (0 : ℝ) ≤ 1 - (plan.epsilon : ℝ)/2
    exact_mod_cast plan.stay_nonneg
  have nonnegSlack : 0 ≤ slack := div_nonneg plan.error_pos.le frac.le
  have balance : q * slack + plan.error = slack := by
    dsimp [q, slack]
    field_simp
    ring
  have states : ∀ i ≤ plan.rounds, ∃ state : State (H.nibbleRelations conflict),
      (∀ test : DegreeTest n Slot, test.Passes incident (plan.h i : ℝ) (plan.gamma i) (plan.w i : ℝ) state) ∧
      ∀ t ∈ tests, (state.uncoveredCount incident (row t) : ℝ) ≤ q ^ i * ((row t).length : ℝ) + slack := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨initial, initialGood, fun t _ => ?_⟩
      have count : initial.uncoveredCount incident (row t) ≤ (row t).length := List.length_filter_le _ _
      have cast : (initial.uncoveredCount incident (row t) : ℝ) ≤ ((row t).length : ℝ) := by exact_mod_cast count
      simpa using cast.trans (le_add_of_nonneg_right nonnegSlack)
    | succ i ih =>
      intro before
      have ht : i < plan.rounds := before
      obtain ⟨state, good, controls⟩ := ih ht.le
      obtain ⟨hPos, εlt, keep⟩ := plan.admissible _ ht
      obtain ⟨next, nextGood, nextCount⟩ := exists_calibrated_one_round H conflict conflictNeighbors rightNeighbors
        boundedConflict conflictNodup neighbors adjacent cap0 bounded state slots (geometry state) k0 uniform anchors
        hPos plan.epsilon_pos.le εlt keep plan.stay_nonneg good (plan.step _ ht) (plan.bands _ ht)
        plan.cutoff_min plan.mixed_le (plan.exception _ ht) (plan.large _ ht) tests testsDistinct row slotBound size
        distinct times plan.V plan.error plan.V_pos plan.error_pos plan.V_bound plan.prob
        (plan.degree_failure _ ht) plan.row_failure plan.local_lemma
      refine ⟨next, nextGood, fun t ht => ?_⟩
      calc
        _ ≤ q * (state.uncoveredCount incident (row t) : ℝ) + plan.error := nextCount t ht
        _ ≤ q * (q ^ i * ((row t).length : ℝ) + slack) + plan.error :=
          add_le_add (mul_le_mul_of_nonneg_left (controls t ht) nonnegQ) le_rfl
        _ = _ := by rw [pow_succ]; linarith only [balance]
  obtain ⟨lastState, _, covered⟩ := states plan.rounds le_rfl
  obtain ⟨isMatching, compatible⟩ := chosenItems_compatible H conflict lastState
  refine ⟨chosenItems H conflict lastState, isMatching, compatible, fun t present => ?_⟩
  have same : H.uncoveredIn (chosenItems H conflict lastState) (row t) = lastState.uncoveredCount incident (row t) := by
    unfold MultiHypergraph.uncoveredIn State.uncoveredCount State.count
    apply congrArg List.length
    apply List.filter_congr
    intro z _
    exact decide_eq_decide.mpr (not_congr (chosenItems_covers_iff H conflict lastState z))
  rw [same]
  exact covered t present

end
end WeakTotalColoring.Talagrand.NibbleConcentration
