import WeakTotalColoringMathlib.NibbleOneRoundAvoidance
import WeakTotalColoringMathlib.NibbleRowMeans
import Mathlib.Algebra.Order.Floor.Semiring

namespace WeakTotalColoring.Talagrand.NibbleConcentration

open Nibble ConflictCleanup FiniteProbability
open scoped Classical
noncomputable section

universe u v
variable {n : Nat} {Slot : Type u} {Seed : Type v} {R : Nibble.Relations (Fin n)}
variable (H : MultiHypergraph Slot (Fin n))

private theorem already_covered (rule : LocalRule R Seed) (state : State R) (seeds : Fin n → Seed)
    (incident : Fin n → Slot → Prop) (s : Slot) (prior : state.CoversSlot incident s) :
    (rule.applyRound state seeds).CoversSlot incident s := by
  obtain ⟨i, marked, hit⟩ := prior
  exact ⟨i, Or.inl marked, hit⟩

/-- For an arbitrary current state, the mean of the next uncovered
count only uses the slots which were uncovered before this round. -/
theorem oneRound_uncovered_mean (rule : LocalRule R Seed) (state : State R) (trial : Fin n → FiniteProbability Seed)
    (row : List Slot) (q : Rat)
    (marginals : ∀ z ∈ row, ¬ state.CoversSlot (fun i s => H.contains i s = true) z →
      (independentTrials trial).mass (fun seeds =>
        decide (¬ (rule.applyRound state seeds).CoversSlot (fun i s => H.contains i s = true) z)) ≤ q) :
    (independentTrials trial).toReal.expectation (fun seeds =>
      ((rule.applyRound state seeds).uncoveredCount (fun i s => H.contains i s = true) row : ℝ)) ≤
      (state.uncoveredCount (fun i s => H.contains i s = true) row : ℝ) * (q : ℝ) := by
  let incident := fun i s => H.contains i s = true
  let remain := row.filter (fun s => decide (¬ state.CoversSlot incident s))
  let miss (s : Slot) (seeds : Fin n → Seed) :=
    decide (¬ (rule.applyRound state seeds).CoversSlot incident s)
  have remainLen : remain.length = state.uncoveredCount incident row := by
    unfold remain State.uncoveredCount State.count
    apply congrArg List.length
    apply List.filter_congr
    intro s _
    exact decide_eq_decide.mpr Iff.rfl
  have restrict (seeds : Fin n → Seed) :
      (rule.applyRound state seeds).uncoveredCount incident row =
        (rule.applyRound state seeds).uncoveredCount incident remain := by
    unfold State.uncoveredCount State.count
    change _ = ((row.filter (fun s => decide (¬ state.CoversSlot incident s))).filter _).length
    rw [List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro s _
    by_cases lost : ¬ (rule.applyRound state seeds).CoversSlot incident s
    · have previous : ¬ state.CoversSlot incident s := fun h => lost (already_covered rule state seeds incident s h)
      simp only [decide_eq_true previous, Bool.and_true]
    · simp [lost]
  have currentMarginal (s : Slot) (mem : s ∈ remain) : (independentTrials trial).mass (miss s) ≤ q := by
    obtain ⟨inRow, prior⟩ := List.mem_filter.mp mem
    exact marginals s inRow (of_decide_eq_true prior)
  have bound := expected_uncovered_count_le (independentTrials trial) remain miss q currentMarginal
  have counts : (fun seeds => ((rule.applyRound state seeds).uncoveredCount incident row : ℝ)) =
      (fun seeds => ((remain.map fun s => if miss s seeds then (1 : Rat) else 0).sum : ℝ)) := by
    funext seeds
    rw [restrict]
    have eq := uncoveredCount_cast_eq_indicators (rule.applyRound state seeds) incident remain
    simpa only [Rat.cast_natCast, miss] using congrArg (fun x : Rat => (x : ℝ)) eq
  change (independentTrials trial).toReal.expectation
    (fun seeds => ((rule.applyRound state seeds).uncoveredCount incident row : ℝ)) ≤ _
  rw [counts, expectation_toReal]
  rw [← remainLen]
  exact_mod_cast bound

private def historyTrial (trial : Fin n → FiniteProbability Seed) (i : Fin n) : FiniteProbability (Fin 1 → Seed) :=
  (trial i).map (fun a _ => a)

private theorem expectation_history (trial : Fin n → FiniteProbability Seed)
    (f : (Fin n → Fin 1 → Seed) → Rat) :
    (independentTrials (historyTrial trial)).toReal.expectation (fun stream => (f stream : ℝ)) =
      (independentTrials trial).toReal.expectation (fun seeds => (f (fun i _ => seeds i) : ℝ)) := by
  rw [expectation_toReal, expectation_toReal]
  exact congrArg (fun x : Rat => (x : ℝ)) (expectation_independentTrials_map trial (fun _ a (_ : Fin 1) => a) f).symm

private theorem history_next (rule : LocalRule R Seed) (state : State R) (fallback : Seed)
    (stream : Fin n → Fin 1 → Seed) :
    LocalRule.runLocal (fun _ => rule) (timeSeeds 1 fallback stream) state 1 =
      rule.applyRound state (fun i => stream i 0) := by
  unfold LocalRule.runLocal timeSeeds
  rfl

/-- A one-round row event has the bounded-differences scale of one
round, even when the entire process has many rounds. -/
theorem badOneRoundRow_mass_le (rule : LocalRule R Seed) (state : State R)
    (trial : Fin n → FiniteProbability Seed) (fallback : Seed)
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (cap : Nat) (cap0 : 0 < cap) (degree : ∀ i, (neighbors i).length ≤ cap)
    {k : Nat} (k0 : 0 < k) (uniform : H.IsUniform k)
    (row : List Slot) (nodup : row.Nodup) (mean V z : ℝ) (V0 : 0 < V) (z0 : 0 < z)
    (variance : (((rowItems H row).length * cap ^ 2 : Nat) : ℝ) * (((cap ^ 2 * k : Nat) : ℝ) ^ 2) ≤ V)
    (meanLe : (independentTrials trial).toReal.expectation
      (fun seeds => ((rule.applyRound state seeds).uncoveredCount (fun i s => H.contains i s = true) row : ℝ)) ≤ mean) :
    ((independentTrials trial).mass (badOneRoundRow rule state (fun i s => H.contains i s = true)
      row ⌊mean + z⌋₊) : ℝ) ≤ 2 * Real.exp (-(2 * z ^ 2) / V) := by
  let p := independentTrials trial
  let pHistory := independentTrials (historyTrial trial)
  let X (seeds : Fin n → Seed) :=
    (rule.applyRound state seeds).uncoveredCount (fun i s => H.contains i s = true) row
  let XHistory (stream : Fin n → Fin 1 → Seed) := X (fun i => stream i 0)
  have eqObs : finalUncovered H (fun _ => rule) state 1 fallback row =
      fun stream => (XHistory stream : ℝ) := by
    funext stream
    unfold finalUncovered XHistory X
    rw [history_next]
  have meanHistory : pHistory.toReal.expectation (finalUncovered H (fun _ => rule) state 1 fallback row) ≤ mean := by
    rw [eqObs]
    have eq := expectation_history trial (fun stream => (XHistory stream : Rat))
    simp only [Rat.cast_natCast, XHistory] at eq
    exact eq.trans_le meanLe
  have tail := finalUncovered_upper_tail H neighbors adjacent cap cap0 degree k0 uniform (fun _ => rule) state
    1 fallback row nodup (historyTrial trial) mean V z V0 z0 (by simpa using variance) meanHistory
  rw [eqObs] at tail
  let bad (seeds : Fin n → Seed) := decide (⌊mean + z⌋₊ < X seeds)
  have transport : pHistory.toReal.mass (fun stream => bad (fun i => stream i 0) = true) = (p.mass bad : ℝ) := by
    rw [mass_toReal]
    unfold mass
    have eq := expectation_independentTrials_map trial (fun _ a (_ : Fin 1) => a)
      (fun stream => if bad (fun i => stream i 0) then (1 : Rat) else 0)
    exact congrArg (fun x : Rat => (x : ℝ)) eq.symm
  change (p.mass bad : ℝ) ≤ _
  rw [← transport]
  refine (pHistory.toReal.mass_mono_of_almostSure ?_).trans tail
  intro rowSeed _ _ hit
  have exceeds : ⌊mean + z⌋₊ < XHistory rowSeed.1 := of_decide_eq_true hit
  exact (Nat.lt_of_floor_lt (R := ℝ) exceeds).le

end
end WeakTotalColoring.Talagrand.NibbleConcentration
