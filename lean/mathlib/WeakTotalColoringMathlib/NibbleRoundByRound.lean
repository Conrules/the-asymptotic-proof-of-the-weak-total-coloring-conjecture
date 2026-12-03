import WeakTotalColoringMathlib.NibbleOneRoundRows
import WeakTotalColoring.CoverageRows

namespace WeakTotalColoring.Talagrand.NibbleConcentration

open Nibble ConflictCleanup FiniteProbability
open scoped Classical
noncomputable section

universe u v
variable {n cap : Nat} {Slot : Type u} {Test : Type v}
variable (H : MultiHypergraph Slot (Fin n)) (conflict : ItemConflicts (Fin n))

/-- A single calibrated round can simultaneously preserve all degree
bands and contract the uncovered count in each monitored row. -/
theorem exists_calibrated_one_round [DecidableEq Slot] [DecidableEq Test]
    (conflictNeighbors : Fin n → List (Fin n))
    (rightNeighbors : ∀ i j, j ∈ conflictNeighbors i ↔ (H.nibbleRelations conflict).conflicts i j)
    (boundedConflict : ∀ i, (conflictNeighbors i).length ≤ cap)
    (conflictNodup : ∀ i, (conflictNeighbors i).Nodup)
    (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ (H.nibbleRelations conflict).Neighbor i j)
    (cap0 : 0 < cap) (bounded : ∀ i, (neighbors i).length ≤ cap)
    (state : State (H.nibbleRelations conflict)) (slots : Fin n → Finset Slot)
    {k ℓ : Nat} (geometry : RoundHostGeometry state Finset.univ (fun i s => H.contains i s = true) slots k ℓ)
    (k0 : 0 < k) (uniform : H.IsUniform k) (anchors : ∀ z, ∃ i, z ∈ slots i)
    {h w ε : Rat} {γ : ℝ} (h0 : 0 < h) (ε0 : 0 ≤ ε) (εlt : ε < h)
    (keep : ε*w ≤ 1) (q0 : 0 ≤ 1-ε/2)
    (good : ∀ test : DegreeTest n Slot, test.Passes (fun i s => H.contains i s = true) (h : ℝ) γ (w : ℝ) state)
    (step : SmallRoundParameters (k : ℝ) (h : ℝ) γ (ε : ℝ) (w : ℝ))
    {H' γ' w' : ℝ} (bands : RoundBandTransfer k (h : ℝ) γ (w : ℝ) (ε : ℝ) H' γ' w')
    {Q : Nat} (cutoff : 4 ≤ Q) (mixed : ℓ ≤ Q) {θ : ℝ}
    (exception : localCountBound k (h : ℝ) (w : ℝ) * (cap : ℝ)^2 * ((k : ℝ)+1) *
      Real.exp (-(Q : ℝ)/4) ≤ θ)
    (large : 1000 * Real.sqrt ((localWitnessBound k Q : ℝ)*localCountBound k (h : ℝ) (w : ℝ)) +
      2000*(localWitnessBound k Q : ℝ) + 1000*θ*localCountBound k (h : ℝ) (w : ℝ) <
        oneRoundTolerance k (h : ℝ) γ (ε : ℝ) (w : ℝ))
    (tests : List Test) (testsDistinct : tests.Nodup) (row : Test → List Slot)
    {rowSize slotCap multiplicity : Nat} (slotBound : ∀ s, H.degree s ≤ slotCap)
    (size : ∀ t ∈ tests, (row t).length ≤ rowSize) (distinct : ∀ t ∈ tests, (row t).Nodup)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (V z : ℝ) (V0 : 0 < V) (z0 : 0 < z)
    (variance : (((rowSize * slotCap) * cap ^ 2 : Nat) : ℝ) * (((cap ^ 2 * k : Nat) : ℝ) ^ 2) ≤ V)
    (p : Rat) (degreeFailure : localFailureBound k Q (h : ℝ) γ (ε : ℝ) (w : ℝ) θ ≤ (p : ℝ))
    (rowFailure : 2 * Real.exp (-(2 * z ^ 2) / V) ≤ (p : ℝ))
    (small : 4 * p * (((rowSize + 1) * (slotCap + 1) * (cap ^ 6 * (k + 1 + k * multiplicity)) : Nat) + 1 : Rat) ≤ 1) :
    ∃ next : State (H.nibbleRelations conflict),
      (∀ test : DegreeTest n Slot, test.Passes (fun i s => H.contains i s = true) H' γ' w' next) ∧
      ∀ t ∈ tests,
        (next.uncoveredCount (fun i s => H.contains i s = true) (row t) : ℝ) ≤
          (1 - (ε : ℝ)/2) * (state.uncoveredCount (fun i s => H.contains i s = true) (row t) : ℝ) + z := by
  let incident := fun i s => H.contains i s = true
  let rule := seededRule conflictNeighbors (fun i j hi => (rightNeighbors i j).mp hi) boundedConflict
  let rates := RoundRates.calibrated cap h w ε h0 ε0 εlt keep
  let trial := fun _ : Fin n => rates.law
  let law := seededCalibratedLaw conflictNeighbors rightNeighbors boundedConflict state conflictNodup h w ε h0 ε0 εlt keep
  let q : Rat := 1 - ε/2
  let mean (t : Test) := (state.uncoveredCount incident (row t) : ℝ) * (q : ℝ)
  let limit (t : Test) := ⌊mean t + z⌋₊
  have degreeMass (test : DegreeTest n Slot) : (independentTrials trial).mass
      (badOneRoundDegree rule state incident H' γ' w' test) ≤ p := by
    have tested : ∃ anchor, test ∈ degreeTestsAt slots anchor := by
      cases test with
      | item i => exact ⟨i, item_mem_degreeTestsAt slots i⟩
      | slot s =>
        obtain ⟨i, present⟩ := anchors s
        exact ⟨i, slot_mem_degreeTestsAt slots present⟩
    obtain ⟨i, tested⟩ := tested
    have fail := real_degree_test_failure_le geometry step law neighbors adjacent cap bounded bands
      cutoff mixed exception large i test tested (fun _ _ checked _ => good checked)
    have transport := seeded_successor_mass_eq conflictNeighbors rightNeighbors boundedConflict state
      conflictNodup h w ε h0 ε0 εlt keep (fun next => ¬ test.Passes incident H' γ' w' next)
    let violates := fun seeds => ¬ test.Passes incident H' γ' w' (rule.applyRound state seeds)
    have equal : badOneRoundDegree rule state incident H' γ' w' test =
        (fun seeds => @decide (violates seeds) (Classical.propDecidable _)) := by
      funext seeds
      exact decide_eq_decide.mpr Iff.rfl
    have normalized : ((independentTrials trial).mass
      (fun seeds => @decide (violates seeds) (Classical.propDecidable _)) : ℝ) ≤ (p : ℝ)
      := transport.trans_le (fail.trans degreeFailure)
    rw [← equal] at normalized
    exact_mod_cast normalized
  have perSlot (s : Slot) (uncovered : ¬ state.CoversSlot incident s) :
      (independentTrials trial).mass (fun seeds => decide (¬ (rule.applyRound state seeds).CoversSlot incident s)) ≤ q := by
    obtain ⟨i, attached⟩ := anchors s
    have lower : (h : ℝ) * (1-γ) ≤ ((liveThrough state Finset.univ incident s).card : ℝ) := by
      rcases good (.slot s) with covered | windows
      · exact (uncovered covered).elim
      · exact windows.1
    have close : ∀ j ∈ slotRow state incident Finset.univ s, (H.nibbleRelations conflict).Neighbor i j := by
      intro j hj
      simp only [slotRow, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact .inl ((geometry.intersection i j).mpr
        ⟨s, (geometry.slots_exact i s).mp attached, hj.2⟩)
    have region := region_bounds_of_degreeTests geometry close (fun _ _ checked _ => good checked)
    exact seeded_good_slot_stay_le conflictNeighbors rightNeighbors boundedConflict conflictNodup state incident slots
      geometry step h0 ε0 εlt keep s lower region
  have rowMass : ∀ t ∈ tests, (independentTrials trial).mass (badOneRoundRow rule state incident (row t) (limit t)) ≤ p := by
    intro t ht
    have rows : (rowItems H (row t)).length ≤ rowSize * slotCap :=
      (rowItems_length_le (row t) slotCap slotBound).trans (Nat.mul_le_mul_right _ (size t ht))
    have var : (((rowItems H (row t)).length * cap ^ 2 : Nat) : ℝ) * (((cap ^ 2 * k : Nat) : ℝ) ^ 2) ≤ V :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right (cap^2) rows) (sq_nonneg _)).trans variance
    have meanBound := oneRound_uncovered_mean H rule state trial (row t) q (fun s _ => perSlot s)
    have tail := badOneRoundRow_mass_le H rule state trial (false, fun _ => false) neighbors adjacent cap cap0 bounded
      k0 uniform (row t) (distinct t ht) (mean t) V z V0 z0 var meanBound
    have final := tail.trans rowFailure
    exact_mod_cast final
  obtain ⟨seeds, pass, control⟩ := exists_good_one_round H state rule trial slots geometry.slots_exact
    tests testsDistinct row limit neighbors adjacent uniform bounded slotBound size times
    (fun i => (geometry.uniform i).le) H' γ' w' p degreeMass rowMass small
  refine ⟨rule.applyRound state seeds, pass, fun t ht => ?_⟩
  have qNonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q0
  have below : (limit t : ℝ) ≤ mean t + z := Nat.floor_le (by dsimp [mean]; positivity)
  have bound : ((rule.applyRound state seeds).uncoveredCount incident (row t) : ℝ) ≤ (limit t : ℝ) := by
    exact_mod_cast control t ht
  have qEq : (q : ℝ) = 1 - (ε : ℝ)/2 := by push_cast [q]; rfl
  rw [← qEq, mul_comm]
  exact bound.trans below

end
end WeakTotalColoring.Talagrand.NibbleConcentration
