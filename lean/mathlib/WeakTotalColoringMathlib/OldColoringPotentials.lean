import WeakTotalColoringMathlib.MissingColorArcWeights
import WeakTotalColoringMathlib.OccupancyInitial

namespace WeakTotalColoring.OldColoringBasic

open GraphFinsets OccupancyPotential
open scoped Classical BigOperators

noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V]

def groupNeighborCap : Nat := 2 * (2 ^ 160 + 1)

/-- The manuscript's initial occupancy estimate on the actual star
rows. Outside the rooted vertex's palette group its probabilities vanish. -/
theorem initial_occupancy_ge (G : Graph V) {D N : Nat} (regular : G.Regular D)
    (large : 10 ^ 6 ≤ N) (p : V → ℝ) (group : V → Prop) [DecidablePred group] (x : V)
    (nonneg : ∀ y, 0 ≤ p y) (cap : ∀ y, p y ≤ (1 + 1 / 100000 : ℝ) / N)
    (outside : ∀ y, ¬ group y → p y = 0)
    (rowSize : (∑ v ∈ neighbors G x, (((neighbors G v).erase x).filter group).card : ℝ) ≤
      (1 + 1 / 100000 : ℝ) * N * D) :
    (0.63210 : ℝ) * D ≤ KempeOccupancy.potential G (neighbors G) p x := by
  have centers : (G.vertices.toFinset.filter fun v => x ∈ neighbors G v) = neighbors G x := by
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, G.mem_vertices, true_and, mem_neighbors]
    exact ⟨G.adj_symm, G.adj_symm⟩
  have same (v : V) : rowMoment p ((neighbors G v).erase x) 0 =
      rowMoment p (((neighbors G v).erase x).filter group) 0 := by
    rw [← rowMoment_filter p]
    apply rowMoment_congr
    intro y _
    by_cases yes : group y
    · simp [yes]
    · simp [yes, outside y yes]
  unfold KempeOccupancy.potential
  rw [← Finset.sum_filter, centers]
  simp only [same]
  have bound := initial_average_ge (neighbors G x) (fun v => ((neighbors G v).erase x).filter group) p N
    large nonneg cap (by simpa only [neighbors_card, regular x] using rowSize)
  simpa only [neighbors_card, regular x] using bound

private theorem lower_telescope (t : Nat) (value error : Nat → ℝ) (loss : ℝ)
    (step : ∀ j < t, value j ≤ value (j + 1) + error j + loss) :
    value 0 ≤ value t + (∑ j ∈ Finset.range t, error j) + (t : ℝ) * loss := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prior := ih (fun j h => step j (h.trans (Nat.lt_succ_self t)))
    have next := step t (Nat.lt_succ_self t)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- The cumulative occupancy drift and deactivation loss leave enough
weight to pay for every same-color center at the terminal stage. -/
theorem terminal_occupancy_ge {D D₂ t : Nat} (value error : Nat → ℝ)
    (large : 10000 * groupNeighborCap ≤ D) (few : t ≤ 320)
    (codegree : (D₂ : ℝ) ≤ 10 ^ (-24 : Int) * (D : ℝ))
    (initial : (0.63210 : ℝ) * D ≤ value 0)
    (step : ∀ j < t, value j ≤ value (j + 1) + error j + D₂)
    (totalError : (∑ j ∈ Finset.range t, error j) ≤ (3 / 10 ^ 8 : ℝ) * D) :
    (0.631 : ℝ) * D + groupNeighborCap ≤ value t := by
  have telescope := lower_telescope t value error D₂ step
  have sameSize : (10000 : ℝ) * groupNeighborCap ≤ D := by exact_mod_cast large
  have lost := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few : (t : ℝ) ≤ 320)
    (Nat.cast_nonneg D₂)
  have D0 : 0 ≤ (D : ℝ) := by positivity
  norm_num at codegree totalError lost initial ⊢
  linarith only [telescope, sameSize, lost, codegree, totalError, initial, D0]

/-- A terminal absence count below `0.608D` supplies the number of
available colors used by the exact arc-weight bounds. -/
theorem available_ge_of_absent_le [Fintype C] (G : Graph V) (missing : V → C) {D : Nat}
    (palette : Fintype.card C = D + 1) (x : V)
    (absent : ((Finset.univ \ (neighbors G x).image missing).card : ℝ) ≤ (0.608 : ℝ) * D) :
    (0.39 : ℚ) * D ≤ (MissingColorStats.availableColors G missing x).card := by
  have count := MissingColorStats.availableColors_card_add_absent_ge G missing x
  rw [palette] at count
  have count' : (D : ℝ) + 1 ≤ (MissingColorStats.availableColors G missing x).card +
      (Finset.univ \ (neighbors G x).image missing).card + 1 := by exact_mod_cast count
  have D0 : 0 ≤ (D : ℝ) := by positivity
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  norm_num at *
  linarith

end

end WeakTotalColoring.OldColoringBasic
