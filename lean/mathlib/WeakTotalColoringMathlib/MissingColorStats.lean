import WeakTotalColoringMathlib.GraphFinsets
import WeakTotalColoringMathlib.KempeOccupancy

namespace WeakTotalColoring.MissingColorStats

open GraphFinsets OccupancyPotential
open scoped Classical BigOperators

noncomputable section

universe u v w

variable {V : Type u} {C : Type v} [DecidableEq V]

def matchingLeaves (G : Graph V) (missing : V → C) (v : V) (c : C) : Finset V :=
  (neighbors G v).filter fun y => missing y = c

theorem mem_matchingLeaves (G : Graph V) (missing : V → C) (v y : V) (c : C) :
    y ∈ matchingLeaves G missing v c ↔ G.Adj v y ∧ missing y = c := by
  simp [matchingLeaves, mem_neighbors]

/-- The group neighbor bound implies the first missing-color count in
Lemma 10.3 once the within-group switches have finished. -/
theorem same_missing_count_le_group {T : Type w} (G : Graph V) (missing : V → C) (group : C → T) (x : V) :
    (matchingLeaves G missing x (missing x)).card ≤
      ((neighbors G x).filter (fun y => group (missing y) = group (missing x))).card := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨adj, eq⟩ := (mem_matchingLeaves G missing x y _).mp hy
  exact Finset.mem_filter.mpr ⟨(mem_neighbors G x y).mpr adj, congrArg group eq⟩

/-- Prefer the active leaves of a color, using the whole color row
only when it has no active member. -/
def chosenLeaves (G : Graph V) (missing : V → C) (active : V → Finset V) (v : V) (c : C) : Finset V :=
  let row := matchingLeaves G missing v c
  if (active v ∩ row).Nonempty then active v ∩ row else row

theorem chosenLeaves_subset (G : Graph V) (missing : V → C) (active : V → Finset V) (v : V) (c : C) :
    chosenLeaves G missing active v c ⊆ matchingLeaves G missing v c := by
  unfold chosenLeaves
  dsimp only
  split
  · exact Finset.inter_subset_right
  · exact Finset.Subset.rfl

theorem chosenLeaves_nonempty (G : Graph V) (missing : V → C) (active : V → Finset V) (v : V) (c : C)
    (h : (matchingLeaves G missing v c).Nonempty) : (chosenLeaves G missing active v c).Nonempty := by
  unfold chosenLeaves
  dsimp only
  split
  · assumption
  · exact h

/-- Unit weight given to the tail `x` of its arc at center `v`. -/
def unitArcWeight (G : Graph V) (missing : V → C) (active : V → Finset V) (v x : V) : ℚ :=
  let selected := chosenLeaves G missing active v (missing x)
  if missing x ≠ missing v ∧ x ∈ selected then 1 / selected.card else 0

theorem unitArcWeight_range (G : Graph V) (missing : V → C) (active : V → Finset V) (v x : V) :
    0 ≤ unitArcWeight G missing active v x ∧ unitArcWeight G missing active v x ≤ 1 := by
  unfold unitArcWeight
  dsimp only
  split
  · rename_i selected
    have hc : 1 ≤ (chosenLeaves G missing active v (missing x)).card :=
      Finset.one_le_card.mpr ⟨x, selected.2⟩
    exact ⟨by positivity, div_le_self zero_le_one (by exact_mod_cast hc)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem unitArcWeight_eq_zero_of_not_adj (G : Graph V) (missing : V → C) (active : V → Finset V)
    (v x : V) (h : ¬ G.Adj v x) : unitArcWeight G missing active v x = 0 := by
  unfold unitArcWeight
  dsimp only
  split
  · rename_i selected
    exact (h ((mem_matchingLeaves G missing v x _).mp (chosenLeaves_subset G missing active v _ selected.2)).1).elim
  · rfl

/-- Each color available at a star receives total unit arc weight. -/
theorem sum_unitArcWeight_of_available (G : Graph V) (missing : V → C) (active : V → Finset V)
    (v : V) (c : C) (hAvail : c ≠ missing v) (hHit : (matchingLeaves G missing v c).Nonempty) :
    (∑ x ∈ matchingLeaves G missing v c, unitArcWeight G missing active v x) = 1 := by
  let selected := chosenLeaves G missing active v c
  have subset : selected ⊆ matchingLeaves G missing v c := chosenLeaves_subset G missing active v c
  calc
    _ = ∑ x ∈ matchingLeaves G missing v c, if x ∈ selected then (1 : ℚ) / selected.card else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hc := ((mem_matchingLeaves G missing v x c).mp hx).2
      simp [unitArcWeight, hc, hAvail, selected]
    _ = ∑ _ ∈ selected, (1 : ℚ) / selected.card := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨subset h, h⟩⟩
    _ = 1 := by
      have positive : (0 : ℚ) < selected.card := by
        exact_mod_cast Finset.card_pos.mpr (chosenLeaves_nonempty G missing active v c hHit)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel positive.ne'

end

end WeakTotalColoring.MissingColorStats
