import Mathlib.Data.Rat.BigOperators
import WeakTotalColoringMathlib.MissingColorStats

namespace WeakTotalColoring.MissingColorStats

open GraphFinsets OccupancyPotential
open scoped Classical BigOperators

noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V]

variable (G : Graph V) (missing : V → C) (active : V → Finset V)

def availableColors (v : V) : Finset C := ((neighbors G v).image missing).erase (missing v)

theorem mem_availableColors (v : V) (c : C) : c ∈ availableColors G missing v ↔
    c ≠ missing v ∧ (matchingLeaves G missing v c).Nonempty := by
  simp [availableColors, matchingLeaves, Finset.Nonempty, Finset.mem_image, and_comm]

theorem availableColors_card_add_absent_ge [Fintype C] (v : V) :
    Fintype.card C ≤ (availableColors G missing v).card + (Finset.univ \ (neighbors G v).image missing).card + 1 := by
  have absent := Finset.card_sdiff_of_subset (Finset.subset_univ ((neighbors G v).image missing))
  have bound : ((neighbors G v).image missing).card ≤ (availableColors G missing v).card + 1 := by
    unfold availableColors
    by_cases hit : missing v ∈ (neighbors G v).image missing
    · rw [Finset.card_erase_of_mem hit]; omega
    · rw [Finset.erase_eq_of_notMem hit]; omega
  simp only [Finset.card_univ] at absent
  have subset := Finset.card_le_card (Finset.subset_univ ((neighbors G v).image missing))
  simp only [Finset.card_univ] at subset
  omega

def tailWeight (x : V) : ℚ := (99 / 100) * ∑ v ∈ G.vertices.toFinset, unitArcWeight G missing active v x

def centerWeight (v : V) : ℚ := (99 / 100) * ∑ x ∈ neighbors G v, unitArcWeight G missing active v x

theorem tailWeight_le_degree (x : V) : tailWeight G missing active x ≤ (99 / 100) * G.degree x := by
  unfold tailWeight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have neighborsOnly : (∑ v ∈ G.vertices.toFinset, unitArcWeight G missing active v x) =
      ∑ v ∈ neighbors G x, unitArcWeight G missing active v x := by
    symm
    apply Finset.sum_subset (fun v _ => List.mem_toFinset.mpr (G.mem_vertices v))
    intro v _ no
    apply unitArcWeight_eq_zero_of_not_adj
    exact fun adj => no ((mem_neighbors G x v).mpr (G.adj_symm adj))
  rw [neighborsOnly]
  calc
    _ ≤ ∑ _ ∈ neighbors G x, (1 : ℚ) := Finset.sum_le_sum fun v _ => (unitArcWeight_range G missing active v x).2
    _ = _ := by simp [neighbors_card]

theorem centerWeight_eq_available [Fintype C] (v : V) :
    centerWeight G missing active v = (99 / 100) * (availableColors G missing v).card := by
  have perColor (c : C) :
      (∑ x ∈ matchingLeaves G missing v c, unitArcWeight G missing active v x) =
        if c ∈ availableColors G missing v then 1 else 0 := by
    by_cases avail : c ∈ availableColors G missing v
    · rw [if_pos avail]
      obtain ⟨diff, nonempty⟩ := (mem_availableColors G missing v c).mp avail
      exact sum_unitArcWeight_of_available G missing active v c diff nonempty
    · rw [if_neg avail]
      by_cases diff : c ≠ missing v
      · have empty : matchingLeaves G missing v c = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (fun hit => avail ((mem_availableColors G missing v c).mpr ⟨diff, hit⟩))
        simp [empty]
      · apply Finset.sum_eq_zero
        intro x hx
        have eq := ((mem_matchingLeaves G missing v x c).mp hx).2
        simp [unitArcWeight, eq, not_ne_iff.mp diff]
  unfold centerWeight
  congr 1
  rw [← Finset.sum_fiberwise (neighbors G v) missing (fun x => unitArcWeight G missing active v x)]
  change (∑ c, ∑ x ∈ matchingLeaves G missing v c, unitArcWeight G missing active v x) = _
  simp only [perColor, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem cast_unitArcWeight_active_eq_moment
    (neighbor : ∀ v y, y ∈ active v → G.Adj v y) (v x : V) (hx : x ∈ active v) (different : missing x ≠ missing v) :
    (unitArcWeight G missing active v x : ℝ) =
      rowMoment (fun y => if missing y = missing x then 1 else 0) ((active v).erase x) 0 := by
  let selected := active v ∩ matchingLeaves G missing v (missing x)
  have hxSel : x ∈ selected := Finset.mem_inter.mpr ⟨hx, (mem_matchingLeaves G missing v x _).mpr ⟨neighbor v x hx, rfl⟩⟩
  have nonempty : selected.Nonempty := ⟨x, hxSel⟩
  have eq : ((active v).erase x).filter (fun y => missing y = missing x) = selected.erase x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, selected, mem_matchingLeaves]
    constructor
    · rintro ⟨⟨diff, kept⟩, color⟩
      exact ⟨diff, kept, neighbor v y kept, color⟩
    · rintro ⟨diff, kept, _, color⟩
      exact ⟨⟨diff, kept⟩, color⟩
  calc
    _ = 1 / (selected.card : ℝ) := by
      have chosenEq : chosenLeaves G missing active v (missing x) = selected := if_pos nonempty
      unfold unitArcWeight
      simp [chosenEq, hxSel, different]
    _ = _ := by
      rw [rowMoment_indicator_filter, eq, Nat.cast_zero, zero_add]
      congr 1
      exact_mod_cast (Finset.card_erase_add_one hxSel).symm

/-- Terminal occupancy is converted to incoming arc weight at all
centers except those that also miss the same color. -/
theorem terminal_le_unitTail_add_same
    (neighbor : ∀ v y, y ∈ active v → G.Adj v y) (x : V) :
    KempeOccupancy.potential G active (fun y => if missing y = missing x then 1 else 0) x ≤
      (∑ v ∈ G.vertices.toFinset, (unitArcWeight G missing active v x : ℝ)) +
        (matchingLeaves G missing x (missing x)).card := by
  classical
  have count : ((matchingLeaves G missing x (missing x)).card : ℝ) =
      ∑ v ∈ G.vertices.toFinset, if G.Adj x v ∧ missing v = missing x then 1 else 0 := by
    rw [← Finset.sum_filter]
    have eq : (G.vertices.toFinset.filter fun v => G.Adj x v ∧ missing v = missing x) =
        matchingLeaves G missing x (missing x) := by
      ext v
      simp [List.mem_toFinset, G.mem_vertices, mem_matchingLeaves]
    simp [eq]
  rw [KempeOccupancy.potential, count, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have nonneg : (0 : ℝ) ≤ (unitArcWeight G missing active v x : ℝ) := by
    exact_mod_cast (unitArcWeight_range G missing active v x).1
  by_cases hx : x ∈ active v
  · rw [if_pos hx]
    by_cases same : missing x = missing v
    · rw [if_pos ⟨G.adj_symm (neighbor v x hx), same.symm⟩]
      exact (rowMoment_le_one _ _ _ (fun y => by split <;> norm_num) (fun y => by split <;> norm_num)).trans
        (le_add_of_nonneg_left nonneg)
    · rw [if_neg (fun h => same h.2.symm), add_zero]
      exact (cast_unitArcWeight_active_eq_moment G missing active neighbor v x hx same).ge
  · rw [if_neg hx]
    exact add_nonneg nonneg (by split <;> norm_num)

/-- The constants at the end of Lemma 10.3 follow from the terminal
occupancy, same-color count, and available-color count. -/
theorem weight_bounds_of_terminal [Fintype C] {D K : Nat} (regular : G.Regular D)
    (neighbor : ∀ v y, y ∈ active v → G.Adj v y) (x : V)
    (terminal : (0.631 : ℝ) * D + K ≤ KempeOccupancy.potential G active
      (fun y => if missing y = missing x then 1 else 0) x)
    (sameBound : (matchingLeaves G missing x (missing x)).card ≤ K)
    (available : (0.39 : ℚ) * D ≤ (availableColors G missing x).card) :
    (1.01079 : ℚ) * D ≤ tailWeight G missing active x + centerWeight G missing active x ∧
      tailWeight G missing active x ≤ (0.99 : ℚ) * D := by
  have loss := terminal_le_unitTail_add_same G missing active neighbor x
  have lossBound : ((matchingLeaves G missing x (missing x)).card : ℝ) ≤ K := Nat.cast_le.mpr sameBound
  have incoming : (0.631 : ℝ) * D ≤ ∑ v ∈ G.vertices.toFinset, (unitArcWeight G missing active v x : ℝ) := by
    linarith
  have incomingRat : (0.631 : ℚ) * D ≤ ∑ v ∈ G.vertices.toFinset, unitArcWeight G missing active v x := by
    have incoming' : (631 / 1000 : ℝ) * D ≤ ∑ v ∈ G.vertices.toFinset, (unitArcWeight G missing active v x : ℝ) := by
      simpa only [show (631 / 1000 : ℝ) = 0.631 by norm_num] using incoming
    rw [show (0.631 : ℚ) = 631 / 1000 by norm_num]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast [Rat.cast_sum]
    exact incoming'
  constructor
  · rw [tailWeight, centerWeight_eq_available]
    linarith [mul_le_mul_of_nonneg_left incomingRat (by norm_num : (0 : ℚ) ≤ 99 / 100),
      mul_le_mul_of_nonneg_left available (by norm_num : (0 : ℚ) ≤ 99 / 100)]
  · simpa only [regular x, show (0.99 : ℚ) = 99 / 100 by norm_num] using tailWeight_le_degree G missing active x

end

end WeakTotalColoring.MissingColorStats
