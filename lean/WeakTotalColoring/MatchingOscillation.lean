import WeakTotalColoring.CleanupTests
import WeakTotalColoring.MatchingTests

namespace WeakTotalColoring.Nibble

universe u v

variable {S : Type u} {Seed : Type v} {n : Nat} {R : Relations (Fin n)}

open ConflictCleanup

/-- Coordinates read by a coverage row after the specified number of
neighborhood steps. Repetitions do not affect the read set. -/
noncomputable def rowInputs (H : MultiHypergraph S (Fin n)) (neighbors : Fin n → List (Fin n))
    (radius : Nat) (row : List S) : List (Fin n) :=
  (rowItems H row).flatMap (ballList neighbors radius)

/-- Slots that one coordinate can affect after the specified radius. -/
def affectedSlots (H : MultiHypergraph S (Fin n)) (neighbors : Fin n → List (Fin n))
    (radius : Nat) (changed : Fin n) : List S :=
  (ballList neighbors radius changed).flatMap fun i => H.slots.filter (H.contains i)

theorem rowInputs_length_le (H : MultiHypergraph S (Fin n)) (neighbors : Fin n → List (Fin n))
    (radius cap : Nat) (degree : ∀ i, (neighbors i).length ≤ cap) (row : List S) :
    (rowInputs H neighbors radius row).length ≤ (rowItems H row).length * cap ^ radius :=
  flatMap_length_le _ _ _ (fun i _ => ballList_length_le neighbors cap degree radius i)

theorem affectedSlots_length_le (H : MultiHypergraph S (Fin n))
    (neighbors : Fin n → List (Fin n)) (radius cap : Nat)
    (degree : ∀ i, (neighbors i).length ≤ cap) {k : Nat}
    (uniform : H.IsUniform k) (changed : Fin n) :
    (affectedSlots H neighbors radius changed).length ≤ cap ^ radius * k := by
  apply Nat.le_trans (flatMap_length_le _ _ k (fun i _ => Nat.le_of_eq (uniform i)))
  exact Nat.mul_le_mul_right _ (ballList_length_le neighbors cap degree radius changed)

private theorem affectedSlot_of_reach (H : MultiHypergraph S (Fin n)) (R : Relations (Fin n))
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    {radius : Nat} {changed i : Fin n} (reaches : R.Within radius i changed) {slot : S}
    (incident : H.contains i slot = true) : slot ∈ affectedSlots H neighbors radius changed := by
  apply List.mem_flatMap.mpr
  exact ⟨i, (mem_ballList_iff R neighbors adjacent _ _ _).mpr (R.within_symm reaches),
    List.mem_filter.mpr ⟨H.mem_slots slot, incident⟩⟩

/-- Changing one item's history can affect coverage only in the slots
incident with its finite item neighborhood. -/
theorem uncoveredCount_after_change_le (H : MultiHypergraph S (Fin n))
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (cap : Nat) (degree : ∀ i, (neighbors i).length ≤ cap)
    {k : Nat} (uniform : H.IsUniform k) (rules : Nat → LocalRule R Seed) (initial : State R)
    (rounds : Nat) (fallback : Seed) (row : List S) (distinct : row.Nodup)
    (changed : Fin n) (x y : Fin n → Fin rounds → Seed)
    (same : ∀ j, j ≠ changed → x j = y j) :
    let A := LocalRule.runLocal rules (timeSeeds rounds fallback x) initial rounds
    let B := LocalRule.runLocal rules (timeSeeds rounds fallback y) initial rounds
    let incident := fun (i : Fin n) s => H.contains i s = true
    A.uncoveredCount incident row ≤ B.uncoveredCount incident row +
      (open Classical in if changed ∈ rowInputs H neighbors (2 * rounds) row then cap ^ (2 * rounds) * k else 0) := by
  classical
  let radius := 2 * rounds
  let A := LocalRule.runLocal rules (timeSeeds rounds fallback x) initial rounds
  let B := LocalRule.runLocal rules (timeSeeds rounds fallback y) initial rounds
  let incident := fun (i : Fin n) s => H.contains i s = true
  let affected := affectedSlots H neighbors radius changed
  have cover_same (slot : S) (outside : slot ∉ affected) :
      A.CoversSlot incident slot ↔ B.CoversSlot incident slot := by
    have transfer (i : Fin n) (hit : H.contains i slot = true) : A.AgreesAt B i := by
      apply LocalRule.runLocal_agrees
      · intro j _; exact ⟨Iff.rfl, Iff.rfl⟩
      · intro t ht j close
        have other : j ≠ changed := fun eq => outside
          (affectedSlot_of_reach H R neighbors adjacent (eq ▸ close) hit)
        simp only [timeSeeds, dif_pos ht, same j other]
    exact ⟨fun ⟨i, chosen, hit⟩ => ⟨i, (transfer i hit).1.mp chosen, hit⟩,
      fun ⟨i, chosen, hit⟩ => ⟨i, (transfer i hit).1.mpr chosen, hit⟩⟩
  let changedRow := row.filter fun s => decide (s ∈ affected)
  have rows_le : A.uncoveredCount incident row ≤ B.uncoveredCount incident row + changedRow.length := by
    unfold State.uncoveredCount State.count
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset (distinct.filter _)
    intro s hs
    obtain ⟨listed, notCovered⟩ := List.mem_filter.mp hs
    have outside : ¬ A.CoversSlot incident s := by simpa only [decide_eq_true_iff] using notCovered
    by_cases touched : s ∈ affected
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨listed, decide_eq_true touched⟩)
    · apply List.mem_append_left _
      apply List.mem_filter.mpr
      refine ⟨listed, ?_⟩
      simp only [decide_eq_true_iff]
      exact fun h => outside ((cover_same s touched).mpr h)
  apply Nat.le_trans rows_le
  apply Nat.add_le_add_left
  by_cases reads : changed ∈ rowInputs H neighbors radius row
  · rw [if_pos reads]
    have included : changedRow ⊆ affected := fun _ listed => of_decide_eq_true (List.mem_filter.mp listed).2
    exact Nat.le_trans (List.Nodup.length_le_of_subset (distinct.filter _) included)
      (affectedSlots_length_le H neighbors radius cap degree uniform changed)
  · rw [if_neg reads]
    have empty : changedRow = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s listed h
      obtain ⟨i, reaches, present⟩ := List.mem_flatMap.mp (of_decide_eq_true h : s ∈ affected)
      have incident := (List.mem_filter.mp present).2
      have start := (mem_rowItems row i).mpr ⟨s, listed, incident⟩
      have close := (mem_ballList_iff R neighbors adjacent _ _ _).mp reaches
      exact reads (List.mem_flatMap.mpr ⟨i, start, (mem_ballList_iff R neighbors adjacent _ _ _).mpr
        (R.within_symm close)⟩)
    rw [empty]
    exact Nat.le_refl _

end WeakTotalColoring.Nibble
