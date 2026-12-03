import WeakTotalColoring.MatchingOscillation

namespace WeakTotalColoring.Nibble

open FiniteProbability ConflictCleanup

universe u v w

variable {S : Type u} {I : Type v}

noncomputable def chosenItems (H : MultiHypergraph S I) (conflict : ItemConflicts I)
    (state : State (H.nibbleRelations conflict)) : List I :=
  open Classical in H.items.filter (fun i => decide (state.selected i))

theorem mem_chosenItems (H : MultiHypergraph S I) (conflict : ItemConflicts I)
    (state : State (H.nibbleRelations conflict)) (i : I) :
    i ∈ chosenItems H conflict state ↔ state.selected i := by
  simp [chosenItems, H.mem_items]

theorem chosenItems_compatible (H : MultiHypergraph S I) (conflict : ItemConflicts I)
    (state : State (H.nibbleRelations conflict)) :
    H.IsMatching (chosenItems H conflict state) ∧
      (chosenItems H conflict state).Pairwise (fun a b => conflict.adjacent a b = false) := by
  have nodup : (chosenItems H conflict state).Nodup := H.items_nodup.filter _
  have pairs : (chosenItems H conflict state).Pairwise ((H.nibbleRelations conflict).Compatible) := by
    apply nodup.imp_of_mem
    intro i j first second different
    exact state.matching different ((mem_chosenItems H conflict state i).mp first)
      ((mem_chosenItems H conflict state j).mp second)
  constructor
  · apply pairs.imp
    intro a b issue s ha
    exact Bool.eq_false_iff.mpr (fun hb => issue.1 ⟨s, ha, hb⟩)
  · exact pairs.imp (fun issue => Bool.eq_false_iff.mpr issue.2)

theorem chosenItems_covers_iff (H : MultiHypergraph S I) (conflict : ItemConflicts I)
    (state : State (H.nibbleRelations conflict)) (s : S) :
    H.Covers (chosenItems H conflict state) s ↔ ∃ i, state.selected i ∧ H.contains i s = true := by
  unfold MultiHypergraph.Covers
  simp only [mem_chosenItems]

theorem exists_matching_meets_rows_of_mass_bounds {n : Nat} {Seed : Type v} {Test : Type w} [DecidableEq Test]
    (H : MultiHypergraph S (Fin n)) (conflict : ItemConflicts (Fin n))
    (initial : State (H.nibbleRelations conflict)) (rules : Nat → LocalRule (H.nibbleRelations conflict) Seed)
    (rounds : Nat) (fallback : Seed) (trial : Fin n → FiniteProbability (Fin rounds → Seed))
    (tests : List Test) (nodup : tests.Nodup) (row : Test → List S) (limit : Test → Nat)
    (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ (H.nibbleRelations conflict).Neighbor i j)
    {cap rowSize slotCap multiplicity k : Nat} (uniform : H.IsUniform k)
    (degree : ∀ i, (neighbors i).length ≤ cap) (slotBound : ∀ s, H.degree s ≤ slotCap)
    (size : ∀ t ∈ tests, (row t).length ≤ rowSize)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (p : Rat)
    (massBound : ∀ t ∈ tests, (independentTrials trial).mass
      (badCoverage rules initial rounds fallback (fun i s => H.contains i s = true) (row t) (limit t)) ≤ p)
    (small : 4 * p * ((rowSize * slotCap * (cap ^ (2 * rounds + 2 * rounds) * (k * multiplicity)) : Nat) +
      1 : Rat) ≤ 1) :
    ∃ chosen : List (Fin n), H.IsMatching chosen ∧
      chosen.Pairwise (fun i j => conflict.adjacent i j = false) ∧
      ∀ t ∈ tests, ((row t).filter (fun s => open Classical in decide (¬ H.Covers chosen s))).length ≤ limit t := by
  let roots := fun t => if t ∈ tests then rowItems H (row t) else []
  have lookup : ∀ t i, i ∈ roots t → t ∈ testsAtItem H tests row i := by
    intro t i hit
    by_cases ht : t ∈ tests
    · exact mem_testsAtItem_of_row tests row ht (by simpa only [roots, if_pos ht] using hit)
    · simp [roots, ht] at hit
  have rootSize : ∀ t ∈ tests, (roots t).length ≤ rowSize * slotCap := by
    intro t ht
    rw [show roots t = rowItems H (row t) from if_pos ht]
    exact Nat.le_trans (rowItems_length_le _ slotCap slotBound) (Nat.mul_le_mul_right _ (size t ht))
  have allIncident : ∀ t ∈ tests, ∀ i s, s ∈ row t → H.contains i s = true → i ∈ roots t := by
    intro t ht i s listed contains
    rw [show roots t = rowItems H (row t) from if_pos ht]
    exact (mem_rowItems (row t) i).mpr ⟨s, listed, contains⟩
  obtain ⟨final, result⟩ := exists_matching_meeting_tests initial rules rounds fallback trial
    (fun i s => H.contains i s = true) tests nodup row limit neighbors adjacent roots
    (testsAtItem H tests row) lookup allIncident cap (rowSize * slotCap) (k * multiplicity) p degree rootSize
    (testsAtItem_length_le tests row uniform times) massBound small
  obtain ⟨matching, compatible⟩ := chosenItems_compatible H conflict final
  refine ⟨chosenItems H conflict final, matching, compatible, ?_⟩
  intro t ht
  have bound := result t ht
  unfold State.uncoveredCount State.count at bound
  have filterEq : ((row t).filter (fun s => open Classical in
      decide (¬ H.Covers (chosenItems H conflict final) s))) =
      (row t).filter (fun s => @decide (¬ final.CoversSlot (fun i s => H.contains i s = true) s)
        (Classical.propDecidable _)) := by
    apply List.filter_congr
    intro s _
    exact decide_eq_decide.mpr (not_congr (chosenItems_covers_iff H conflict final s))
  rw [filterEq]
  exact bound

end WeakTotalColoring.Nibble
