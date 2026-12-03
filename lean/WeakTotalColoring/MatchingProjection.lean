import WeakTotalColoring.FillLowSlots
import WeakTotalColoring.CompletionRows
import WeakTotalColoring.CoverageRows

namespace WeakTotalColoring.ConflictCleanup

open DegreeCompletion

universe u
variable {S : Type u} {n : Nat} {H : MultiHypergraph S (Fin n)} {k : Nat}

/-- Project a matching from the second completed host and charge its
dummy items to low-degree slots of the corresponding original row. -/
theorem project_filled_indexed_matching (sample : ConflictCleanup H) (zero : Fin k)
    (d threshold : Nat) (w : Word k d) (chosen : List (Fin (sample.filledHost zero d threshold).items.length))
    (matching : (sample.filledHost zero d threshold).indexed.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => ((sample.filledHost zero d threshold).indexedConflicts
      (sample.filledConflicts zero d threshold)).adjacent i j = false)) :
    ∃ original : List (Fin n), H.IsMatching original ∧
      original.Pairwise (fun i j => sample.conflict.adjacent i j = false) ∧
      ∀ row : List S, row.Nodup →
        H.uncoveredIn original row ≤
          (sample.filledHost zero d threshold).indexed.uncoveredIn chosen (row.map (fun s => (s, w))) +
          lowSlotCount H row threshold sample.kept := by
  let F := sample.filledHost zero d threshold
  let C := sample.filledConflicts zero d threshold
  obtain ⟨isMatching, noConflict, _⟩ := F.indexed_matching_projects C chosen matching compatible
  obtain ⟨original, originalMatch, originalCompat, cost⟩ := sample.project_completed_retained_matching
    (zero := zero) (sample.fillDeficit_le d threshold) w (chosen.map F.itemAtIndex) isMatching noConflict
  refine ⟨original, originalMatch, originalCompat, ?_⟩
  intro row distinct
  have filled := sample.fillDeficit_touches_le d threshold row distinct
  have equality := F.uncoveredIn_indexed C chosen matching compatible (row.map (fun s => (s, w)))
  have projected :
      H.uncoveredIn original row ≤ F.uncoveredIn (chosen.map F.itemAtIndex) (row.map (fun s => (s, w))) +
        (row.filter (fun s => decide (0 < sample.fillDeficit d threshold s))).length := by
    unfold MultiHypergraph.uncoveredIn
    rw [List.filter_map, List.length_map]
    exact cost row
  rw [equality] at projected
  exact Nat.le_trans projected (Nat.add_le_add_left filled _)

end WeakTotalColoring.ConflictCleanup

namespace WeakTotalColoring.DegreeCompletion

universe u v
variable {S : Type u} {I : Type v} {H : MultiHypergraph S I} {k d : Nat}

/-- The first completion adds no incidences at target slots, so its
projection preserves their coverage exactly. -/
theorem project_target_indexed_matching (zero : Fin k) (target : S → Bool)
    (conflict : ItemConflicts I) (w : Word k d) :
    let cap := nontargetDeficit_le H target d
    let F := completed (zero := zero) cap H
    ∀ (chosen : List (Fin F.items.length)), F.indexed.IsMatching chosen →
      chosen.Pairwise (fun i j => (F.indexedConflicts (completedConflicts conflict)).adjacent i j = false) →
    ∃ original : List I, H.IsMatching original ∧
      original.Pairwise (fun i j => conflict.adjacent i j = false) ∧
      ∀ row : List S, (∀ s ∈ row, target s = true) →
        H.uncoveredIn original row = F.indexed.uncoveredIn chosen (row.map (fun s => (s, w))) := by
  let cap := nontargetDeficit_le H target d
  let F := completed (zero := zero) cap H
  change ∀ (chosen : List (Fin F.items.length)), F.indexed.IsMatching chosen →
    chosen.Pairwise (fun i j => (F.indexedConflicts (completedConflicts conflict)).adjacent i j = false) → _
  intro chosen matching compatible
  let selected := chosen.map F.itemAtIndex
  obtain ⟨first, second, coverage⟩ :=
    F.indexed_matching_projects (completedConflicts conflict) chosen matching compatible
  let original := projectChosen w selected
  refine ⟨original, projectChosen_matching cap w selected first,
    projectChosen_avoids_conflicts w selected conflict second, ?_⟩
  intro row rowTargets
  apply MultiHypergraph.uncoveredIn_map_of_covers
  intro s hs
  exact (projectChosen_covers_iff_at_zero cap w selected s
    (nontargetDeficit_zero_of_target H target d (rowTargets s hs))).trans (coverage (s, w))

end WeakTotalColoring.DegreeCompletion
