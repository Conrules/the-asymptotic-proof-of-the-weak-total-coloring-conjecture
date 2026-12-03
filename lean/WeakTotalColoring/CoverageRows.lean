import WeakTotalColoring.DegreeProjection
import WeakTotalColoring.IndexHypergraph

namespace WeakTotalColoring.MultiHypergraph

universe u v w z
variable {S : Type u} {I : Type v} {T : Type w} {J : Type z}

/-- The count of positions of the row left uncovered by the chosen items. -/
noncomputable def uncoveredIn (H : MultiHypergraph S I) (chosen : List I) (row : List S) : Nat :=
  (row.filter (fun s => open Classical in decide (¬ H.Covers chosen s))).length

theorem uncoveredIn_map_of_covers (H : MultiHypergraph S I) (chosen : List I)
    (K : MultiHypergraph T J) (chosen' : List J) (mapSlot : S → T) (row : List S)
    (coverage : ∀ s ∈ row, H.Covers chosen s ↔ K.Covers chosen' (mapSlot s)) :
    H.uncoveredIn chosen row = K.uncoveredIn chosen' (row.map mapSlot) := by
  unfold uncoveredIn
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro s atRow
  exact decide_eq_decide.mpr (not_congr (coverage s atRow))

theorem uncoveredIn_indexed (H : MultiHypergraph S I) (conflict : ItemConflicts I)
    (chosen : List (Fin H.items.length)) (matching : H.indexed.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => (H.indexedConflicts conflict).adjacent i j = false))
    (row : List S) :
    H.uncoveredIn (chosen.map H.itemAtIndex) row = H.indexed.uncoveredIn chosen row := by
  have cover := (H.indexed_matching_projects conflict chosen matching compatible).2.2
  simpa using uncoveredIn_map_of_covers H (chosen.map H.itemAtIndex) H.indexed chosen id row (fun s _ => cover s)

end WeakTotalColoring.MultiHypergraph
