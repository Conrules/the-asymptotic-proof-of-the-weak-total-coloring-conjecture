import WeakTotalColoring.ConflictCounts

namespace WeakTotalColoring

universe u v w z

namespace MultiHypergraph

variable {S : Type u} {I : Type v} (H : MultiHypergraph S I)

def itemAtIndex (i : Fin H.items.length) : I := H.items[i.val]'i.isLt

theorem itemAtIndex_injective {i j : Fin H.items.length} (same : H.itemAtIndex i = H.itemAtIndex j) :
    i = j :=
  Fin.ext ((List.getElem_inj H.items_nodup).mp same)

theorem map_itemAtIndex : (List.finRange H.items.length).map H.itemAtIndex = H.items := by
  rw [List.finRange, List.map_ofFn]
  exact List.ofFn_getElem

/-- Give each item its index in the existing enumeration. Slots and
parallel item identities are preserved. -/
def indexed : MultiHypergraph S (Fin H.items.length) where
  slots := H.slots
  items := List.finRange H.items.length
  slots_nodup := H.slots_nodup
  items_nodup := List.nodup_finRange _
  mem_slots := H.mem_slots
  mem_items := List.mem_finRange
  contains i := H.contains (H.itemAtIndex i)
  nonempty_item i := H.nonempty_item (H.itemAtIndex i)

theorem indexed_filtered_length (test : I → Bool) :
    (H.indexed.items.filter (fun i => test (H.itemAtIndex i))).length =
      (H.items.filter test).length := by
  calc
    _ = ((H.indexed.items.filter (fun i => test (H.itemAtIndex i))).map H.itemAtIndex).length :=
      (List.length_map H.itemAtIndex).symm
    _ = ((H.indexed.items.map H.itemAtIndex).filter test).length := by
      simp only [List.filter_map, Function.comp_def]
    _ = _ := by rw [show H.indexed.items.map H.itemAtIndex = H.items from H.map_itemAtIndex]

theorem indexed_degree (s : S) : H.indexed.degree s = H.degree s :=
  H.indexed_filtered_length (fun i => H.contains i s)

theorem indexed_codegree (s t : S) : H.indexed.codegree s t = H.codegree s t := by
  simp only [codegree, incident, List.filter_filter]
  exact H.indexed_filtered_length (fun i => H.contains i t && H.contains i s)

theorem indexed_isUniform {k : Nat} (uniform : H.IsUniform k) : H.indexed.IsUniform k :=
  fun i => uniform (H.itemAtIndex i)

def indexedConflicts (conflict : ItemConflicts I) : ItemConflicts (Fin H.items.length) where
  adjacent i j := conflict.adjacent (H.itemAtIndex i) (H.itemAtIndex j)
  symmetric i j := conflict.symmetric (H.itemAtIndex i) (H.itemAtIndex j)
  irreflexive i := conflict.irreflexive (H.itemAtIndex i)

theorem indexed_matching_projects (conflict : ItemConflicts I) (chosen : List (Fin H.items.length))
    (matching : H.indexed.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => (H.indexedConflicts conflict).adjacent i j = false)) :
    H.IsMatching (chosen.map H.itemAtIndex) ∧
      (chosen.map H.itemAtIndex).Pairwise (fun i j => conflict.adjacent i j = false) ∧
      ∀ s, H.Covers (chosen.map H.itemAtIndex) s ↔ H.indexed.Covers chosen s := by
  refine ⟨List.pairwise_map.mpr matching, List.pairwise_map.mpr compatible, ?_⟩
  intro s
  constructor
  · rintro ⟨i, listed, covers⟩
    obtain ⟨j, h, rfl⟩ := List.mem_map.mp listed
    exact ⟨j, h, covers⟩
  · rintro ⟨i, listed, covers⟩
    exact ⟨H.itemAtIndex i, List.mem_map.mpr ⟨i, listed, rfl⟩, covers⟩

end MultiHypergraph

namespace LabelledConflictHost

variable {V : Type w} {S : Type u} {I : Type v} {C : Type z}
variable {G : Graph V} {H : MultiHypergraph S I}

def indexed (d : LabelledConflictHost G H C) : LabelledConflictHost G H.indexed C where
  conflict := H.indexedConflicts d.conflict
  labels i := d.labels (H.itemAtIndex i)
  unique_label ha hb := H.itemAtIndex_injective (d.unique_label ha hb)
  conflict_label := d.conflict_label

end LabelledConflictHost
end WeakTotalColoring
