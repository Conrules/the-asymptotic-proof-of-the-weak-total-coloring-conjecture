import WeakTotalColoring.CompletedConflictHost
import WeakTotalColoring.CleanupTests

namespace WeakTotalColoring.ConflictCleanup

open DegreeCompletion

universe u v

variable {S : Type u} {I : Type v} {H : MultiHypergraph S I}

noncomputable def fillDeficit (d : ConflictCleanup H) (targetDegree threshold : Nat) (s : S) : Nat :=
  if d.retained.degree s < threshold then targetDegree - d.retained.degree s else 0

theorem fillDeficit_le (d : ConflictCleanup H) (targetDegree threshold : Nat) (s : S) :
    d.fillDeficit targetDegree threshold s ≤ targetDegree := by
  unfold fillDeficit
  split <;> omega

noncomputable def filledHost (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat) :
    MultiHypergraph (CopiedSlot S k targetDegree)
      (CompletedItem {i : I // d.kept i = true} zero targetDegree (d.fillDeficit targetDegree threshold)) :=
  completed (zero := zero) (d.fillDeficit_le targetDegree threshold) d.retained

noncomputable def filledConflicts (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat) :
    ItemConflicts (CompletedItem {i : I // d.kept i = true} zero targetDegree
      (d.fillDeficit targetDegree threshold)) :=
  completedConflicts d.retainedConflicts

theorem filledHost_degree (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    {targetDegree threshold : Nat} (low : threshold ≤ targetDegree)
    (x : CopiedSlot S k targetDegree) :
    (d.filledHost zero targetDegree threshold).degree x =
      if d.retained.degree x.1 < threshold then targetDegree else d.retained.degree x.1 := by
  unfold filledHost
  rw [completed_degree]
  unfold fillDeficit
  split <;> omega

theorem filledHost_uniform (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat) (uniform : H.IsUniform k) :
    (d.filledHost zero targetDegree threshold).IsUniform k :=
  completed_uniform _ _ (d.retained_uniform uniform)

theorem filledHost_codegree_le (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat) {x y : CopiedSlot S k targetDegree} (different : x ≠ y) :
    (d.filledHost zero targetDegree threshold).codegree x y ≤ 3 :=
  Nat.le_trans (completed_codegree_bound (zero := zero) (d.fillDeficit_le targetDegree threshold)
    d.retained 2 (fun {s t} ne => d.retained_codegree_le (s := s) (t := t) ne) different)
    (by decide)

theorem retained_conflict_row_le (d : ConflictCleanup H) (i : {i : I // d.kept i = true}) :
    (d.retained.items.filter (d.retainedConflicts.adjacent i)).length ≤ d.conflictLimit := by
  change (((H.restrictItems d.kept).items).filter
    (fun j => d.conflict.adjacent i.val j.val)).length ≤ _
  rw [H.restrict_filter_length d.kept (fun j => d.conflict.adjacent i.val j)]
  exact d.kept_conflictDegree_le i.property

theorem retained_mixed_row_le (d : ConflictCleanup H) (i : {i : I // d.kept i = true}) (s : S) :
    ((d.retained.items.filter (d.retainedConflicts.adjacent i)).filter
      (fun j => d.retained.contains j s)).length ≤ d.mixedLimit := by
  rw [List.filter_filter]
  change (((H.restrictItems d.kept).items).filter
    (fun j => H.contains j.val s && d.conflict.adjacent i.val j.val)).length ≤ _
  rw [H.restrict_filter_length d.kept (fun j => H.contains j s && d.conflict.adjacent i.val j)]
  simp only [Bool.and_comm (H.contains _ s) (d.conflict.adjacent i.val _)]
  exact d.kept_conflictThrough_le i.property s

theorem filledHost_conflict_degree_le (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat)
    (item : CompletedItem {i : I // d.kept i = true} zero targetDegree
      (d.fillDeficit targetDegree threshold)) :
    ((d.filledHost zero targetDegree threshold).items.filter
      ((d.filledConflicts zero targetDegree threshold).adjacent item)).length ≤ d.conflictLimit :=
  completed_conflict_degree_le d.retained _ d.retainedConflicts d.conflictLimit d.retained_conflict_row_le item

theorem filledHost_mixed_degree_le (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat)
    (item : CompletedItem {i : I // d.kept i = true} zero targetDegree
      (d.fillDeficit targetDegree threshold)) (s : CopiedSlot S k targetDegree) :
    (((d.filledHost zero targetDegree threshold).items.filter
      ((d.filledConflicts zero targetDegree threshold).adjacent item)).filter
      (fun j => (d.filledHost zero targetDegree threshold).contains j s)).length ≤ d.mixedLimit :=
  completed_conflict_through_slot_le d.retained _ d.retainedConflicts d.mixedLimit d.retained_mixed_row_le item s

theorem filledHost_no_short_conflict_cycle (d : ConflictCleanup H) {k : Nat} (zero : Fin k)
    (targetDegree threshold : Nat) {m : Nat} (positive : 0 < m) (lo : 3 ≤ m) (hi : m ≤ 4)
    (cycle : Fin m → CompletedItem {i : I // d.kept i = true} zero targetDegree
      (d.fillDeficit targetDegree threshold)) (distinct : ∀ {a b}, cycle a = cycle b → a = b)
    (edges : ∀ j : Fin m, (d.filledConflicts zero targetDegree threshold).adjacent (cycle j)
      (cycle ⟨(j.val + 1) % m, Nat.mod_lt _ positive⟩) = true) : False := by
  obtain ⟨projected, sep, adjacent⟩ :=
    completedConflicts_projects_cycle d.retainedConflicts positive cycle distinct edges
  refine d.kept_no_short_cycle positive lo hi (fun j => (projected j).val) ⟨?_, adjacent⟩
    (fun j => (projected j).property)
  intro a b eq
  exact sep (Subtype.ext eq)

theorem fillDeficit_touches_le {n : Nat} {G : MultiHypergraph S (Fin n)} (d : ConflictCleanup G)
    (targetDegree threshold : Nat) (row : List S) (distinct : row.Nodup) :
    (row.filter (fun s => decide (0 < d.fillDeficit targetDegree threshold s))).length ≤
      lowSlotCount G row threshold d.kept := by
  classical
  apply List.Nodup.length_le_of_subset (distinct.filter _)
  intro s listed
  obtain ⟨inRow, active⟩ := List.mem_filter.mp listed
  have pos : 0 < d.fillDeficit targetDegree threshold s := of_decide_eq_true active
  have low : d.retained.degree s < threshold := by
    by_cases h : d.retained.degree s < threshold
    · exact h
    · simp [fillDeficit, h] at pos
  have same : d.retained.degree s = slotDegree (H := G) d.kept s := G.restrict_degree _ _
  exact List.mem_filter.mpr ⟨inRow, decide_eq_true (same ▸ low)⟩

end WeakTotalColoring.ConflictCleanup
