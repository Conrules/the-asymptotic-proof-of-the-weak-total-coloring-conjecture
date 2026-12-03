import WeakTotalColoring.ConflictCleanup

namespace WeakTotalColoring.DegreeCompletion

universe u v

variable {S : Type u} {I : Type v} {k J : Nat}
variable {zero : Fin k} {deficit : S → Nat} {H : MultiHypergraph S I}

private noncomputable def itemInCopy (w : Word k J) (x : CompletedItem I zero J deficit) : Option I :=
  open Classical in
  match x with
  | .inl (i, copy) => if copy = w then some i else none
  | .inr _ => none

private theorem itemInCopy_eq_some (w : Word k J) (x : CompletedItem I zero J deficit) (i : I) :
    itemInCopy w x = some i ↔ x = .inl (i, w) := by
  classical
  cases x with
  | inl old =>
    obtain ⟨item, copy⟩ := old
    by_cases eq : copy = w <;> simp [itemInCopy, eq]
  | inr new => simp [itemInCopy]

/-- Keep the original items selected in one specific copy. -/
noncomputable def projectChosen (w : Word k J) (chosen : List (CompletedItem I zero J deficit)) :
    List I :=
  chosen.filterMap (itemInCopy w)

theorem mem_projectChosen (w : Word k J) (chosen : List (CompletedItem I zero J deficit)) (i : I) :
    i ∈ projectChosen w chosen ↔ Sum.inl (i, w) ∈ chosen := by
  rw [projectChosen, List.mem_filterMap]
  constructor
  · rintro ⟨x, listed, eq⟩
    exact (itemInCopy_eq_some w x i).mp eq ▸ listed
  · intro listed
    exact ⟨_, listed, (itemInCopy_eq_some w (.inl (i, w)) i).mpr rfl⟩

theorem projectChosen_matching (cap : ∀ s, deficit s ≤ J) (w : Word k J)
    (chosen : List (CompletedItem I zero J deficit))
    (matching : (completed (zero := zero) cap H).IsMatching chosen) :
    H.IsMatching (projectChosen w chosen) := by
  unfold MultiHypergraph.IsMatching projectChosen
  apply List.pairwise_filterMap.mpr
  apply matching.imp
  intro x y noMeet i hi j hj s incident
  obtain rfl := (itemInCopy_eq_some w x i).mp hi
  obtain rfl := (itemInCopy_eq_some w y j).mp hj
  have first : (completed (zero := zero) cap H).contains (.inl (i, w)) (s, w) = true :=
    (completed_contains_iff cap H _ _).mpr ⟨incident, rfl⟩
  have different := noMeet (s, w) first
  apply Bool.eq_false_iff.mpr
  intro hit
  have second : (completed (zero := zero) cap H).contains (.inl (j, w)) (s, w) = true :=
    (completed_contains_iff cap H _ _).mpr ⟨hit, rfl⟩
  exact Bool.noConfusion (different.symm.trans second)

theorem projectChosen_avoids_conflicts (w : Word k J) (chosen : List (CompletedItem I zero J deficit))
    (conflict : ItemConflicts I)
    (compatible : chosen.Pairwise (fun x y => (completedConflicts conflict).adjacent x y = false)) :
    (projectChosen w chosen).Pairwise (fun i j => conflict.adjacent i j = false) := by
  unfold projectChosen
  apply List.pairwise_filterMap.mpr
  apply compatible.imp
  intro x y unrelated i hi j hj
  obtain rfl := (itemInCopy_eq_some w x i).mp hi
  obtain rfl := (itemInCopy_eq_some w y j).mp hj
  apply Bool.eq_false_iff.mpr
  intro bad
  have linked := (completedConflicts_old (zero := zero) (deficit := deficit)
    conflict (i, w) (j, w)).mpr ⟨rfl, bad⟩
  exact Bool.noConfusion (unrelated.symm.trans linked)

theorem projectChosen_covers_iff_at_zero (cap : ∀ s, deficit s ≤ J) (w : Word k J)
    (chosen : List (CompletedItem I zero J deficit)) (s : S) (zeroDeficit : deficit s = 0) :
    H.Covers (projectChosen w chosen) s ↔ (completed (zero := zero) cap H).Covers chosen (s, w) := by
  constructor
  · rintro ⟨i, next, contains⟩
    exact ⟨.inl (i, w), (mem_projectChosen w chosen i).mp next,
      (completed_contains_iff cap H _ _).mpr ⟨contains, rfl⟩⟩
  · rintro ⟨x, listed, hit⟩
    have h := (completed_contains_iff cap H _ _).mp hit
    cases x with
    | inl old =>
      obtain ⟨i, copy⟩ := old
      change H.contains i s = true ∧ copy = w at h
      obtain ⟨contains, sameCopy⟩ := h
      subst copy
      exact ⟨i, (mem_projectChosen w chosen i).mpr listed, contains⟩
    | inr added =>
      have atSlot : s = added.slot := h.1
      have direction := added.allowed
      rw [← atSlot, zeroDeficit] at direction
      exact False.elim (Nat.not_lt_zero _ direction)

/-- Projecting a matching back to one original copy can lose coverage
only at slots that acquired extra items in the degree completion. -/
theorem projectChosen_uncovered_count_le (cap : ∀ s, deficit s ≤ J) (w : Word k J)
    (chosen : List (CompletedItem I zero J deficit)) (row : List S) :
    (row.filter (fun s => open Classical in decide (¬ H.Covers (projectChosen w chosen) s))).length ≤
    (row.filter (fun s => open Classical in decide
      (¬ (completed (zero := zero) cap H).Covers chosen (s, w)))).length +
      (row.filter (fun s => decide (0 < deficit s))).length := by
  classical
  let A := fun s => H.Covers (projectChosen w chosen) s
  let B := fun s => (completed (zero := zero) cap H).Covers chosen (s, w)
  have charged : ∀ s, ¬ A s → ¬ B s ∨ 0 < deficit s := by
    intro s outside
    by_cases positive : 0 < deficit s
    · exact .inr positive
    · exact .inl (fun covers => outside
        ((projectChosen_covers_iff_at_zero cap w chosen s (Nat.eq_zero_of_not_pos positive)).mpr covers))
  change (row.filter fun s => decide (¬ A s)).length ≤
    (row.filter fun s => decide (¬ B s)).length + (row.filter fun s => decide (0 < deficit s)).length
  induction row with
  | nil => simp
  | cons s row ih =>
    have charge := charged s
    simp at ih
    by_cases ha : A s <;> by_cases hb : B s <;> by_cases hc : 0 < deficit s <;>
      simp [ha, hb, hc] at charge ⊢ <;> omega

end WeakTotalColoring.DegreeCompletion

namespace WeakTotalColoring.ConflictCleanup

universe u v

variable {S : Type u} {I : Type v} {H : MultiHypergraph S I}

/-- Reinterpret a retained matching in the original host. Its item
incidences and conflict relation carry over. -/
theorem retained_matching_projects (d : ConflictCleanup H)
    (chosen : List {i : I // d.kept i = true})
    (matching : d.retained.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => d.retainedConflicts.adjacent i j = false)) :
    H.IsMatching (chosen.map Subtype.val) ∧
      (chosen.map Subtype.val).Pairwise (fun i j => d.conflict.adjacent i j = false) ∧
      ∀ s, H.Covers (chosen.map Subtype.val) s ↔ d.retained.Covers chosen s := by
  refine ⟨List.pairwise_map.mpr matching, List.pairwise_map.mpr compatible, ?_⟩
  intro s
  constructor
  · rintro ⟨i, listed, covers⟩
    obtain ⟨item, atChosen, rfl⟩ := List.mem_map.mp listed
    exact ⟨item, atChosen, covers⟩
  · rintro ⟨i, listed, covers⟩
    exact ⟨i.val, List.mem_map.mpr ⟨i, listed, rfl⟩, covers⟩

/-- Remove the extra items used in the second degree completion and
return to the unsampled host. Each row pays only for its original
uncovered slots and the slots whose degrees were filled. -/
theorem project_completed_retained_matching (d : ConflictCleanup H)
    {k J : Nat} {zero : Fin k} {deficit : S → Nat} (cap : ∀ s, deficit s ≤ J)
    (w : DegreeCompletion.Word k J)
    (chosen : List (DegreeCompletion.CompletedItem {i : I // d.kept i = true} zero J deficit))
    (matching : (DegreeCompletion.completed (zero := zero) cap d.retained).IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => (DegreeCompletion.completedConflicts
      d.retainedConflicts).adjacent i j = false)) :
    ∃ original : List I, H.IsMatching original ∧
      original.Pairwise (fun i j => d.conflict.adjacent i j = false) ∧
      ∀ row : List S,
        (row.filter (fun s => open Classical in decide (¬ H.Covers original s))).length ≤
        (row.filter (fun s => open Classical in decide (¬ (DegreeCompletion.completed
          (zero := zero) cap d.retained).Covers chosen (s, w)))).length +
        (row.filter (fun s => decide (0 < deficit s))).length := by
  classical
  let copy := DegreeCompletion.projectChosen w chosen
  have m := DegreeCompletion.projectChosen_matching (H := d.retained) cap w chosen matching
  have c := DegreeCompletion.projectChosen_avoids_conflicts w chosen d.retainedConflicts compatible
  obtain ⟨hm, hc, covers⟩ := d.retained_matching_projects copy m c
  refine ⟨copy.map Subtype.val, hm, hc, ?_⟩
  intro row
  have flags : (fun s => decide (¬ H.Covers (copy.map Subtype.val) s)) =
      (fun s => decide (¬ d.retained.Covers copy s)) := by
    funext s
    exact decide_eq_decide.mpr (not_congr (covers s))
  rw [flags]
  exact DegreeCompletion.projectChosen_uncovered_count_le (H := d.retained) cap w chosen row

end WeakTotalColoring.ConflictCleanup
