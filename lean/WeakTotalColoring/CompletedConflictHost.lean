import WeakTotalColoring.ConflictCleanup

namespace WeakTotalColoring.DegreeCompletion

universe u v

variable {S : Type u} {I : Type v} {k J : Nat}
variable {zero : Fin k} {deficit : S → Nat} (H : MultiHypergraph S I)
variable (cap : ∀ s, deficit s ≤ J) (conflict : ItemConflicts I)

/-- Every conflict neighbor of an original item is in the same copy.
The completed host preserves its finite list of conflict neighbors. -/
theorem completed_conflict_row_perm (i : I) (w : Word k J) :
    ((completed (zero := zero) cap H).items.filter
      ((completedConflicts conflict).adjacent (.inl (i, w)))).Perm
      ((H.items.filter (conflict.adjacent i)).map (fun j => Sum.inl (j, w))) := by
  let G := completed (zero := zero) cap H
  let R := completedConflicts (J := J) (zero := zero) (deficit := deficit) conflict
  change (G.items.filter (R.adjacent (.inl (i, w)))).Perm _
  have mapped : ((H.items.filter (conflict.adjacent i)).map
      (fun j => (Sum.inl (j, w) : CompletedItem I zero J deficit))).Nodup := by
    apply List.pairwise_map.mpr
    apply (H.items_nodup.filter _).imp
    intro x y ne eq
    exact ne (congrArg Prod.fst (Sum.inl.inj eq))
  apply (List.perm_ext_iff_of_nodup (G.items_nodup.filter _) mapped).mpr
  intro item
  simp only [List.mem_filter, G.mem_items, true_and, List.mem_map]
  constructor
  · intro near
    cases item with
    | inl old =>
      obtain ⟨j, w'⟩ := old
      obtain ⟨sameCopy, h⟩ := (completedConflicts_old (zero := zero) (deficit := deficit)
        conflict (i, w) (j, w')).mp near
      exact ⟨j, ⟨H.mem_items _, h⟩, congrArg (fun t => Sum.inl (j, t)) sameCopy⟩
    | inr new => exact Bool.noConfusion near
  · rintro ⟨j, ⟨_, near⟩, rfl⟩
    exact (completedConflicts_old (zero := zero) (deficit := deficit)
      conflict (i, w) (j, w)).mpr ⟨rfl, near⟩

theorem completed_conflict_degree_le (bound : Nat)
    (degree : ∀ i, (H.items.filter (conflict.adjacent i)).length ≤ bound)
    (item : CompletedItem I zero J deficit) :
    ((completed (zero := zero) cap H).items.filter ((completedConflicts conflict).adjacent item)).length ≤
      bound := by
  cases item with
  | inl old =>
    obtain ⟨i, w⟩ := old
    rw [(completed_conflict_row_perm H cap conflict i w).length_eq, List.length_map]
    exact degree i
  | inr added =>
    have empty : (completed (zero := zero) cap H).items.filter
        ((completedConflicts conflict).adjacent (.inr added)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro other _
      cases other <;> simp [completedConflicts]
    rw [empty]
    exact Nat.zero_le _

theorem completed_conflict_through_slot_le (bound : Nat)
    (degree : ∀ i s, ((H.items.filter (conflict.adjacent i)).filter (fun j => H.contains j s)).length ≤ bound)
    (item : CompletedItem I zero J deficit) (slot : CopiedSlot S k J) :
    (((completed (zero := zero) cap H).items.filter ((completedConflicts conflict).adjacent item)).filter
      (fun j => (completed (zero := zero) cap H).contains j slot)).length ≤ bound := by
  let G := completed (zero := zero) cap H
  cases item with
  | inr added =>
    have empty : G.items.filter ((completedConflicts conflict).adjacent (.inr added)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro other _
      cases other <;> simp [completedConflicts]
    change ((G.items.filter _).filter _).length ≤ _
    rw [empty]
    exact Nat.zero_le _
  | inl old =>
    obtain ⟨i, w⟩ := old
    have permutation := (completed_conflict_row_perm H cap conflict i w).filter (fun j => G.contains j slot)
    rw [permutation.length_eq, List.filter_map, List.length_map]
    apply Nat.le_trans _ (degree i slot.1)
    apply List.Nodup.length_le_of_subset ((H.items_nodup.filter _).filter _)
    intro j h
    obtain ⟨listed, hit⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨listed, ((completed_contains_iff cap H (.inl (j, w)) slot).mp hit).1⟩

theorem completedConflicts_adjacent_destruct {a b : CompletedItem I zero J deficit}
    (h : (completedConflicts conflict).adjacent a b = true) :
    ∃ i j w, a = .inl (i, w) ∧ b = .inl (j, w) ∧ conflict.adjacent i j = true := by
  cases a with
  | inr added => cases b <;> simp [completedConflicts] at h
  | inl left =>
    cases b with
    | inr added => simp [completedConflicts] at h
    | inl right =>
      obtain ⟨same, near⟩ := (completedConflicts_old (zero := zero) (deficit := deficit)
        conflict left right).mp h
      exact ⟨left.1, right.1, left.2, rfl, congrArg (fun t => Sum.inl (right.1, t)) same.symm, near⟩

theorem completed_conflicts_disjoint
    (disjoint : ∀ {i j}, conflict.adjacent i j = true → ∀ s,
      H.contains i s = true → H.contains j s = false)
    {a b : CompletedItem I zero J deficit} (near : (completedConflicts conflict).adjacent a b = true)
    (s : CopiedSlot S k J) (hit : (completed (zero := zero) cap H).contains a s = true) :
    (completed (zero := zero) cap H).contains b s = false := by
  obtain ⟨i, j, w, rfl, rfl, h⟩ := completedConflicts_adjacent_destruct conflict near
  have first := ((completed_contains_iff cap H (.inl (i, w)) s).mp hit).1
  have miss := disjoint h s.1 first
  apply Bool.eq_false_iff.mpr
  intro bad
  have second := ((completed_contains_iff cap H (.inl (j, w)) s).mp bad).1
  exact Bool.noConfusion (miss.symm.trans second)

/-- A conflict cycle in the completed host has one original copy index.
Projecting that copy preserves the entire cycle. -/
theorem completedConflicts_projects_cycle {m : Nat} (positive : 0 < m)
    (cycle : Fin m → CompletedItem I zero J deficit)
    (distinct : ∀ {a b}, cycle a = cycle b → a = b)
    (adjacent : ∀ j : Fin m, (completedConflicts conflict).adjacent
      (cycle j) (cycle ⟨(j.val + 1) % m, Nat.mod_lt _ positive⟩) = true) :
    ∃ old : Fin m → I, (∀ {a b}, old a = old b → a = b) ∧
      ∀ j : Fin m, conflict.adjacent (old j) (old ⟨(j.val + 1) % m, Nat.mod_lt _ positive⟩) = true := by
  classical
  let next := fun j : Fin m => (⟨(j.val + 1) % m, Nat.mod_lt _ positive⟩ : Fin m)
  have repr (j : Fin m) : ∃ old : I × Word k J, cycle j = .inl old := by
    obtain ⟨i, _, w, eq, _, _⟩ := completedConflicts_adjacent_destruct conflict (adjacent j)
    exact ⟨(i, w), eq⟩
  let data := fun j => Classical.choose (repr j)
  have identify (j : Fin m) : cycle j = .inl (data j) := Classical.choose_spec (repr j)
  have links (j : Fin m) :
      (data j).2 = (data (next j)).2 ∧ conflict.adjacent (data j).1 (data (next j)).1 = true := by
    have observed := adjacent j
    change (completedConflicts conflict).adjacent (cycle j) (cycle (next j)) = true at observed
    rw [identify j, identify (next j)] at observed
    exact (completedConflicts_old (zero := zero) (deficit := deficit)
      conflict (data j) (data (next j))).mp observed
  let start : Fin m := ⟨0, positive⟩
  have all (q : Nat) (hq : q < m) : (data ⟨q, hq⟩).2 = (data start).2 := by
    induction q with
    | zero => rfl
    | succ q ih =>
      let j : Fin m := ⟨q, by omega⟩
      have step : next j = ⟨q + 1, hq⟩ := Fin.ext (Nat.mod_eq_of_lt hq)
      have same := (links j).1
      rw [step] at same
      exact same.symm.trans (ih j.isLt)
  refine ⟨fun j => (data j).1, ?_, fun j => (links j).2⟩
  intro a b eq
  apply distinct
  rw [identify a, identify b]
  apply congrArg Sum.inl
  exact Prod.ext eq ((all a.val a.isLt).trans (all b.val b.isLt).symm)

end WeakTotalColoring.DegreeCompletion
