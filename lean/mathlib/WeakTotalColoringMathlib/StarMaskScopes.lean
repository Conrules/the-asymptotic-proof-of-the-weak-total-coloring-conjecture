import WeakTotalColoringMathlib.StarCandidateSlots

namespace WeakTotalColoring.StarTrialLayout

universe u v

noncomputable section
open scoped Classical
open StarCandidateSlots

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C} {m : ℕ}

theorem mainMask_role_support (index : V ≃ Fin m) (op : StarOperation old missing) (x : V)
    (read : role m (index x) ∈ PermissionMask.reads (mainMask index op)) :
    x = op.center ∨ x ∈ leaves op := by
  by_contra h
  push Not at h
  have hLeaf : ¬∃ i, op.leaf i = x := mt (mem_leaves op x).mpr h.2
  simp [PermissionMask.reads, roleMask, h.1, hLeaf] at read

theorem mainMask_mark_support (index : V ≃ Fin m) (op : StarOperation old missing) (x : V)
    (read : mark m (index x) ∈ PermissionMask.reads (mainMask index op)) :
    x = op.center ∨ ∃ i, op.leaf i = x ∧ ¬op.isTarget i := by
  by_cases h : x = op.center
  · exact Or.inl h
  · exact Or.inr (by simpa [PermissionMask.reads, markMask, h] using read)

theorem mainMask_edge_support (index : V ≃ Fin m) (op : StarOperation old missing) (e : Fin (m * m))
    (read : edge m e ∈ PermissionMask.reads (mainMask index op)) :
    ∃ i, edgePair (index op.center) (index (op.leaf i)) = e := by
  by_contra h
  simp [PermissionMask.reads, orientationMask, h] at read

theorem mainMask_does_not_read_target_mark (index : V ≃ Fin m) (op : StarOperation old missing) (x : V)
    (present : OperationSlot.target x ∈ publicSlots op) :
    mark m (index x) ∉ PermissionMask.reads (mainMask index op) := by
  intro hRead
  obtain ⟨i, hi, target⟩ := (target_mem_publicSlots op x).mp present
  rcases mainMask_mark_support index op x hRead with hCenter | ⟨j, hj, auxiliary⟩
  · exact leaf_ne_center op i (hi.trans hCenter)
  · have he : i = j := op.leaf_injective (hi.trans hj.symm)
    exact auxiliary (he ▸ target)

/-- The main permission mask reads one role per leaf, at most one center
role, at most two marks, and one orientation per leaf. -/
theorem mainMask_testsUsed_le (index : V ≃ Fin m) (op : StarOperation old missing)
    (oneTerminal : ∀ i j, op.next i = none → op.next j = none → i = j) :
    PermissionMask.testsUsed (mainMask index op) ≤ 2 * op.size + 3 := by
  let R := insert (role m (index op.center))
    (Finset.univ.image (fun i => role m (index (op.leaf i))))
  let A := (Finset.univ : Finset (Fin op.size)).filter (fun i => ¬op.isTarget i)
  let M := insert (mark m (index op.center)) (A.image (fun i => mark m (index (op.leaf i))))
  let E := Finset.univ.image (fun i => orientation (index op.center) (index (op.leaf i)))
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    exact oneTerminal i j (auxiliary_is_terminal op i (Finset.mem_filter.mp hi).2)
      (auxiliary_is_terminal op j (Finset.mem_filter.mp hj).2)
  have hR : R.card ≤ op.size + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
  have hM : M.card ≤ 2 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hA) 1)
  have hE : E.card ≤ op.size := Finset.card_image_le.trans (by simp)
  have hSub : PermissionMask.reads (mainMask index op) ⊆ R ∪ M ∪ E := by
    intro k
    refine Fin.addCases (fun c => ?_) (fun e => Fin.addCases (fun c => ?_) (fun j => ?_) e) k
    · change role m c ∈ PermissionMask.reads (mainMask index op) → role m c ∈ R ∪ M ∪ E
      rw [← index.apply_symm_apply c]
      intro h
      apply Finset.mem_union_left E
      apply Finset.mem_union_left M
      rcases mainMask_role_support index op _ h with hCenter | hLeaf
      · exact Finset.mem_insert.mpr (Or.inl (congrArg (role m ∘ index) hCenter))
      · obtain ⟨i, hi⟩ := (mem_leaves op _).mp hLeaf
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (role m ∘ index) hi⟩))
    · change mark m c ∈ PermissionMask.reads (mainMask index op) → mark m c ∈ R ∪ M ∪ E
      rw [← index.apply_symm_apply c]
      intro h
      apply Finset.mem_union_left E
      apply Finset.mem_union_right R
      rcases mainMask_mark_support index op _ h with hCenter | ⟨i, hi, aux⟩
      · exact Finset.mem_insert.mpr (Or.inl (congrArg (mark m ∘ index) hCenter))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, aux⟩, congrArg (mark m ∘ index) hi⟩))
    · change edge m j ∈ PermissionMask.reads (mainMask index op) → edge m j ∈ R ∪ M ∪ E
      intro h
      obtain ⟨i, hi⟩ := mainMask_edge_support index op j h
      exact Finset.mem_union_right (R ∪ M)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (edge m) hi⟩)
  have hCard : (R ∪ M ∪ E).card ≤ R.card + M.card + E.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  rw [← PermissionMask.reads_card_eq_testsUsed]
  calc
    _ ≤ (R ∪ M ∪ E).card := Finset.card_le_card hSub
    _ ≤ R.card + M.card + E.card := hCard
    _ ≤ 2 * op.size + 3 := by omega

end
end WeakTotalColoring.StarTrialLayout
