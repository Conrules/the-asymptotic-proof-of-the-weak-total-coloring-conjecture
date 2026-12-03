import WeakTotalColoring.Recoloring
import WeakTotalColoringMathlib.StarTrialLayout

namespace WeakTotalColoring.StarTrialLayout

universe u v

noncomputable section
open scoped Classical

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C} {m : ℕ}

def IsPath (op : StarOperation old missing) : Prop := ∃ i, op.next i = none

def requiredLeafRole (op : StarOperation old missing) (i : Fin op.size) : Bool :=
  if op.isTarget i then (op.next i).isSome else true

theorem leaf_ne_center (op : StarOperation old missing) (i : Fin op.size) : op.leaf i ≠ op.center :=
  (G.adj_ne (op.leaf_adj i)).symm

theorem auxiliary_is_terminal (op : StarOperation old missing) (i : Fin op.size)
    (auxiliary : ¬op.isTarget i) : op.next i = none := by
  cases h : op.next i with
  | none => rfl
  | some j => exact (auxiliary (op.internal_target h)).elim

def roleMask (index : V ≃ Fin m) (op : StarOperation old missing) : PermissionMask.Mask m :=
  fun k => if h : ∃ i, op.leaf i = index.symm k then some (requiredLeafRole op (Classical.choose h))
    else if index.symm k = op.center ∧ IsPath op then some true else none

def markMask (index : V ≃ Fin m) (op : StarOperation old missing) : PermissionMask.Mask m :=
  fun k => if index.symm k = op.center ∨ ∃ i, op.leaf i = index.symm k ∧ ¬op.isTarget i then some false else none

def orientationMask (index : V ≃ Fin m) (op : StarOperation old missing) : PermissionMask.Mask (m * m) :=
  fun k => if h : ∃ i, edgePair (index op.center) (index (op.leaf i)) = k then
      some (direction (index op.center) (index (op.leaf (Classical.choose h))))
    else none

def mainMask (index : V ≃ Fin m) (op : StarOperation old missing) : PermissionMask.Mask (size m) :=
  Fin.addCases (roleMask index op) (Fin.addCases (markMask index op) (orientationMask index op))

@[simp] theorem mainMask_role (index : V ≃ Fin m) (op : StarOperation old missing) (i : Fin m) :
    mainMask index op (role m i) = roleMask index op i := by simp [mainMask, role]

@[simp] theorem mainMask_mark (index : V ≃ Fin m) (op : StarOperation old missing) (i : Fin m) :
    mainMask index op (mark m i) = markMask index op i := by simp [mainMask, mark]

@[simp] theorem mainMask_edge (index : V ≃ Fin m) (op : StarOperation old missing) (i : Fin (m * m)) :
    mainMask index op (edge m i) = orientationMask index op i := by simp [mainMask, edge]

theorem roleMask_leaf (index : V ≃ Fin m) (op : StarOperation old missing) (i : Fin op.size) :
    roleMask index op (index (op.leaf i)) = some (requiredLeafRole op i) := by
  let present : ∃ j : Fin op.size, op.leaf j = index.symm (index (op.leaf i)) :=
    ⟨i, by simp⟩
  have h : Classical.choose present = i :=
    op.leaf_injective ((Classical.choose_spec present).trans (by simp))
  rw [roleMask, dif_pos present, h]

theorem roleMask_center (index : V ≃ Fin m) (op : StarOperation old missing) (path : IsPath op) :
    roleMask index op (index op.center) = some true := by
  have noLeaf : ¬∃ i : Fin op.size, op.leaf i = index.symm (index op.center) := by
    rintro ⟨i, hi⟩
    exact leaf_ne_center op i (by simpa using hi)
  rw [roleMask, dif_neg noLeaf]
  simp [path]

theorem markMask_center (index : V ≃ Fin m) (op : StarOperation old missing) :
    markMask index op (index op.center) = some false := by
  simp [markMask]

theorem markMask_auxiliary (index : V ≃ Fin m) (op : StarOperation old missing) (i : Fin op.size)
    (auxiliary : ¬op.isTarget i) : markMask index op (index (op.leaf i)) = some false := by
  have h : index.symm (index (op.leaf i)) = op.center ∨
      ∃ j, op.leaf j = index.symm (index (op.leaf i)) ∧ ¬op.isTarget j :=
    Or.inr ⟨i, by simp, auxiliary⟩
  exact if_pos h

theorem edgePair_of_leaf_injective (index : V ≃ Fin m) (op : StarOperation old missing) :
    Function.Injective (fun i => edgePair (index op.center) (index (op.leaf i))) := by
  intro i j h
  rcases edgePair_eq_of_same h with unchanged | swapped
  · exact op.leaf_injective (index.injective unchanged.2)
  · exact (leaf_ne_center op j (index.injective swapped.1.symm)).elim

theorem orientationMask_leaf (index : V ≃ Fin m) (op : StarOperation old missing) (i : Fin op.size) :
    orientationMask index op (edgePair (index op.center) (index (op.leaf i))) =
      some (direction (index op.center) (index (op.leaf i))) := by
  let present : ∃ j : Fin op.size, edgePair (index op.center) (index (op.leaf j)) =
      edgePair (index op.center) (index (op.leaf i)) := ⟨i, rfl⟩
  have h := edgePair_of_leaf_injective index op (Classical.choose_spec present)
  rw [orientationMask, dif_pos present, h]

/-- The flattened main-operation permission test is exactly the role, mark, and
orientation condition stated in the candidate-selection experiment. -/
theorem main_permitted_iff (index : V ≃ Fin m) (op : StarOperation old missing) (bits : Bits m) :
    PermissionMask.event (mainMask index op) bits = true ↔
      bits (mark m (index op.center)) = false ∧
      (IsPath op → bits (role m (index op.center)) = true) ∧
      (∀ i, bits (role m (index (op.leaf i))) = requiredLeafRole op i) ∧
      (∀ i, ¬op.isTarget i → bits (mark m (index (op.leaf i))) = false) ∧
      (∀ i, bits (orientation (index op.center) (index (op.leaf i))) =
        direction (index op.center) (index (op.leaf i))) := by
  rw [PermissionMask.event_eq_true]
  constructor
  · intro h
    refine ⟨h _ _ (by rw [mainMask_mark, markMask_center]), ?_, ?_, ?_, ?_⟩
    · intro hPath
      exact h _ _ (by rw [mainMask_role, roleMask_center index op hPath])
    · intro i
      exact h _ _ (by rw [mainMask_role, roleMask_leaf])
    · intro i hAux
      exact h _ _ (by rw [mainMask_mark, markMask_auxiliary index op i hAux])
    · intro i
      exact h _ _ (by rw [orientation, mainMask_edge, orientationMask_leaf])
  · rintro ⟨hCM, hCR, hLR, hLM, hEdges⟩
    intro k
    refine Fin.addCases (fun c => ?_) (fun e => Fin.addCases (fun c => ?_) (fun j => ?_) e) k
    · intro b hb
      change bits (role m c) = b
      change mainMask index op (role m c) = some b at hb
      rw [mainMask_role] at hb
      by_cases inLeaf : ∃ i, op.leaf i = index.symm c
      · obtain ⟨i, hi⟩ := inLeaf
        have hc : index (op.leaf i) = c := by rw [hi, Equiv.apply_symm_apply]
        have hSome := (roleMask_leaf index op i)
        rw [hc, hb] at hSome
        rw [Option.some.inj hSome]
        simpa only [hc] using hLR i
      · by_cases centerPath : index.symm c = op.center ∧ IsPath op
        · have hc : c = index op.center := by rw [← centerPath.1, Equiv.apply_symm_apply]
          have hAt : roleMask index op c = some true := by
            rw [hc, roleMask_center index op centerPath.2]
          have he : b = true := Option.some.inj (hb.symm.trans hAt)
          subst b
          simpa only [hc] using hCR centerPath.2
        · simp [roleMask, inLeaf, centerPath] at hb
    · intro b hb
      change bits (mark m c) = b
      change mainMask index op (mark m c) = some b at hb
      rw [mainMask_mark, markMask] at hb
      split at hb
      · rename_i used
        have he : b = false := (Option.some.inj hb).symm
        subst b
        rcases used with hCenter | ⟨i, hi, hAux⟩
        · have hc : c = index op.center := by rw [← hCenter, Equiv.apply_symm_apply]
          simpa only [hc] using hCM
        · have hc : index (op.leaf i) = c := by rw [hi, Equiv.apply_symm_apply]
          simpa only [hc] using hLM i hAux
      · contradiction
    · intro b hb
      change bits (edge m j) = b
      change mainMask index op (edge m j) = some b at hb
      rw [mainMask_edge, orientationMask] at hb
      split at hb
      · rename_i h
        let i := Classical.choose h
        have hi : edgePair (index op.center) (index (op.leaf i)) = j := Classical.choose_spec h
        have he : direction (index op.center) (index (op.leaf i)) = b := Option.some.inj hb
        simpa only [orientation, hi, he] using hEdges i
      · contradiction

end
end WeakTotalColoring.StarTrialLayout
