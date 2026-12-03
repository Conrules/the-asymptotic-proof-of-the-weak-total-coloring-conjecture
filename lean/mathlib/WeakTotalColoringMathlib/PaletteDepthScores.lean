import WeakTotalColoringMathlib.PaletteDepthForecast
import WeakTotalColoringMathlib.PaletteDepthTransition

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open PaletteAveraging GraphFinsets

universe u

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (regular : G.Regular D) (groups : PaletteGroups (D+1))

def normalizedLinearAt (current : EdgeColoring G (Fin (D+1))) (d : ℕ) (which : Bool) (x : V) : ℝ :=
  DepthAverages.normalizedLinearBefore G (parentVertex current regular (groups.parentOf d)) which x

def normalizedPairsAt (current : EdgeColoring G (Fin (D+1))) (d : ℕ) (x : V) : ℝ :=
  parentPairMass G D (parentVertex current regular (groups.parentOf d)) (fun _ => True) (parentSizeAt groups d) x

/-- Root-normalized codegree and neighbor counts, and the normalized
ordered-pair mass, with a common additive error budget. -/
structure DepthBounds (current : EdgeColoring G (Fin (D+1))) (d : ℕ) (error : ℝ) : Prop where
  codegree_lower : ∀ x, 1 - error ≤ normalizedLinearAt regular groups current d false x
  linear_upper : ∀ b x, normalizedLinearAt regular groups current d b x ≤ 1 + error
  pairs_upper : ∀ x, normalizedPairsAt regular groups current d x ≤ 1 + error

variable {groups} {d R : ℕ} (plan : DepthAverages groups d R)
    (current : EdgeColoring G (Fin (D+1))) (parent : V → groups.Parent d)
    (stable : ∀ x, groups.parentOf d (current.missingColor regular x) = parent x)

namespace DepthAverages

def childSide (groups : PaletteGroups (D+1)) (d : ℕ) (x : V) : Bool :=
  groups.sideOf d (current.missingColor regular x)

include stable in
omit [DecidableEq V] in
private theorem nextParentVertex_eq (x y : V) :
    parentVertex current regular (groups.parentOf (d+1)) y = parentVertex current regular (groups.parentOf (d+1)) x ↔
      parent y = parent x ∧ childSide regular current groups d y = childSide regular current groups d x := by
  simp only [parentVertex, childSide, groups.next_group_eq_iff, stable]

include stable in
omit [DecidableEq V] in
private theorem nextSize_eq (x : V) :
    parentSizeAt groups (d+1) (parentVertex current regular (groups.parentOf (d+1)) x) =
      ((groups.childPalette d (parent x) (childSide regular current groups d x)).card : ℝ) := by
  simp only [parentSizeAt, childSide, parentVertex, groups.next_palette_eq_child, stable]

omit [DecidableEq V] in
private theorem probability_zero_as_indicator (b : Bool) (x : V) :
    (plan.probability 0 b (current.missingColor regular x) : ℝ) =
      if childSide regular current groups d x = b then 1 else 0 := by
  have h := (groups.mem_child_iff_side d (current.missingColor regular x) b)
  rw [plan.probability_zero]
  by_cases caseEq : childSide regular current groups d x = b
  · rw [if_pos caseEq, if_pos (h.mpr caseEq)]
    norm_num
  · rw [if_neg caseEq, if_neg (fun hm => caseEq (h.mp hm))]
    norm_num

include stable in
theorem linearForecast_final_eq (S : ℕ) (hS : 3 ≤ S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1)
    (which : Bool) (x : V) (active : groups.parentActive d (parent x)) :
    normalizedLinearAt regular groups current (d+1) which x =
      plan.linearForecast regular parent (sideSizeAt groups d) current 0 which (x,childSide regular current groups d x) := by
  let newParent := parentVertex current regular (groups.parentOf (d+1))
  let b := childSide regular current groups d x
  let childSize := sideSizeAt groups d (parent x) b
  have hSize : parentSizeAt groups (d+1) (newParent x) = childSize := by
    rw [nextSize_eq regular current parent stable x]
    exact (sideSizeAt_eq_card _ _ _ hS sizeBounds active).symm
  unfold normalizedLinearAt normalizedLinearBefore
  rw [hSize, div_eq_mul_inv, Finset.sum_mul]
  unfold sameParent
  rw [Finset.sum_filter]
  unfold linearForecast
  apply Finset.sum_congr rfl
  intro y _
  rw [probability_zero_as_indicator regular plan current b y]
  have hGroup := nextParentVertex_eq regular current parent stable x y
  change newParent y = newParent x ↔ parent y = parent x ∧ childSide regular current groups d y = b at hGroup
  by_cases oldEq : parent y = parent x <;> by_cases sideEq : childSide regular current groups d y = b
  · have newEq := hGroup.mpr ⟨oldEq,sideEq⟩
    simp [newParent, newEq,oldEq,sideEq,linearCoeff,div_eq_mul_inv,childSize,b]
  · have newNe : newParent y ≠ newParent x := fun he => sideEq (hGroup.mp he).2
    simp [newParent,newNe,sideEq]
  · have newNe : newParent y ≠ newParent x := fun he => oldEq (hGroup.mp he).1
    simp [newParent,newNe,oldEq,linearCoeff,b]
  · have newNe : newParent y ≠ newParent x := fun he => oldEq (hGroup.mp he).1
    simp [newParent,newNe,oldEq,linearCoeff,b]

include stable in
theorem inactive_linear_same (which : Bool) (x : V) (inactive : ¬ groups.parentActive d (parent x)) :
    normalizedLinearAt regular groups current (d+1) which x = normalizedLinearBefore G parent which x := by
  let newParent := parentVertex current regular (groups.parentOf (d+1))
  have hSame : sameParent G newParent x = sameParent G parent x := by
    ext y
    rw [mem_sameParent,mem_sameParent]
    constructor
    · intro h
      exact ((nextParentVertex_eq regular current parent stable x y).mp h).1
    · intro he
      have hX := (groups.inactive_child_same d (parent x) inactive _ (stable x)).1
      have hY := (groups.inactive_child_same d (parent x) inactive _ ((stable y).trans he)).1
      exact (nextParentVertex_eq regular current parent stable x y).mpr ⟨he,hY.trans hX.symm⟩
  have hSize : parentSizeAt groups (d+1) (newParent x) = parentSizeAt groups d (parent x) := by
    unfold parentSizeAt newParent parentVertex
    rw [(groups.inactive_child_same d (parent x) inactive _ (stable x)).2]
  unfold normalizedLinearAt normalizedLinearBefore
  rw [hSame,hSize]

theorem parentPairMass_partition (z : V) :
    parentPairMass G D parent (fun _ => True) (parentSizeAt groups d) z =
      parentPairMass G D parent (groups.parentActive d) (parentSizeAt groups d) z +
      parentPairMass G D parent (fun p => ¬ groups.parentActive d p) (parentSizeAt groups d) z := by
  let active := splitPairs G parent (groups.parentActive d) z
  let inactive := splitPairs G parent (fun p => ¬ groups.parentActive d p) z
  have hUnion : splitPairs G parent (fun _ => True) z = active ∪ inactive := by
    ext p
    simp only [Finset.mem_union, active, inactive, mem_splitPairs]
    tauto
  have hDisj : Disjoint active inactive := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact ((mem_splitPairs parent _ _ p).mp h₂).2.2.2.2 ((mem_splitPairs parent _ _ p).mp h₁).2.2.2.2
  unfold parentPairMass
  rw [hUnion, Finset.sum_union hDisj]

include stable in
theorem pairForecast_final_eq (S : ℕ) (hS : 3 ≤ S)
    (sizeBounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (z : V) :
    normalizedPairsAt regular groups current (d+1) z =
      plan.pairForecast regular parent (sideSizeAt groups d) current 0 z +
        parentPairMass G D parent (fun p => ¬ groups.parentActive d p) (parentSizeAt groups d) z := by
  let newParent := parentVertex current regular (groups.parentOf (d+1))
  let n := neighbors G z ×ˢ neighbors G z
  let selected := groups.parentActive d
  let child := childSide regular current groups d
  let oldTerm (p : V × V) := 1 / ((D : ℝ) * parentSizeAt groups d (parent p.1))
  let newTerm (p : V × V) := 1 / ((D : ℝ) * parentSizeAt groups (d+1) (newParent p.1))
  let activeTerm (p : V × V) (b : Bool) :=
    pairCoeff D parent (sideSizeAt groups d) (p,b) *
      ((plan.probability 0 b (current.missingColor regular p.1) : ℝ) *
        (plan.probability 0 b (current.missingColor regular p.2) : ℝ))
  let unchanged := splitPairs G parent (fun p => ¬ selected p) z
  let moving := splitPairs G parent selected z
  let newer := splitPairs G newParent (fun _ => True) z
  change (∑ p ∈ newer, newTerm p) = (∑ q ∈ moving ×ˢ (Finset.univ : Finset Bool), activeTerm q.1 q.2) +
    ∑ p ∈ unchanged, oldTerm p
  rw [Finset.sum_product]
  have hN : newer = n.filter (fun p => p.1 ≠ p.2 ∧ newParent p.1 = newParent p.2) := by
    ext p
    simp [newer, n, mem_splitPairs, Finset.mem_product, and_assoc]
  have hU : unchanged = n.filter (fun p => p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ ¬selected (parent p.1)) := by
    ext p
    simp [unchanged,n,mem_splitPairs,Finset.mem_product,and_assoc]
  have hM : moving = n.filter (fun p => p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ selected (parent p.1)) := by
    ext p
    simp [moving,n,mem_splitPairs,Finset.mem_product,and_assoc]
  rw [hN,hM,hU,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases distinct : p.1 ≠ p.2
  · have hGroup : newParent p.1 = newParent p.2 ↔ parent p.1 = parent p.2 ∧ child p.1 = child p.2 :=
      nextParentVertex_eq regular current parent stable p.2 p.1
    by_cases hp : parent p.1 = parent p.2
    · by_cases active : selected (parent p.1)
      · have hMoving : p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ selected (parent p.1) := ⟨distinct,hp,active⟩
        have hFixed : ¬ (p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ ¬ selected (parent p.1)) :=
          fun h => h.2.2 active
        rw [if_pos hMoving, if_neg hFixed, add_zero]
        have hSize : parentSizeAt groups (d+1) (newParent p.1) = sideSizeAt groups d (parent p.1) (child p.1) := by
          rw [nextSize_eq regular current parent stable p.1]
          exact (sideSizeAt_eq_card _ _ _ hS sizeBounds active).symm
        have hTerm : newTerm p = pairCoeff D parent (sideSizeAt groups d) (p,child p.1) := by
          unfold newTerm pairCoeff
          rw [hSize]
        have hProb (b : Bool) (x : V) : (plan.probability 0 b (current.missingColor regular x) : ℝ) =
            if child x = b then 1 else 0 := probability_zero_as_indicator regular plan current b x
        by_cases side : child p.1 = child p.2
        · have newEq := hGroup.mpr ⟨hp,side⟩
          have hSame : p.1 ≠ p.2 ∧ newParent p.1 = newParent p.2 := ⟨distinct,newEq⟩
          rw [if_pos hSame,hTerm, Fintype.sum_bool]
          unfold activeTerm
          simp_rw [hProb]
          cases hb : child p.1 <;> simp only [hb, ← side, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
            mul_zero, mul_one, zero_add, add_zero]
        · have newNe : newParent p.1 ≠ newParent p.2 := fun he => side (hGroup.mp he).2
          have hNot : ¬(p.1 ≠ p.2 ∧ newParent p.1 = newParent p.2) := fun h => newNe h.2
          rw [if_neg hNot,Fintype.sum_bool]
          unfold activeTerm
          simp_rw [hProb]
          cases hx : child p.1 <;> cases hy : child p.2 <;> simp [hx,hy] at side ⊢
      · have hX := groups.inactive_child_same d (parent p.1) active _ (stable p.1)
        have hY := groups.inactive_child_same d (parent p.1) active _ ((stable p.2).trans hp.symm)
        have newEq := hGroup.mpr ⟨hp,hX.1.trans hY.1.symm⟩
        have hSameSize : parentSizeAt groups (d+1) (newParent p.1) = parentSizeAt groups d (parent p.1) := by
          unfold parentSizeAt newParent parentVertex
          rw [hX.2]
        have hT : newTerm p = oldTerm p := by unfold newTerm oldTerm; rw [hSameSize]
        have hSame : p.1 ≠ p.2 ∧ newParent p.1 = newParent p.2 := ⟨distinct,newEq⟩
        have hMoved : ¬(p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ selected (parent p.1)) := fun h => active h.2.2
        have hFixed : p.1 ≠ p.2 ∧ parent p.1 = parent p.2 ∧ ¬selected (parent p.1) := ⟨distinct,hp,active⟩
        rw [if_pos hSame,if_neg hMoved,if_pos hFixed,zero_add,hT]
    · have hNo : newParent p.1 ≠ newParent p.2 := fun he => hp (hGroup.mp he).1
      simp [distinct,hNo,hp]
  · simp [distinct]

end DepthAverages
end
end WeakTotalColoring.PaletteGroups
