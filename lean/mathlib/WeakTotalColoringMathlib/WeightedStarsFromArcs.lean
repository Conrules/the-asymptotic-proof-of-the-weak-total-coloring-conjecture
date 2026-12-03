import WeakTotalColoringMathlib.StarFillWeights
import WeakTotalColoringMathlib.WeightedStarMeans
import WeakTotalColoringMathlib.StarWeightAccounting

namespace WeakTotalColoring.StarSegmentation.StarArcSystem

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}
variable [Fintype V] {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop}
variable (d : StarArcSystem old missing ordinary)

noncomputable section
open scoped Classical BigOperators
open CandidateGeometry

abbrev operationCount := Fintype.card (d.FilledKey 2000)

def operationIndex : d.FilledKey 2000 ≃ Fin d.operationCount :=
  Fintype.equivFin _

theorem indexed_atPosition (v x : V) :
    (d.filledAtPosition 2000 v x).map d.operationIndex.toEmbedding =
      atPosition (fun i => (d.filledOperation (d.operationIndex.symm i)).center)
        (fun i => StarCandidateSlots.leaves (d.filledOperation (d.operationIndex.symm i))) v x := by
  ext i
  rw [Finset.mem_map]
  change (∃ key ∈ d.filledAtPosition 2000 v x, d.operationIndex key = i) ↔ _
  rw [atPosition, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, present, e⟩
    subst i
    rw [Equiv.symm_apply_apply]
    obtain ⟨center, leaf⟩ := (d.mem_filledAtPosition _ _ k).mp present
    exact ⟨center,(StarCandidateSlots.mem_leaves _ _).mpr leaf⟩
  · intro present
    exact ⟨d.operationIndex.symm i, (d.mem_filledAtPosition _ _ _).mpr
      ⟨present.1,(StarCandidateSlots.mem_leaves _ _).mp present.2⟩,
      Equiv.apply_symm_apply _ _⟩

def weightedStars (base : Rat) (target : V → Rat) (nonneg : 0 ≤ base)
    (baseLe : ∀ x, base ≤ target x) : WeightedStars old missing d.operationCount where
  operations i := d.filledOperation (d.operationIndex.symm i)
  weight i := d.filledWeight (by decide) base target (d.operationIndex.symm i)
  nonempty i := by
    generalize d.operationIndex.symm i = key
    cases key with
    | inl seg => exact (d.segmentOperation_size seg.2.2).1
    | inr fill => change 0 < 1; decide
  size_le i := by
    generalize d.operationIndex.symm i = key
    cases key with
    | inl seg => exact (d.segmentOperation_size seg.2.2).2
    | inr fill => change 1 ≤ 2000; decide
  oneTerminal i := by
    generalize d.operationIndex.symm i = key
    cases key with
    | inl seg => exact d.segmentOperation_one_terminal seg.2.2
    | inr fill =>
      intro a b _ _
      have aLt : a.val < 1 := a.isLt
      have bLt : b.val < 1 := b.isLt
      exact Fin.ext (by omega)
  weight_nonneg i := by
    generalize d.operationIndex.symm i = key
    cases key with
    | inl seg => exact d.weightOfKey_nonneg (by decide : 0 < 2000) nonneg seg
    | inr fill => exact sub_nonneg.mpr (baseLe fill.2.val.val)
  position_le v x := by
    rw [← d.indexed_atPosition v x, Finset.card_map]
    exact (d.filledAtPosition_card_le 2000 v x).trans (by decide : 2000^2+1 ≤ positionCap)

theorem weightedStars_positionWeight (base : Rat) (target : V → Rat) (nonneg : 0 ≤ base)
    (baseLe : ∀ x, base ≤ target x) (v x : V) (adjacent : G.Adj v x) :
    (d.weightedStars base target nonneg baseLe).positionWeight v x =
      if OrdinaryPosition old ordinary v x then target x else base := by
  unfold WeightedStars.positionWeight
  change (∑ i ∈ atPosition
      (fun i => (d.filledOperation (d.operationIndex.symm i)).center)
      (fun i => StarCandidateSlots.leaves (d.filledOperation (d.operationIndex.symm i))) v x,
    d.filledWeight (L := 2000) (by decide) base target (d.operationIndex.symm i)) = _
  rw [← d.indexed_atPosition, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  exact d.filledAtPosition_weight (by decide) base target v x adjacent

theorem weightedStars_target_is_ordinary (base : Rat) (target : V → Rat) (nonneg : 0 ≤ base)
    (baseLe : ∀ x, base ≤ target x) (i : Fin d.operationCount) :
    let op := (d.weightedStars base target nonneg baseLe).operations i
    ∀ j, op.isTarget j ↔ ordinary (old.color op.center (op.leaf j) (op.leaf_adj j)) := by
  have same (key : d.FilledKey 2000) :
      ∀ j, (d.filledOperation key).isTarget j ↔
        ordinary (old.color (d.filledOperation key).center ((d.filledOperation key).leaf j)
          ((d.filledOperation key).leaf_adj j)) := by
    cases key with
    | inl seg => exact d.segmentOperation_target seg.2.2
    | inr fill => exact fun _ => ⟨fun _ => fill.2.property, fun _ => trivial⟩
  exact same (d.operationIndex.symm i)

theorem weightedStars_positionWeight_zero (base : Rat) (target : V → Rat) (nonneg : 0 ≤ base)
    (baseLe : ∀ x, base ≤ target x) {v x : V} (nonedge : ¬ G.Adj v x) :
    (d.weightedStars base target nonneg baseLe).positionWeight v x = 0 := by
  unfold WeightedStars.positionWeight
  apply Finset.sum_eq_zero
  intro i included
  obtain ⟨_, atCenter, leaves⟩ := Finset.mem_filter.mp included
  obtain ⟨j, leaf⟩ := (StarCandidateSlots.mem_leaves _ _).mp leaves
  exact (nonedge (atCenter ▸ leaf ▸ ((d.weightedStars base target nonneg baseLe).operations i).leaf_adj j)).elim

theorem weightedStars_positionWeight_le (base : Rat) (target : V → Rat) (nonneg : 0 ≤ base)
    (baseLe : ∀ x, base ≤ target x) (upper : ∀ x, target x ≤ 2) :
    ∀ v x, (d.weightedStars base target nonneg baseLe).positionWeight v x ≤ 2 := by
  intro v x
  by_cases adjacent : G.Adj v x
  · rw [d.weightedStars_positionWeight base target nonneg baseLe v x adjacent]
    split
    · exact upper x
    · exact (baseLe x).trans (upper x)
  · rw [d.weightedStars_positionWeight_zero base target nonneg baseLe adjacent]
    decide

theorem weightedStars_internalPosition (base : Rat) (target : V → Rat) (nonneg : 0 ≤ base)
    (baseLe : ∀ x, base ≤ target x) (v x : V) :
    (d.weightedStars base target nonneg baseLe).internalPositionWeight v x =
      d.internalAtPosition (by decide : 0 < 2000) base v x := by
  let family := d.weightedStars base target nonneg baseLe
  let F := atPosition (fun i => (family.operations i).center) (fun i => StarCandidateSlots.leaves (family.operations i)) v x
  have cut : Finset.univ.filter (fun i => (family.operations i).center=v ∧ family.targetRole i x=true) =
      F.filter (fun i => family.targetRole i x=true) := by
    ext i
    simp only [F, atPosition, Finset.mem_filter, Finset.mem_univ, true_and, StarCandidateSlots.mem_leaves]
    constructor
    · rintro ⟨center, role⟩
      obtain ⟨p, atLeaf, _⟩ := of_decide_eq_true role
      exact ⟨⟨center, p, atLeaf⟩, role⟩
    · rintro ⟨⟨center, _⟩, role⟩
      exact ⟨center, role⟩
  unfold WeightedStars.internalPositionWeight
  change (∑ i ∈ Finset.univ.filter (fun i => (family.operations i).center=v ∧ family.targetRole i x=true),
    family.weight i) = _
  rw [cut, Finset.sum_filter]
  have mapF : (d.filledAtPosition 2000 v x).map d.operationIndex.toEmbedding = F :=
    d.indexed_atPosition v x
  rw [← mapF, Finset.sum_map]
  change (∑ k ∈ d.filledAtPosition 2000 v x,
    if family.targetRole (d.operationIndex k) x=true then family.weight (d.operationIndex k) else 0) = _
  rw [d.sum_filledAtPosition]
  unfold internalAtPosition
  rw [Finset.sum_filter]
  have roleKey (key : d.FilledKey 2000) :
      family.targetRole (d.operationIndex key) x=true ↔
        ∃ p, (d.filledOperation key).leaf p=x ∧ ((d.filledOperation key).next p).isSome=true := by
    have opEq : family.operations (d.operationIndex key) = d.filledOperation key :=
      congrArg d.filledOperation (d.operationIndex.symm_apply_apply key)
    unfold WeightedStars.targetRole
    rw [decide_eq_true_eq, opEq]
  have weightKey (key : d.FilledKey 2000) :
      family.weight (d.operationIndex key)=d.filledWeight (by decide) base target key := by
    simp [family, weightedStars]
  rw [show (∑ k ∈ fillerAtPosition old ordinary v x,
      if family.targetRole (d.operationIndex (.inr k)) x=true then family.weight (d.operationIndex (.inr k)) else 0)=0 by
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (fun role => by
      obtain ⟨p, _, active⟩ := (roleKey (.inr k)).mp role
      exact Bool.noConfusion active)]]
  rw [add_zero]
  apply Finset.sum_congr rfl
  intro k _
  exact if_congr (roleKey (.inl k)) (weightKey (.inl k)) rfl

end
end WeakTotalColoring.StarSegmentation.StarArcSystem
