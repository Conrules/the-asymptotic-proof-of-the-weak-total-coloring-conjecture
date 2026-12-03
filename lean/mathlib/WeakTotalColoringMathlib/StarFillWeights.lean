import WeakTotalColoringMathlib.StarArcPieces
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

namespace WeakTotalColoring.StarSegmentation

universe u v w
variable {V : Type u} {C : Type v} {G : Graph V}
variable [Fintype V] {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop}

noncomputable section
open scoped Classical BigOperators

/-- An ordinary one-leaf path fills exactly one leaf position. -/
def singletonStar (old : EdgeColoring G C) (missing : V → C) (v x : V) (adjacent : G.Adj v x) :
    StarOperation old missing where
  center := v
  size := 1
  leaf _ := x
  leaf_adj _ := adjacent
  leaf_injective _ := Subsingleton.elim _ _
  next _ := none
  next_injective h _ := by cases h
  isTarget _ := True
  internal_target h := by cases h
  shifted_color h := by cases h

namespace StarArcSystem

variable (d : StarArcSystem old missing ordinary)

def OrdinaryPosition (old : EdgeColoring G C) (ordinary : C → Prop) (v x : V) : Prop :=
  ∃ adjacent : G.Adj v x, ordinary (old.color v x adjacent)

abbrev FillerKey (old : EdgeColoring G C) (ordinary : C → Prop) :=
  Σ v : V, {x : StarNeighbor G v // ordinary (old.color v x.val x.property)}

abbrev FilledKey (L : Nat) := d.PieceKey L ⊕ FillerKey old ordinary

def fillerOperation (k : FillerKey old ordinary) : StarOperation old missing :=
  singletonStar old missing k.1 k.2.val.val k.2.val.property

def filledOperation {L : Nat} : d.FilledKey L → StarOperation old missing :=
  Sum.elim d.operationOfKey fillerOperation

def filledWeight {L : Nat} (positive : 0 < L) (base : Rat) (target : V → Rat) :
    d.FilledKey L → Rat :=
  Sum.elim (d.weightOfKey positive base) (fun k => target k.2.val.val-base)

def fillerAtPosition (old : EdgeColoring G C) (ordinary : C → Prop) (v x : V) :
    Finset (FillerKey old ordinary) :=
  Finset.univ.filter (fun k => k.1=v ∧ k.2.val.val=x)

theorem fillerAtPosition_card (v x : V) :
    (fillerAtPosition old ordinary v x).card = if OrdinaryPosition old ordinary v x then 1 else 0 := by
  by_cases ordinaryAt : OrdinaryPosition old ordinary v x
  · obtain ⟨adjacent, color⟩ := ordinaryAt
    let key : FillerKey old ordinary := ⟨v, ⟨⟨x,adjacent⟩,color⟩⟩
    have onlyKey : fillerAtPosition old ordinary v x = {key} := by
      ext k
      obtain ⟨a, y⟩ := k
      simp only [fillerAtPosition, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, same⟩
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext same)))
      · intro eq
        have first := congrArg Sigma.fst eq
        change a = v at first
        subst a
        have second := (Sigma.mk.inj_iff.mp eq).2
        exact ⟨rfl, congrArg (fun b => b.val.val) (eq_of_heq second)⟩
    rw [onlyKey, Finset.card_singleton, if_pos ⟨adjacent,color⟩]
  · have noKey : fillerAtPosition old ordinary v x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨v',witness⟩ h
      have eqs : v'=v ∧ witness.val.val=x := by simpa [fillerAtPosition] using h
      obtain ⟨rfl,eq⟩ := eqs
      obtain ⟨⟨y,adjacent⟩,color⟩ := witness
      change y=x at eq
      subst y
      exact ordinaryAt ⟨adjacent,color⟩
    rw [noKey, Finset.card_empty, if_neg ordinaryAt]

def filledAtPosition (L : Nat) (v x : V) : Finset (d.FilledKey L) :=
  Finset.univ.filter (fun k => (d.filledOperation k).center = v ∧ ∃ i, (d.filledOperation k).leaf i = x)

theorem mem_filledAtPosition {L : Nat} (v x : V) (k : d.FilledKey L) :
    k ∈ d.filledAtPosition L v x ↔ (d.filledOperation k).center = v ∧ ∃ i, (d.filledOperation k).leaf i = x := by
  simp [filledAtPosition]

theorem sum_filledAtPosition {A : Type w} [AddCommMonoid A] {L : Nat} (v x : V)
    (f : d.FilledKey L → A) :
    (∑ key ∈ d.filledAtPosition L v x, f key) =
      (∑ key ∈ d.keysAtPosition L v x, f (.inl key)) +
      (∑ key ∈ fillerAtPosition old ordinary v x, f (.inr key)) := by
  unfold filledAtPosition keysAtPosition fillerAtPosition
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hit : d.keyAtPosition v x k
    · have included : (d.filledOperation (Sum.inl k)).center=v ∧
          ∃ i, (d.filledOperation (Sum.inl k)).leaf i=x := hit
      rw [if_pos included, if_pos hit]
    · have excluded : ¬ ((d.filledOperation (Sum.inl k)).center=v ∧
          ∃ i, (d.filledOperation (Sum.inl k)).leaf i=x) := hit
      rw [if_neg excluded, if_neg hit]
  · apply Finset.sum_congr rfl
    intro k _
    simp [filledOperation, fillerOperation, singletonStar]

theorem filledAtPosition_card_le (L : Nat) (v x : V) :
    (d.filledAtPosition L v x).card ≤ L^2+1 := by
  rw [Finset.card_eq_sum_ones, d.sum_filledAtPosition, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
  apply Nat.add_le_add (d.keysAtPosition_card_le L v x)
  rw [fillerAtPosition_card (old := old) (ordinary := ordinary)]
  split <;> decide

theorem filledAtPosition_weight {L : Nat} (positive : 0 < L) (base : Rat) (target : V → Rat)
    (v x : V) (adjacent : G.Adj v x) :
    (∑ key ∈ d.filledAtPosition L v x, d.filledWeight positive base target key) =
      if OrdinaryPosition old ordinary v x then target x else base := by
  rw [d.sum_filledAtPosition]
  change (∑ key ∈ d.keysAtPosition L v x, d.weightOfKey positive base key) + _ = _
  rw [d.keysAtPosition_weight positive base v x adjacent]
  have same : (∑ k ∈ fillerAtPosition old ordinary v x, d.filledWeight positive base target (.inr k)) =
      ((fillerAtPosition old ordinary v x).card : Rat)*(target x-base) := by
    calc
      _ = ∑ _k ∈ fillerAtPosition old ordinary v x, (target x-base) := by
        apply Finset.sum_congr rfl
        intro ⟨center, leaf⟩ hit
        have h : center=v ∧ leaf.val.val=x := by simpa [fillerAtPosition] using hit
        change target leaf.val.val-base = _
        rw [h.2]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_sub]
  rw [same, fillerAtPosition_card]
  split <;> simp

end StarArcSystem
end
end WeakTotalColoring.StarSegmentation
