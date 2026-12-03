import WeakTotalColoringMathlib.WeightedStarsFromArcs
import WeakTotalColoringMathlib.StarPositionCounts

namespace WeakTotalColoring.StarSegmentation.StarArcSystem

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}
variable [Fintype V] {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop}
variable (d : StarArcSystem old missing ordinary)

noncomputable section
open scoped Classical BigOperators

def HasArcAt (v x : V) : Prop := ∃ h : G.Adj v x, ∃ y, d.next v ⟨x,h⟩ = some y

def arcCenters (x : V) : Finset V := Finset.univ.filter (fun v => d.HasArcAt v x)

def arcTails (v : V) : Finset V := Finset.univ.filter (fun x => d.HasArcAt v x)

theorem arcCenters_subset_neighbors (x : V) : d.arcCenters x ⊆ neighborSet G x := by
  intro v h
  obtain ⟨hit, _⟩ := (Finset.mem_filter.mp h).2
  exact (mem_neighborSet G x v).mpr (G.adj_symm hit)

theorem arcTails_subset_neighbors (v : V) : d.arcTails v ⊆ neighborSet G v := by
  intro x h
  obtain ⟨hit, _⟩ := (Finset.mem_filter.mp h).2
  exact (mem_neighborSet G v x).mpr hit

theorem internalAtPosition_ge_of_hasArcAt {L : Nat} (positive : 0 < L) {base : Rat}
    (nonneg : 0 ≤ base) (v x : V) (hit : d.HasArcAt v x) :
    base*(1-2/(L : Rat)) ≤ d.internalAtPosition positive base v x := by
  obtain ⟨adj, y, arc⟩ := hit
  exact d.internalAtPosition_ge_of_arc (L := L) positive nonneg v (x := ⟨x, adj⟩) (y := y) arc

section Weighted
variable {base : Rat} {target : V → Rat} (nonneg : 0 ≤ base) (baseLe : ∀ x, base ≤ target x)

theorem weightedStars_internalPosition_weight_of_arc (v x : V) (hit : d.HasArcAt v x) :
    base*(1-2/(2000 : Rat)) ≤ (d.weightedStars base target nonneg baseLe).internalPositionWeight v x := by
  have kept := d.internalAtPosition_ge_of_hasArcAt (L := 2000) (by decide) nonneg v x hit
  have weight := d.weightedStars_internalPosition base target nonneg baseLe v x
  exact kept.trans_eq weight.symm

theorem weightedStars_internalPosition_nonneg (v x : V) :
    0 ≤ (d.weightedStars base target nonneg baseLe).internalPositionWeight v x := by
  apply Finset.sum_nonneg
  exact fun i _ => (d.weightedStars base target nonneg baseLe).weight_nonneg i

theorem weightedStars_internalLeaf_lower (x : V) :
    ((d.arcCenters x).card : Rat)*base*(1-2/(2000 : Rat)) ≤
      (d.weightedStars base target nonneg baseLe).internalLeafWeight x := by
  let family := d.weightedStars base target nonneg baseLe
  rw [← family.sum_internalPosition_at_leaf]
  calc
    _ = ∑ _v ∈ d.arcCenters x, base*(1-2/(2000 : Rat)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ v ∈ d.arcCenters x, family.internalPositionWeight v x :=
      Finset.sum_le_sum (fun v h => d.weightedStars_internalPosition_weight_of_arc nonneg baseLe v x
        (Finset.mem_filter.mp h).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => d.weightedStars_internalPosition_nonneg nonneg baseLe v x)

theorem weightedStars_arcCenter_lower (v : V) :
    ((d.arcTails v).card : Rat)*base*(1-2/(2000 : Rat)) ≤
      (d.weightedStars base target nonneg baseLe).arcCenterWeight v := by
  let family := d.weightedStars base target nonneg baseLe
  rw [← family.sum_internalPosition_at_center]
  calc
    _ = ∑ _x ∈ d.arcTails v, base*(1-2/(2000 : Rat)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ x ∈ d.arcTails v, family.internalPositionWeight v x :=
      Finset.sum_le_sum (fun x h => d.weightedStars_internalPosition_weight_of_arc nonneg baseLe v x
        (Finset.mem_filter.mp h).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => d.weightedStars_internalPosition_nonneg nonneg baseLe v x)

theorem weightedStars_internalLeaf_upper {D : Nat} (regular : G.Regular D) (x : V) :
    (d.weightedStars base target nonneg baseLe).internalLeafWeight x ≤ base*(D : Rat) := by
  let family := d.weightedStars base target nonneg baseLe
  rw [← family.sum_internalPosition_at_leaf]
  have keep : (∑ v : V, family.internalPositionWeight v x) =
      ∑ v ∈ neighborSet G x, family.internalPositionWeight v x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ outside
    have noEdge : ¬ G.Adj v x := fun h => outside ((mem_neighborSet G x v).mpr (G.adj_symm h))
    rw [d.weightedStars_internalPosition base target nonneg baseLe]
    simp [internalAtPosition, d.key_at_neighbor noEdge]
  rw [keep]
  calc
    _ ≤ ∑ _v ∈ neighborSet G x, base := Finset.sum_le_sum (fun v h => by
      rw [d.weightedStars_internalPosition base target nonneg baseLe]
      exact d.internalAtPosition_le (by decide : 0 < 2000) nonneg v x (G.adj_symm ((mem_neighborSet G x v).mp h)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, neighborSet_card, regular, mul_comm]

end Weighted
end
end WeakTotalColoring.StarSegmentation.StarArcSystem
