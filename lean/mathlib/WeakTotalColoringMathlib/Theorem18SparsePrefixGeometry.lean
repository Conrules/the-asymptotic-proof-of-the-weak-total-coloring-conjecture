import WeakTotalColoringMathlib.Theorem18Prefix
import WeakTotalColoringMathlib.SparseWeightedTestFamily

namespace WeakTotalColoring

open DenseAssignments NarrowCells OptionTable GraphFinsets
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)}

theorem exteriorBoundary_card_eq_sum (G : Graph (Fin n)) (block : Finset (Fin n)) :
    (NarrowCells.Layout.exteriorBoundary G block).card =
      ∑ y ∈ block, (neighbors G y \ block).card := by
  let cells := NarrowCells.Layout.exteriorBoundary G block
  have lays (p : Fin n × Fin n) (pm : p ∈ cells) : p.2 ∈ block :=
    (Finset.mem_product.mp (Finset.mem_filter.mp pm).1).2
  change cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := cells) (t := block) lays]
  apply Finset.sum_congr rfl
  intro y ym
  have eq : cells.filter (fun p => p.2 = y) =
      (neighbors G y \ block).image (fun x => (x,y)) := by
    ext p
    obtain ⟨x,z⟩ := p
    constructor
    · intro hm
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hm
      change z = y at e
      subst z
      obtain ⟨inside,adj⟩ := Finset.mem_filter.mp h
      have outside : x ∉ block := (Finset.mem_sdiff.mp (Finset.mem_product.mp inside).1).2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨(mem_neighbors G _ _).mpr (G.adj_symm adj),outside⟩,rfl⟩
    · intro m
      obtain ⟨u,um,pEq⟩ := Finset.mem_image.mp m
      obtain ⟨e,h⟩ := Prod.mk.inj pEq
      subst x
      subst z
      obtain ⟨nei,outside⟩ := Finset.mem_sdiff.mp um
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,ym⟩,
          G.adj_symm ((mem_neighbors G _ _).mp nei)⟩,rfl⟩
  rw [eq,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

theorem sparseBoundary_subset_exteriorBoundary (G : Graph (Fin n)) (sparse block : Finset (Fin n))
    (apart : ∀ x ∈ sparse, x ∉ block) :
    OptionTable.sparseBoundary G sparse block ⊆ NarrowCells.Layout.exteriorBoundary G block := by
  intro e em
  obtain ⟨pair,edge⟩ := Finset.mem_filter.mp em
  obtain ⟨s,b⟩ := Finset.mem_product.mp pair
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,apart _ s⟩,b⟩,edge⟩

theorem partition_exteriorBoundary_scaled (partition : DenseDecomposition G D scale 400)
    (D0 : 0 < D) (s400 : 400 ≤ scale) (b : partition.Index) :
    (NarrowCells.Layout.exteriorBoundary G (partition.blocks b)).card ≤
      denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(2*scale-400) := by
  rw [exteriorBoundary_card_eq_sum]
  exact partition_boundary_scaled partition D0 s400 b

set_option maxRecDepth 1200 in
set_option exponentiation.threshold 512 in
theorem partition_sparseBoundary_weighted (partition : DenseDecomposition G D scale 400)
    (D0 : 0 < D) (s400 : 400 ≤ scale) (b : partition.Index) :
    (OptionTable.sparseBoundary G partition.sparse (partition.blocks b)).card*
      (dyadicDegreeRoot D scale)^400 ≤ denseBoundaryConstant scale*D^2 := by
  let r := dyadicDegreeRoot D scale
  have raw := (Finset.card_le_card (sparseBoundary_subset_exteriorBoundary G partition.sparse
    (partition.blocks b) (fun x hx => (partition.mem_sparse x).mp hx b))).trans
      (partition_exteriorBoundary_scaled partition D0 s400 b)
  have s0 : 0 < scale := by omega
  have dn : r^scale ≤ D := (dyadicDegreeRoot_power_bounds D0 s0).1
  have power : (2*scale-400)+400 = scale*2 := by omega
  calc
    _ ≤ (denseBoundaryConstant scale*r^(2*scale-400))*r^400 := Nat.mul_le_mul_right _ raw
    _ = denseBoundaryConstant scale*(r^scale)^2 := by
      rw [Nat.mul_assoc, ← pow_add, power, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dn _)

theorem replayBudget_ge_two_early_scores {r scale : Nat} (r2 : 2 ≤ r) (s3 : 3 ≤ scale) :
    r^(scale-3)+r^(scale-3) ≤ r^(scale-2) := by
  calc
    _ = r^(scale-3)*2 := by omega
    _ ≤ r^(scale-3)*r := Nat.mul_le_mul_left _ r2
    _ = _ := by rw [← pow_succ, show scale-3+1=scale-2 by omega]

end

end WeakTotalColoring
