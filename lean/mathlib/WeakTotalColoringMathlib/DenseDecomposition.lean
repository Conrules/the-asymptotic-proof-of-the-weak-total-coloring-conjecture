import WeakTotalColoringMathlib.GraphDegreeWithin
import WeakTotalColoringMathlib.DenseBoundary
import WeakTotalColoringMathlib.DyadicDegreeScale

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

def denseTolerance (D scale exponent : Nat) : Rat :=
  1/(dyadicDegreeRoot D scale : Rat)^exponent

/-- The dense blocks of the manuscript with a finite index type and
the original duplicate-free lists. -/
structure DenseDecomposition (G : Graph V) (D scale exponent : Nat) where
  count : Nat
  radius : Nat
  lists : Fin count → List V
  representative : Fin count → V
  quality : ∀ b, G.DenseBlock D radius (representative b) (lists b)
  separated : ∀ ⦃b c⦄, b ≠ c → ∀ x ∈ lists b, x ∉ lists c
  radiusSmall : 1024*radius ≤ D
  radiusDyadic : radius ≤ 2^(scale+1)*(dyadicDegreeRoot D scale)^(scale-exponent)
  representativeDense : ∀ b, (G.closedMissingPairs (representative b) : Rat) ≤
    (denseTolerance D scale exponent*(D : Rat))*(D : Rat)
  coversDense : ∀ x, (G.closedMissingPairs x : Rat) ≤
    (denseTolerance D scale exponent*(D : Rat))*(D : Rat) → ∃ b, x ∈ lists b
  sparseMissing : ∀ x, (∀ b, x ∉ lists b) →
    (denseTolerance D scale exponent*(D : Rat))*(D : Rat) < (G.openMissingPairs x : Rat)

namespace DenseDecomposition

variable {G : Graph V} {D scale exponent : Nat} (partition : DenseDecomposition G D scale exponent)

abbrev Index := Fin partition.count

def blocks (b : partition.Index) : Finset V := (partition.lists b).toFinset

@[simp] theorem mem_blocks (b : partition.Index) (x : V) :
    x ∈ partition.blocks b ↔ x ∈ partition.lists b := List.mem_toFinset

theorem blocks_disjoint {b c : partition.Index} (different : b ≠ c) :
    Disjoint (partition.blocks b) (partition.blocks c) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact partition.separated different x ((partition.mem_blocks b x).mp hx) ((partition.mem_blocks c x).mp hy)

theorem blocks_card (b : partition.Index) : (partition.blocks b).card = (partition.lists b).length :=
  List.toFinset_card_of_nodup (partition.quality b).nodup

theorem blocks_size (b : partition.Index) :
    D+1 ≤ (partition.blocks b).card+32*partition.radius ∧
      (partition.blocks b).card ≤ D+1+32*partition.radius := by
  rw [blocks_card]
  exact ⟨(partition.quality b).size_lower,(partition.quality b).size_upper⟩

theorem blocks_size_linear (D2 : 2 ≤ D) (b : partition.Index) :
    D ≤ 2*(partition.blocks b).card ∧ (partition.blocks b).card ≤ 2*D := by
  obtain ⟨lower,upper⟩ := partition.blocks_size b
  have room := partition.radiusSmall
  omega

theorem internal_degree (b : partition.Index) (x : V) (inside : x ∈ partition.blocks b) :
    3*D ≤ 4*(neighbors G x ∩ partition.blocks b).card := by
  have bound := (partition.quality b).internal_degree x ((partition.mem_blocks b x).mp inside)
  rwa [degreeWithin_eq_inter_card G _ (partition.quality b).nodup] at bound

theorem inside_exterior_degree_le (regular : G.Regular D) (b : partition.Index) (x : V)
    (inside : x ∈ partition.blocks b) : (neighbors G x \ partition.blocks b).card ≤ D/4 := by
  have partitionCount := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : neighbors G x ∩ partition.blocks b ⊆ neighbors G x)
  have eq : neighbors G x \ (neighbors G x ∩ partition.blocks b) = neighbors G x \ partition.blocks b := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [eq, neighbors_card, regular x] at partitionCount
  have lower := partition.internal_degree b x inside
  omega

theorem exterior_degree (b : partition.Index) (x : V) (outside : x ∉ partition.blocks b) :
    4*(neighbors G x ∩ partition.blocks b).card ≤ 3*D := by
  have bound := (partition.quality b).exterior_degree x (fun h => outside ((partition.mem_blocks b x).mpr h))
  rwa [degreeWithin_eq_inter_card G _ (partition.quality b).nodup] at bound

theorem exterior_degree_le (b : partition.Index) (x : V) (outside : x ∉ partition.blocks b) :
    (neighbors G x ∩ partition.blocks b).card ≤ 3*D/4 := by
  have bound := partition.exterior_degree b x outside
  omega

theorem boundary_eq_exterior (b : partition.Index) :
    G.boundarySize (fun x => decide (x ∈ partition.lists b)) =
      ∑ x ∈ G.vertices.toFinset, exteriorWeight G (partition.blocks b) x := by
  rw [G.boundary_eq_sum_exterior_degrees _ (partition.quality b).nodup,
    ← List.sum_toFinset _ (G.vertices_nodup.filter _), List.toFinset_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rw [degreeWithin_eq_inter_card G _ (partition.quality b).nodup]
  by_cases outside : x ∉ partition.blocks b
  · have h : x ∉ partition.lists b := fun hit => outside ((partition.mem_blocks b x).mpr hit)
    simp [h, exteriorWeight, blocks]
  · have h : ¬ x ∉ partition.lists b := fun none => outside
      (fun inside => none ((partition.mem_blocks b x).mp inside))
    simp [h, exteriorWeight]

theorem boundary_le (b : partition.Index) :
    (∑ x ∈ G.vertices.toFinset, exteriorWeight G (partition.blocks b) x) ≤ 66*partition.radius*D := by
  rw [← partition.boundary_eq_exterior]
  exact (partition.quality b).boundary

theorem boundary_le_dyadic (hD : 0 < D) (scale0 : 0 < scale) (b : partition.Index) :
    (∑ x ∈ G.vertices.toFinset, exteriorWeight G (partition.blocks b) x) ≤
      (66*2^(scale+1)*2^scale)*(dyadicDegreeRoot D scale)^((scale-exponent)+scale) := by
  let U := dyadicDegreeRoot D scale
  have cap : D ≤ 2^scale*U^scale := (dyadicDegreeRoot_power_bounds hD scale0).2.le
  calc
    _ ≤ 66*partition.radius*D := partition.boundary_le b
    _ ≤ 66*(2^(scale+1)*U^(scale-exponent))*(2^scale*U^scale) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ partition.radiusDyadic) cap
    _ = _ := by rw [pow_add]; ring

def sparse : Finset V :=
  G.vertices.toFinset.filter fun x => ∀ b, x ∉ partition.blocks b

@[simp] theorem mem_sparse (x : V) : x ∈ partition.sparse ↔ ∀ b, x ∉ partition.blocks b := by
  simp only [sparse, Finset.mem_filter, List.mem_toFinset, G.mem_vertices, true_and]

theorem sparse_missing (x : V) (outside : x ∈ partition.sparse) :
    (denseTolerance D scale exponent*(D : Rat))*(D : Rat) < (G.openMissingPairs x : Rat) :=
  partition.sparseMissing x (fun b hit => (partition.mem_sparse x).mp outside b ((partition.mem_blocks b x).mpr hit))

end DenseDecomposition

/-- Instantiate the integer decomposition at the common dyadic scale.
The cutoff is independent of the ambient graph. -/
theorem eventually_dense_decomposition (scale exponent : Nat) (positive : 0 < exponent)
    (fits : exponent ≤ scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ {V : Type u} [DecidableEq V] (G : Graph V),
      G.Regular D → Nonempty (DenseDecomposition G D scale exponent) := by
  have sc0 := positive.trans_le fits
  obtain ⟨D₀,D₀Pos,room⟩ := eventually_dyadicDegreeRoot_ge scale 2048 sc0
  refine ⟨D₀,D₀Pos,?_⟩
  intro D large V _ G regular
  let U := dyadicDegreeRoot D scale
  have U0 : 0 < U := dyadicDegreeRoot_pos D scale
  have Ularge : 2048 ≤ U := room D large
  obtain ⟨lower,upper⟩ := dyadicDegreeRoot_power_bounds (D₀Pos.trans_le large) sc0
  have powLarge : 2048 ≤ U^exponent := Ularge.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right U0 (Nat.succ_le_of_lt positive))
  have denom : (0 : ℚ) < (U : ℚ)^exponent := by exact_mod_cast Nat.pow_pos U0
  have D0 : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (D₀Pos.trans_le large)
  let ε := denseTolerance D scale exponent
  have form : ε*(D : ℚ) = (D : ℚ)/(U : ℚ)^exponent := by
    unfold ε denseTolerance
    change 1/(U : ℚ)^exponent*(D : ℚ) = _
    ring
  have lo : 1 ≤ ε*(D : ℚ) := by
    rw [form]
    apply (le_div_iff₀ denom).mpr
    rw [one_mul]
    exact_mod_cast (Nat.pow_le_pow_right U0 fits).trans lower
  have fraction : ε*(D : ℚ) ≤ (D : ℚ)/2048 := by
    rw [form]
    exact div_le_div_of_nonneg_left D0.le (by norm_num) (by exact_mod_cast powLarge)
  have hi : 1024*(ε*(D : ℚ)+1) ≤ (D : ℚ) := by linarith only [lo, fraction]
  obtain ⟨r,I,list,rep,blocks,rBound,complete,quality,apart,covers,sparse⟩ :=
    G.exists_dense_block_decomposition_rational regular ε lo hi
  let indices := list.toFinset
  let _ : Fintype I := ⟨indices,fun i => List.mem_toFinset.mpr (complete i)⟩
  let f : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have rSmall : 1024*r ≤ D := by
    have h : (1024 : ℚ)*(r : ℚ) ≤ (D : ℚ) := by linarith only [rBound, fraction]
    exact_mod_cast h
  have rDyadic : r ≤ 2^(scale+1)*U^(scale-exponent) := by
    have upperQ : (D : ℚ) ≤ (2 : ℚ)^scale*(U : ℚ)^scale := by exact_mod_cast upper.le
    have divQ : (D : ℚ)/(U : ℚ)^exponent ≤ (2 : ℚ)^scale*(U : ℚ)^(scale-exponent) := calc
      _ ≤ ((2 : ℚ)^scale*(U : ℚ)^scale)/(U : ℚ)^exponent :=
        div_le_div_of_nonneg_right upperQ denom.le
      _ = _ := by
        have eq : (U : ℚ)^scale = (U : ℚ)^(scale-exponent)*(U : ℚ)^exponent := by
          rw [← pow_add, Nat.sub_add_cancel fits]
        apply (div_eq_iff denom.ne').mpr
        rw [eq]
        ring
    have bound : (r : ℚ) ≤ (2 : ℚ)^(scale+1)*(U : ℚ)^(scale-exponent) := by
      rw [pow_succ']
      have r' := rBound
      rw [form] at r'
      nlinarith only [r', divQ]
    exact_mod_cast bound
  refine ⟨{
    count := Fintype.card I, radius := r, lists := blocks ∘ f, representative := rep ∘ f
    quality := fun b => (quality (f b)).2
    separated := fun {b c} ne => apart (f b) (f c) (fun eq => ne (f.injective eq))
    radiusSmall := rSmall, radiusDyadic := rDyadic
    representativeDense := fun b => (quality (f b)).1
    coversDense := fun x hx => ?_
    sparseMissing := fun x hx => ?_ }⟩
  · obtain ⟨i, hit⟩ := covers x hx
    refine ⟨f.symm i, ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hit
  · apply sparse x
    intro i hit
    apply hx (f.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hit

end
end WeakTotalColoring.DenseAssignments
