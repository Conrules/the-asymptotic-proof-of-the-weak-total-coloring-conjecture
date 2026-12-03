import WeakTotalColoringMathlib.Theorem18SparseStartupPlan

namespace WeakTotalColoring

open DenseAssignments ColorCut GraphFinsets VirtualColoring
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)}

theorem cutError_le_degree_over_thousand {D : Nat} (large : 2^40 ≤ D) :
    cutError D ≤ (D : ℚ)/1000 := by
  have D0 : 0 < D := (by norm_num : 0 < (2 : Nat)^40).trans_le large
  have log : 40 ≤ D.log2 := (Nat.le_log2 D0.ne').mpr large
  have p : (1000 : Nat) ≤ 2^(D.log2/4) :=
    (by decide : 1000 ≤ (2 : Nat)^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold cutError
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast p)

theorem crossing_sparse_card_eq_starCount (partition : DenseDecomposition G D scale 400)
    (bits : Fin n → Bool) (v : Fin n) :
    ((crossingHeads G bits v).toFinset ∩ partition.sparse).card =
      starCount v (cutSubset G partition.cutTag v (some none)) bits := by
  let ends := cutSubset G partition.cutTag v (some none)
  let cross := ends.filter (fun x => bits v != bits x)
  have eq : (crossingHeads G bits v).toFinset ∩ partition.sparse = cross.toFinset := by
    ext x
    simp only [Finset.mem_inter,List.mem_toFinset,mem_crossingHeads,cross,List.mem_filter,
      bne_iff_ne,ends,partition.cutSubset_sparse,mem_neighbors]
    tauto
  rw [eq,List.toFinset_card_of_nodup ((cutSubset_nodup partition.cutTag v (some none)).filter _)]
  rfl

/-- The first cut gives a lower bound for the raw palette size and an
upper bound for the crossed sparse proposals into any block vertex. -/
theorem sparse_raw_cut_bounds (partition : DenseDecomposition G D scale 400)
    (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D) (bits : Fin n → Bool)
    {K : Nat} {z : ℚ}
    (cut : Section5CutGood old regular partition.cutTag K z bits) (error : z ≤ (D : ℚ)/1000) :
    (∀ x, (499/1000 : ℚ)*(D : ℚ) ≤ ((crossingHeads G bits x).length : ℚ)) ∧
    (∀ b y, y ∈ partition.blocks b →
      (((crossingHeads G bits y).toFinset ∩ partition.sparse).card : ℚ) ≤ (63/500 : ℚ)*(D : ℚ)) := by
  constructor
  · intro x
    have h := (abs_lt.mp (cut.1 x none)).1
    change -z < ((crossingHeads G bits x).length : ℚ) - ((cutNeighbors G x).length : ℚ)/2 at h
    have deg : (cutNeighbors G x).length = D := regular x
    rw [deg] at h
    linarith only [h,error]
  · intro b y hy
    have h := (abs_lt.mp (cut.1 y (some none))).2
    rw [← crossing_sparse_card_eq_starCount partition bits y, partition.cutSubset_sparse_length] at h
    have subset : neighbors G y ∩ partition.sparse ⊆ neighbors G y \ partition.blocks b := by
      intro x xm
      obtain ⟨adj,sparse⟩ := Finset.mem_inter.mp xm
      exact Finset.mem_sdiff.mpr ⟨adj,(partition.mem_sparse x).mp sparse b⟩
    have count := (Finset.card_le_card subset).trans (partition.inside_exterior_degree_le regular b y hy)
    have rate : (((neighbors G y ∩ partition.sparse).card : Nat) : ℚ) ≤ (D : ℚ)/4 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 4)).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < (4 : Nat))).mp count
    linarith only [h,error,rate]

end

end WeakTotalColoring
