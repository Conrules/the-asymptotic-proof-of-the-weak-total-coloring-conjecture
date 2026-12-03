import WeakTotalColoringMathlib.Theorem18SparsePlanScales
import WeakTotalColoringMathlib.Theorem18SparseNarrowScores

namespace WeakTotalColoring

open DenseAssignments GraphFinsets SparseStartup OptionTable NarrowCells
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)} (partition : DenseDecomposition G D scale 400)

def prefixDenseNeighbors (x : Fin n) : Nat := ∑ b, (neighbors G x ∩ partition.blocks b).card

def prefixExteriorFraction (x : Fin n) : ℝ := (prefixDenseNeighbors partition x : ℝ)/(D : ℝ)

theorem prefixDenseNeighbors_le_degree (x : Fin n) : prefixDenseNeighbors partition x ≤ G.degree x := by
  let S := (Finset.univ : Finset partition.Index).sigma (fun b => neighbors G x ∩ partition.blocks b)
  have hCard : S.card = prefixDenseNeighbors partition x := Finset.card_sigma _ _
  have bound : S.card ≤ (neighbors G x).card := by
    apply Finset.card_le_card_of_injOn (fun t : Σ _ : partition.Index, Fin n => t.2)
    · intro t tm
      exact (Finset.mem_inter.mp (Finset.mem_sigma.mp tm).2).1
    · intro t tm s sm same
      change t.2 = s.2 at same
      have block : t.1 = s.1 := by
        by_contra different
        exact Finset.disjoint_left.mp (partition.blocks_disjoint different)
          (Finset.mem_inter.mp (Finset.mem_sigma.mp tm).2).2
          (same.symm ▸ (Finset.mem_inter.mp (Finset.mem_sigma.mp sm).2).2)
      exact Sigma.ext block (heq_of_eq same)
  rw [← hCard]
  exact bound.trans ((neighbors_card G x).le)

set_option maxRecDepth 1400 in
/-- The exact ceiling used for narrow deletion is bounded by the dense
neighbor mass and a fixed logarithmic allowance. -/
theorem prefixNarrowMargin_normalized_le (x : Fin n)
    (D8 : 8 ≤ D) (scaleLarge : 400 ≤ scale)
    (large : 32*(16*denseBoundaryConstant scale+1) ≤ D) :
    (prefixNarrowMargin partition x : ℝ)/(D : ℝ) ≤
      (3072*(denseBoundaryConstant scale : ℝ)/(dyadicDegreeRoot D scale : ℝ)^400)*
        prefixExteriorFraction partition x + 41*((D.log2 : ℝ)+1)/(D : ℝ) := by
  let d := (D : ℝ)
  let r := (dyadicDegreeRoot D scale : ℝ)
  let C := (denseBoundaryConstant scale : ℝ)
  let W := (prefixDenseNeighbors partition x : ℝ)
  let M := (Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D)) : ℝ)+1
  let L := (D.log2 : ℝ)+1
  let K := (prefixNarrowColorCap D scale : ℝ)
  let q := (2 : ℝ)/((D/4 : Nat) : ℝ)
  have D0 : 0 < D := by omega
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast D0
  have r0 : 0 < r := by dsimp [r]; exact_mod_cast dyadicDegreeRoot_pos D scale
  have q0 : 0 ≤ q := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have qLe : q ≤ 16/d := by
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < D/4 by omega)) d0).mpr
    have h : d ≤ 8*((D/4 : Nat) : ℝ) := by dsimp [d]; exact_mod_cast (show D ≤ 8*(D/4) by omega)
    linarith only [h]
  have rD : r^scale ≤ d := by dsimp [r,d]; exact_mod_cast (dyadicDegreeRoot_power_bounds D0 (show 0 < scale by omega)).1
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  have C0 : 0 ≤ C := Nat.cast_nonneg _
  have KLe : K ≤ 4*C*d/r^400 := by
    apply (le_div_iff₀ (pow_pos r0 _)).mpr
    have eq : K = 4*C*r^(scale-400) := by simp only [K,prefixNarrowColorCap,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,C,r]
    rw [eq,mul_assoc (4*C), ← pow_add r (scale-400) 400,show scale-400+400=scale by omega]
    exact mul_le_mul_of_nonneg_left rD (mul_nonneg (by norm_num) C0)
  have MLe : M ≤ 5*L := by
    dsimp [M,L]
    exact_mod_cast prefixNarrowWitness_le_log D0 (by omega : 0 < scale) large
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [Nat.cast_nonneg (α := ℝ) D.log2]
  have W0 : 0 ≤ W := Nat.cast_nonneg _
  have coeff : 16*Real.exp 1*q*K ≤ 3072*C/r^400 := by
    calc
      _ ≤ (16*3*(16/d))*(4*C*d/r^400) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left option_exp_one_le_three (by norm_num)) qLe q0 (by norm_num))
          KLe K0 (mul_nonneg (by norm_num) (div_nonneg (by norm_num) d0.le))
      _ = _ := by field_simp [d0.ne',r0.ne']; ring
  have charge := (prefixNarrowMargin_bounds partition x).2
  change (prefixNarrowMargin partition x : ℝ) ≤ 16*Real.exp 1*q*K*W+8*M+1 at charge
  have upper : (prefixNarrowMargin partition x : ℝ) ≤ (3072*C/r^400)*W+41*L := by
    have h := mul_le_mul_of_nonneg_right coeff W0
    linarith only [charge,h,MLe,L1]
  calc
    _ ≤ ((3072*C/r^400)*W+41*L)/d := div_le_div_of_nonneg_right upper d0.le
    _ = _ := by change ((3072*C/r^400)*W+41*L)/d = (3072*C/r^400)*(W/d)+41*L/d; rw [add_div,mul_div_assoc]

theorem prefixExteriorFraction_ge_on_heavy (old : EdgeColoring G (Fin (D+1))) (J : Nat) (x : Fin n)
    (sparse : x ∈ partition.sparse)
    (heavy : ((denseSparseRestrictions partition old J).heavyBlocks x).Nonempty)
    (D0 : 0 < D) (s20 : 20 ≤ scale) (large : 2^scale ≤ dyadicDegreeRoot D scale) :
    1/(dyadicDegreeRoot D scale : ℝ)^21 ≤ prefixExteriorFraction partition x := by
  let r := dyadicDegreeRoot D scale
  let W := prefixDenseNeighbors partition x
  obtain ⟨b,hb⟩ := heavy
  have outside := (partition.mem_sparse x).mp sparse b
  have attached := (blockRestrictions_isHeavy old partition.blocks partition.sparse
    (denseHeavyThreshold D scale) (denseInitiallyModerateLoss D J) x b).mp hb
  have degree : r^(scale-20) ≤ (neighbors G x ∩ partition.blocks b).card := by
    simpa only [denseHeavyThreshold,exteriorWeight,if_pos outside,r] using attached.le
  have Wlower : r^(scale-20) ≤ W := degree.trans
    (Finset.single_le_sum (fun b _ => Nat.zero_le (neighbors G x ∩ partition.blocks b).card) (Finset.mem_univ b))
  have Dupper : D ≤ r^(scale+1) := by
    calc
      _ ≤ 2^scale*r^scale := (dyadicDegreeRoot_power_bounds D0 (by omega : 0 < scale)).2.le
      _ ≤ r*r^scale := Nat.mul_le_mul_right _ large
      _ = _ := by rw [pow_succ,mul_comm]
  have enough : D ≤ W*r^21 := by
    refine Dupper.trans ?_
    rw [show r^(scale+1) = r^(scale-20)*r^21 by rw [← pow_add,show scale-20+21=scale+1 by omega]]
    exact Nat.mul_le_mul_right _ Wlower
  have dP : (0 : ℝ) < D := by exact_mod_cast D0
  have r0 : (0 : ℝ) < r := by dsimp [r]; exact_mod_cast dyadicDegreeRoot_pos D scale
  change 1/(r : ℝ)^21 ≤ (W : ℝ)/(D : ℝ)
  apply (div_le_div_iff₀ (pow_pos r0 _) dP).mpr
  rw [one_mul]
  exact_mod_cast enough

end

end WeakTotalColoring
