import WeakTotalColoringMathlib.Section5AuxiliaryAveraging
import WeakTotalColoringMathlib.SparseStartupRootRates
import WeakTotalColoringMathlib.AuxiliaryDenseNeighbors

namespace WeakTotalColoring.ColorCut

open scoped Classical
open VirtualAuxiliary GraphFinsets DenseAssignments

noncomputable section

/-- Both errors in the homogeneous auxiliary comparison can be made
smaller than a prescribed power of the dyadic degree root. -/
theorem eventually_auxiliary_comparison_error_le_rootRate (scale C a : Nat) (room : 4*(a+1) ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      auxiliaryTolerance D + (8 + 3*(cutMissingCap C D : ℝ))/(D : ℝ) ≤
        rootRate (dyadicDegreeRoot D scale) a := by
  have s0 : 0 < scale := by omega
  obtain ⟨capCutoff, cap0, cap⟩ := eventually_log2_power_le_dyadicDegreeRoot scale C 4 s0
  obtain ⟨rootCutoff, _, root⟩ := eventually_dyadicDegreeRoot_ge scale 15 s0
  refine ⟨max capCutoff rootCutoff, cap0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D big
  let r := dyadicDegreeRoot D scale
  have d0 : 0 < D := cap0.trans_le ((Nat.le_max_left _ _).trans big)
  have dr : (0 : ℝ) < D := by exact_mod_cast d0
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have rr : (0 : ℝ) < r := by exact_mod_cast r0
  have r15 : (15 : ℝ) ≤ r := by exact_mod_cast root D ((Nat.le_max_right _ _).trans big)
  have capR : (cutMissingCap C D : ℝ) ≤ r := by
    exact_mod_cast cap D ((Nat.le_max_left _ _).trans big)
  have power := (dyadicDegreeRoot_power_bounds d0 s0).1
  have ratio : (r : ℝ)/(D : ℝ) ≤ rootRate r (a+1) := by
    unfold rootRate
    apply (div_le_div_iff₀ dr (pow_pos rr _)).mpr
    rw [one_mul, ← pow_succ']
    exact_mod_cast (Nat.pow_le_pow_right r0 (by omega : a+1+1≤scale)).trans power
  have first : auxiliaryTolerance D ≤ 4*rootRate r (a+1) := by
    unfold auxiliaryTolerance
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (cutError_normalized_le_rootRate d0 s0 room) (by norm_num)
  have second : (8 + 3*(cutMissingCap C D : ℝ))/(D : ℝ) ≤ 11*rootRate r (a+1) := by
    calc
      _ ≤ (11*(r : ℝ))/(D : ℝ) := div_le_div_of_nonneg_right (by linarith only [capR,r15]) dr.le
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ratio (by norm_num)
  calc
    _ ≤ 15 * rootRate r (a+1) := by linarith only [first,second]
    _ ≤ _ := rootRate_coefficient r0 r15 (by omega)

variable {n D : Nat} {G : Graph (Fin n)}

/-- A perturbation bounded by a sufficiently high negative power of the
dyadic root preserves a fixed fraction of the sparse auxiliary margin. -/
theorem eventually_sparse_auxiliary_margin_stable (scale a : Nat) (fit : 401 ≤ scale) (room : 400 < a) :
    ∃ cutoff : Nat, 16 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n : Nat} {G : Graph (Fin n)} (partition : DenseDecomposition G D scale 400) (regular : G.Regular D)
        (m : 0 < virtualProposalClock D) (degree : 2 ≤ D) (x : Fin n) (sparse : x ∈ partition.sparse)
        (value : ℝ),
        let r := dyadicDegreeRoot D scale
        let p := inverseDegreeMark D
        let baseline := (auxLaw n p (by unfold p inverseDegreeMark; positivity)
          (le_trans (inverseDegreeMark_half degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
        |value - baseline| ≤ rootRate r a →
        1-VirtualColoring.retentionLimit+(Real.exp (-8)/512)*
          (rootRate r 400+((neighbors G x \ partition.sparse).card:ℝ)/(D:ℝ)) ≤ value := by
  obtain ⟨occCutoff, _, occ⟩ := eventually_auxiliary_sparse_occupancy scale fit
  obtain ⟨B,Blarge⟩ := exists_nat_ge (512 / Real.exp (-8))
  obtain ⟨rCutoff, _, roots⟩ := eventually_dyadicDegreeRoot_ge scale B (by omega)
  refine ⟨max 16 (max occCutoff rCutoff), Nat.le_max_left _ _, ?_⟩
  intro D large n G partition regular m degree x sparse value
  dsimp only
  intro fluctuation
  let r := dyadicDegreeRoot D scale
  have r0 : 0 < r := dyadicDegreeRoot_pos _ _
  have Bbound : B ≤ r := roots D ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans large))
  have rbound : 512 / Real.exp (-8) ≤ (r:ℝ) := Blarge.trans (by exact_mod_cast Bbound)
  have collapse := rootRate_coefficient r0 rbound room
  have marginCorrection : rootRate r a ≤ (Real.exp (-8)/512)*rootRate r 400 := by
    have e0 : (0 : ℝ) < Real.exp (-8)/512 := by positivity
    rw [mul_comm]
    apply (div_le_iff₀ e0).mp
    calc
      _ = (512 / Real.exp (-8))*rootRate r a := by field_simp
      _ ≤ _ := collapse
  have margin := occ D ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans large)) partition regular m
    (by positivity) (by
      exact le_trans (inverseDegreeMark_half degree) (by norm_num)) x sparse
  let W : ℝ := ((neighbors G x \ partition.sparse).card:ℝ)/(D:ℝ)
  let aux := (auxLaw n (inverseDegreeMark D) (by unfold inverseDegreeMark; positivity)
    (le_trans (inverseDegreeMark_half degree) (by norm_num)) m).mass (auxiliaryEmpty G x)
  change 1-VirtualColoring.retentionLimit+(Real.exp (-8)/256)*(rootRate r 400+W) ≤ aux at margin
  change |value - aux| ≤ rootRate r a at fluctuation
  change 1-VirtualColoring.retentionLimit+(Real.exp (-8)/512)*(rootRate r 400+W) ≤ value
  have extra : (Real.exp (-8)/512)*rootRate r 400 ≤ (Real.exp (-8)/512)*(rootRate r 400+W) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold W; positivity)) (by positivity)
  linarith only [margin, (abs_le.mp fluctuation).1, marginCorrection, extra]

end

end WeakTotalColoring.ColorCut
