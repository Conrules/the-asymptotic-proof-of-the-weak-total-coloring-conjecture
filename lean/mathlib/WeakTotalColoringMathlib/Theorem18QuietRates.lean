import WeakTotalColoringMathlib.VirtualQuietAuxiliaryRates
import WeakTotalColoringMathlib.Theorem18AuxiliaryComparison

namespace WeakTotalColoring

noncomputable section
open scoped Classical
open ColorCut DenseAssignments VirtualColoring VirtualAuxiliary

private theorem balanced_cut_ratio_le_rootRate {D scale a : ℕ} (d0 : 0 < D) (scalePos : 0 < scale)
    (room : 4*a ≤ scale) {E : ℝ} (e0 : 0 ≤ E) (fourth : E^4 ≤ 256*(D:ℝ)^3) :
    E/(D:ℝ) ≤ 4*rootRate (dyadicDegreeRoot D scale) a := by
  let r := dyadicDegreeRoot D scale
  have d : 0 < (D:ℝ) := by exact_mod_cast d0
  have rr : 0 < (r:ℝ) := by exact_mod_cast dyadicDegreeRoot_pos D scale
  have scaleP : (r:ℝ)^(4*a) ≤ D := by
    exact_mod_cast (Nat.pow_le_pow_right (dyadicDegreeRoot_pos D scale) room).trans
      ((dyadicDegreeRoot_power_bounds d0 scalePos).1)
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg (by norm_num) (rootRate_nonneg _ _))
  calc
    (E/(D:ℝ))^4 = E^4/(D:ℝ)^4 := div_pow _ _ _
    _ ≤ (256*(D:ℝ)^3)/(D:ℝ)^4 := div_le_div_of_nonneg_right fourth (by positivity)
    _ = 256/(D:ℝ) := by field_simp [d.ne']
    _ ≤ 256/(r:ℝ)^(4*a) := div_le_div_of_nonneg_left (by norm_num) (by positivity) scaleP
    _ = (4*rootRate r a)^4 := by
      unfold rootRate
      rw [Nat.mul_comm 4 a,pow_mul,mul_pow,div_pow]
      norm_num [div_eq_mul_inv]

/-- Under the canonical balanced partition cut and clock, all virtual
color-absence marginal errors are below the startup row-error budget. -/
theorem eventually_prefix_colorQuiet_error (scale : ℕ) (room : 2208 ≤ scale) :
    ∃ cutoff : ℕ, 16 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n : ℕ} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400}
        {regular : G.Regular D} {m : 0 < virtualProposalClock D} {ε : Rat} {light : ℕ}
        (initial : BalancedPartitionCut partition regular m ε light)
        (live : ∀ x, 0 < (crossingHeads G initial.bits x).length) (x : Fin n) (c : Fin (D+1)),
      |(proposalLaw initial.bits live m).mass (neighborColorQuiet initial.coloring initial.bits x c)-
        prefixAuxiliaryOccupancy (D := D) G x| ≤ rootRate (dyadicDegreeRoot D scale) 550 := by
  have scalePos : 0 < scale := by omega
  obtain ⟨avgCut,_,average⟩ := eventually_prefix_auxiliary_cut_comparison scale 551 room
  obtain ⟨rootCut,_,roots⟩ := eventually_dyadicDegreeRoot_ge scale 2537 scalePos
  let bottom := 256*4^4
  let cutoff := max bottom (max avgCut rootCut)
  have cutoff16 : 16 ≤ cutoff := (by decide : 16 ≤ bottom).trans (Nat.le_max_left _ _)
  refine ⟨cutoff,cutoff16,?_⟩
  intro D large n G partition regular m ε light initial live x c
  have dNat : 0 < D := by have h := cutoff16.trans large; omega
  have d : 0 < (D:ℝ) := by exact_mod_cast dNat
  let r := dyadicDegreeRoot D scale
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have enough : (2537:ℝ) ≤ r := by exact_mod_cast roots D ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans large))
  let E : ℝ := (cutError D:ℝ)+(cutMissingCap 12000016 D:ℝ)/2
  have e0 : 0 ≤ E := by unfold E cutError; push_cast; positivity
  have balance : CutBalance initial.coloring initial.bits E :=
    cutBalance_of_section5CutGood initial.coloring initial.bits partition.cutTag regular initial.cut
  have fourth : E^4 ≤ 256*(D:ℝ)^3 := by
    have h := (Rat.cast_le (K := ℝ)).mpr initial.cutoff
    push_cast at h
    exact h
  have slack : E ≤ (D:ℝ)/4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    refine fourth.trans ?_
    have largeD : (256*4^4:ℝ) ≤ D := by
      exact_mod_cast (show bottom ≤ D from (Nat.le_max_left _ _).trans large)
    calc
      _ = ((256*4^4:ℝ)*(D:ℝ)^3)/4^4 := by ring
      _ ≤ ((D:ℝ)*(D:ℝ)^3)/4^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right largeD (by positivity)) (by positivity)
      _ = _ := by ring
  let M := virtualProposalClock D
  have clockLower : D^3 ≤ M := by
    unfold M virtualProposalClock
    exact (Nat.pow_le_pow_right dNat (by decide : 3 ≤ 4)).trans (Nat.le_add_right _ _)
  have Mlower : (D:ℝ)^3 ≤ (M:ℝ) := by exact_mod_cast clockLower
  have grid : (32+(D:ℝ)^2)/(M:ℝ) ≤ 33/(D:ℝ) := by
    have d1 : (1:ℝ) ≤ D := by exact_mod_cast (Nat.succ_le_of_lt dNat)
    have cube : 0 < (D:ℝ)^3 := by positivity
    calc
      _ ≤ (32+(D:ℝ)^2)/(D:ℝ)^3 := div_le_div_of_nonneg_left (by positivity) cube Mlower
      _ ≤ (33*(D:ℝ)^2)/(D:ℝ)^3 := by
        apply div_le_div_of_nonneg_right _ cube.le
        nlinarith only [one_le_pow₀ d1 (n := 2)]
      _ = _ := by field_simp [d.ne']
  have inv : 1/(D:ℝ) ≤ rootRate r 552 :=
    inverse_degree_le_rootRate r0 ((dyadicDegreeRoot_power_bounds dNat scalePos).1) (by omega)
  have err : E/(D:ℝ) ≤ 4*rootRate r 552 := balanced_cut_ratio_le_rootRate dNat scalePos room e0 fourth
  let f := ColorCut.auxiliaryComparison initial.coloring m initial.degree x c initial.bits
  let p := prefixAuxiliaryOccupancy (D := D) G x
  have raw : |(proposalLaw initial.bits live m).mass (neighborColorQuiet initial.coloring initial.bits x c)-f| ≤
      rootRate r 551 := by
    refine (rawQuiet_auxiliaryCut_error initial.coloring initial.bits live m regular balance
      (cutoff16.trans large) e0 slack x c).trans ?_
    calc
      _ ≤ 2537*rootRate r 552 := by
        change 120*E/D+2024/(D:ℝ)+(32+(D:ℝ)^2)/(M:ℝ) ≤ _
        calc
          _ ≤ 120*E/D+2024/(D:ℝ)+33/(D:ℝ) := add_le_add le_rfl grid
          _ = 120*(E/D)+2057*(1/(D:ℝ)) := by ring
          _ ≤ 120*(4*rootRate r 552)+2057*rootRate r 552 :=
            add_le_add (mul_le_mul_of_nonneg_left err (by norm_num)) (mul_le_mul_of_nonneg_left inv (by norm_num))
          _ = _ := by ring
      _ ≤ _ := rootRate_coefficient r0 enough (by decide : 551 < 552)
  have avg : |f-p| ≤ rootRate r 551 := average D ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans large))
    initial x c
  exact (abs_sub_le _ f p).trans ((add_le_add raw avg).trans
    (by rw [← two_mul]; exact rootRate_coefficient r0 (by linarith only [enough] : (2:ℝ) ≤ r) (by decide)))

end
end WeakTotalColoring
