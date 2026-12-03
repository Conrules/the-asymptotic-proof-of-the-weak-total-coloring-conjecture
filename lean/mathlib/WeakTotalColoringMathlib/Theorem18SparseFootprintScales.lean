import WeakTotalColoringMathlib.Theorem18SparseStartupPlan
import WeakTotalColoringMathlib.SparseStartupFootprintQuantitative
import WeakTotalColoringMathlib.ExponentialPowerTails

namespace WeakTotalColoring

open SparseStartup OptionTable GraphFinsets NarrowCells VirtualColoring FiniteProbability DenseAssignments
open scoped Classical BigOperators
noncomputable section

universe u

set_option maxRecDepth 1200 in
theorem prefixFootprintMean_le {n D scale : Nat} {G : Graph (Fin n)}
    (partition : DenseDecomposition G D scale 400) (D2 : 2 ≤ D) (scaleLarge : 400 ≤ scale)
    (r4 : 4 ≤ dyadicDegreeRoot D scale)
    (boundaryRoom : 16*denseBoundaryConstant scale ≤ dyadicDegreeRoot D scale)
    (sizeRoom : 8*2^scale ≤ dyadicDegreeRoot D scale)
    (missingRoom : prefixMissingCap D ≤ dyadicDegreeRoot D scale) (b : partition.Index) :
    ((sparseBoundary G partition.sparse (partition.blocks b)).card : ℝ)*(4/(D : ℝ)) +
      ((partition.blocks b).card : ℝ)*(prefixMissingCap D : ℝ)*(1/(dyadicDegreeRoot D scale : ℝ)^55) ≤
        (prefixEarlyScoreBudget D scale : ℝ)/2 := by
  let r := (dyadicDegreeRoot D scale : ℝ)
  let d := (D : ℝ)
  let C := (denseBoundaryConstant scale : ℝ)
  let B := ((sparseBoundary G partition.sparse (partition.blocks b)).card : ℝ)
  have rL : 4 ≤ r := by dsimp [r]; exact_mod_cast r4
  have r0 : 0 < r := by linarith only [rL]
  have r1 : 1 ≤ r := by linarith only [rL]
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < D by omega)
  have C0 : 0 ≤ C := Nat.cast_nonneg _
  have rb := dyadicDegreeRoot_power_bounds (show 0 < D by omega) (by omega : 0 < scale)
  have rD : r^scale ≤ d := by dsimp [r,d]; exact_mod_cast rb.1
  have dR : d ≤ (2 : ℝ)^scale*r^scale := by dsimp [r,d]; exact_mod_cast rb.2.le
  have boundary : B ≤ C*r^(2*scale-400) := by
    have branch := (Finset.card_le_card (sparseBoundary_subset_exteriorBoundary G partition.sparse (partition.blocks b)
      (fun x hx => (partition.mem_sparse x).mp hx b))).trans (partition_exteriorBoundary_scaled partition (by omega) scaleLarge b)
    dsimp [B,C,r]
    exact_mod_cast branch
  have ratio : B/d ≤ C*r^(scale-400) := by
    apply (div_le_iff₀ d0).mpr
    refine boundary.trans ?_
    have eq : C*r^(2*scale-400) = (C*r^(scale-400))*r^scale := by
      have exponent : (scale-400)+scale = 2*scale-400 := by omega
      rw [← exponent, pow_add r (scale-400) scale, ← mul_assoc]
    exact eq.le.trans (mul_le_mul_of_nonneg_left rD (mul_nonneg C0 (pow_nonneg r0.le _)))
  have raw : B*(4/d) ≤ r^(scale-3)/4 := by
    have room : 16*C ≤ r := by dsimp [C,r]; exact_mod_cast boundaryRoom
    have cRoom : 4*C ≤ r/4 := by linarith only [room]
    calc
      _ = 4*(B/d) := by ring
      _ ≤ 4*(C*r^(scale-400)) := mul_le_mul_of_nonneg_left ratio (by norm_num)
      _ = (4*C)*r^(scale-400) := by ring
      _ ≤ (r/4)*r^(scale-400) := mul_le_mul_of_nonneg_right cRoom (pow_nonneg r0.le _)
      _ = r^(scale-400+1)/4 := by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ r1 (by omega)) (by norm_num)
  have block : ((partition.blocks b).card : ℝ) ≤ 2*d := by
    dsimp [d]
    exact_mod_cast (partition.blocks_size_linear D2 b).2
  have miss : (prefixMissingCap D : ℝ) ≤ r := by dsimp [r]; exact_mod_cast missingRoom
  have neutral : ((partition.blocks b).card : ℝ)*(prefixMissingCap D : ℝ)*(1/r^55) ≤ r^(scale-3)/4 := by
    have big : 8*(2 : ℝ)^scale ≤ r := by dsimp [r]; exact_mod_cast sizeRoom
    have cRoom : 2*(2 : ℝ)^scale ≤ r/4 := by linarith only [big]
    calc
      _ ≤ (2*d)*r*(1/r^55) := mul_le_mul_of_nonneg_right
        (mul_le_mul block miss (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 2*d/r^54 := by rw [pow_succ r 54]; field_simp [r0.ne']
      _ ≤ (2*((2 : ℝ)^scale*r^scale))/r^54 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left dR (by norm_num)) (pow_nonneg r0.le _)
      _ = (2*(2 : ℝ)^scale)*r^(scale-54) := by
        rw [show r^scale = r^(scale-54)*r^54 by rw [← pow_add,show scale-54+54=scale by omega]]
        field_simp [r0.ne']
      _ ≤ (r/4)*r^(scale-54) := mul_le_mul_of_nonneg_right cRoom (pow_nonneg r0.le _)
      _ = r^(scale-54+1)/4 := by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ r1 (by omega)) (by norm_num)
  unfold prefixEarlyScoreBudget
  push_cast
  change B*(4/d)+((partition.blocks b).card : ℝ)*(prefixMissingCap D : ℝ)*(1/r^55) ≤ r^(scale-3)/2
  linarith only [raw,neutral]

theorem prefixFootprintRate_lb {D scale : Nat} (s : 400 ≤ scale)
    (r4 : 4 ≤ dyadicDegreeRoot D scale) (missingRoom : prefixMissingCap D ≤ dyadicDegreeRoot D scale)
    (score : SparseScore (D+1)) :
    (dyadicDegreeRoot D scale : ℝ) ≤
      (prefixEarlyScoreBudget D scale : ℝ)/(8*(footprintCap score (denseHeavyThreshold D scale) (prefixMissingCap D) : ℝ)) := by
  let r := (dyadicDegreeRoot D scale : ℝ)
  let h := (denseHeavyThreshold D scale : ℝ)
  let k := (prefixMissingCap D : ℝ)
  let B := (footprintCap score (denseHeavyThreshold D scale) (prefixMissingCap D) : ℝ)
  have rL : 4 ≤ r := by dsimp [r]; exact_mod_cast r4
  have r0 : 0 < r := by linarith only [rL]
  have r1 : 1 ≤ r := by linarith only [rL]
  have hEq : h = r^(scale-20) := by dsimp [h,denseHeavyThreshold,r]; push_cast; rfl
  have rh : r ≤ h := by
    rw [hEq]
    simpa only [pow_one] using pow_le_pow_right₀ r1 (show 1 ≤ scale-20 by omega)
  have kheavy : k ≤ h := (show k ≤ r by dsimp [k,r]; exact_mod_cast missingRoom).trans rh
  have hn : 1 ≤ denseHeavyThreshold D scale := by
    have real : (1 : ℝ) ≤ (denseHeavyThreshold D scale : ℝ) := (by linarith only [rL] : 1 ≤ r).trans rh
    exact_mod_cast real
  have kn : prefixMissingCap D ≤ denseHeavyThreshold D scale := by
    dsimp [k,h] at kheavy
    exact_mod_cast kheavy
  have nCap : footprintCap score (denseHeavyThreshold D scale) (prefixMissingCap D) ≤
      2*denseHeavyThreshold D scale := by
    unfold footprintCap
    apply max_le (by omega)
    cases score with
    | incomingHead => change 1 ≤ 2*denseHeavyThreshold D scale; omega
    | missingColor => exact Nat.mul_le_mul_left 2 kn
    | lightColor _ => exact le_rfl
  have cap : B ≤ 2*h := by dsimp [B,h]; exact_mod_cast nCap
  have B0 : 0 < B := by dsimp [B]; exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left ..)
  change r ≤ (prefixEarlyScoreBudget D scale : ℝ)/(8*B)
  apply (le_div_iff₀ (mul_pos (by norm_num) B0)).mpr
  have increase : (16 : ℝ) ≤ r^16 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) rL 2
    have later := pow_le_pow_right₀ r1 (by decide : 2 ≤ 16)
    exact (by norm_num at h ⊢; exact h : (16 : ℝ) ≤ r^2).trans later
  calc
    _ ≤ r*(8*(2*h)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by norm_num)) r0.le
    _ = 16*r^(scale-19) := by rw [hEq,show scale-19=scale-20+1 by omega,pow_succ]; ring
    _ ≤ r^16*r^(scale-19) := mul_le_mul_of_nonneg_right increase (pow_nonneg r0.le _)
    _ = _ := by rw [← pow_add,show 16+(scale-19)=scale-3 by omega]; dsimp [prefixEarlyScoreBudget,r]; push_cast; rfl

set_option maxRecDepth 1000 in
/-- The actual initial sparse footprints have arbitrarily small inverse
degree-power failure at the common replay scale. -/
theorem eventually_prefix_footprint_tails (scale tailPower : Nat) (scaleLarge : 6560 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D M : Nat} {G : Graph (Fin n)} {E : Fin n → Type u},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400)
        (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool) (missing : Fin n → Fin (D+1))
        (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
        (p : Fin n → ℚ) (p0 : ∀ x, 0 ≤ p x) (p1 : ∀ x, p x ≤ 1)
        (extra : ∀ x, FiniteProbability (E x)),
      (∀ x, D ≤ 4*(crossingHeads G bits x).length) →
      (∀ x, (p x : ℝ) ≤ 1/(dyadicDegreeRoot D scale : ℝ)^55) →
      (∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ prefixMissingCap D) →
      ∀ b score,
        (independentTrials (fun x => (narrowTrials bits nonempty timePositive p p0 p1 x).product (extra x))).mass
          (fun ω => footprintBad old bits partition.sparse (partition.blocks b) (prefixLight partition b)
            missing score (prefixEarlyScoreBudget D scale : ℝ) (fun x => (ω x).1)) ≤ 1/(D : ℚ)^tailPower := by
  let C := denseBoundaryConstant scale
  let k := 2*scale*tailPower+1
  let big := max (max 4 (16*C)) (max (8*2^scale) (2*k.factorial))
  have s0 : 0 < scale := by omega
  have s400 : 400 ≤ scale := by omega
  obtain ⟨rCut,rPos,rLarge⟩ := eventually_dyadicDegreeRoot_ge scale big s0
  obtain ⟨pCut,_,pLarge⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000016 4 s0
  let cutoff := max (max rCut pCut) 2
  refine ⟨cutoff,rPos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n D M G E hD partition old bits missing live timePositive p p0 p1 extra cut pBound missingBound b score
  let r := dyadicDegreeRoot D scale
  have D2 : 2 ≤ D := (le_max_right _ _).trans hD
  have D0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have all : big ≤ r := rLarge D ((le_max_left _ _).trans ((le_max_left _ _).trans hD))
  have r4 : 4 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans all)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have r2 : 2 ≤ r := by omega
  have roomC : 16*C ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans all)
  have roomD : 8*2^scale ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans all)
  have roomK : prefixMissingCap D ≤ r := pLarge D ((le_max_right _ _).trans ((le_max_left _ _).trans hD))
  have bound : D ≤ r^(2*scale) := by
    calc
      _ ≤ 2^scale*r^scale := (dyadicDegreeRoot_power_bounds (show 0 < D by omega) s0).2.le
      _ ≤ r^scale*r^scale := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r2 _)
      _ = _ := by rw [← pow_add,show scale+scale=2*scale by omega]
  have expSmall : 2*Real.exp (-(r : ℝ)) ≤ 1/(D : ℝ)^tailPower := by
    apply two_exp_neg_le_inverse_power_of_scale (D := (D : ℝ)) (u := (r : ℝ)) (alpha := 1)
      D0 r0 zero_lt_one (2*scale) tailPower
    · exact_mod_cast bound
    · simp
    · simpa only [one_pow,div_one] using
        (show (2 : ℝ)*(k.factorial : ℝ) ≤ r by
          exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans all) : 2*k.factorial ≤ r))
  have raw (x : Fin n) : 1/((crossingHeads G bits x).length : ℝ) ≤ 4/(D : ℝ) := by
    have ok : (0 : ℝ) < (crossingHeads G bits x).length := by exact_mod_cast live x
    apply (div_le_div_iff₀ ok D0).mpr
    rw [one_mul]
    exact_mod_cast cut x
  have light (x : Fin n) (sparse : x ∈ partition.sparse) (ordinary : prefixLight partition b x) :
      (neighbors G x ∩ partition.blocks b).card ≤ denseHeavyThreshold D scale := by
    have outside := (partition.mem_sparse x).mp sparse b
    simpa only [prefixLight,exteriorWeight,if_pos outside] using ordinary
  have T0 : (0 : ℝ) < prefixEarlyScoreBudget D scale := by unfold prefixEarlyScoreBudget; positivity
  have tail := footprintBad_extended_mass_le old bits partition.sparse (partition.blocks b) missing
    (prefixLight partition b) live timePositive p p0 p1 extra score (denseHeavyThreshold D scale) (prefixMissingCap D)
    (by positivity : (0 : ℝ) ≤ 4/(D : ℝ)) (by positivity : (0 : ℝ) ≤ 1/(r : ℝ)^55) T0 raw pBound light
    missingBound (prefixFootprintMean_le partition D2 s400 r4 roomC roomD roomK b)
  have expOrder := Real.exp_le_exp.mpr (neg_le_neg (prefixFootprintRate_lb s400 r4 roomK score))
  rw [← neg_div] at expOrder
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact tail.trans (expOrder.trans (by linarith only [expSmall,Real.exp_nonneg (-(r : ℝ))]))

end

end WeakTotalColoring
