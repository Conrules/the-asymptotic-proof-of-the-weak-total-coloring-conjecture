import WeakTotalColoringMathlib.Theorem18SparseRawCut
import WeakTotalColoringMathlib.ExponentialPowerTails

namespace WeakTotalColoring

open DenseAssignments NarrowCells ColorCut FiniteProbability GraphFinsets VirtualColoring
open scoped Classical BigOperators
noncomputable section

universe u

private theorem rawLoss_exponent_ge (kind : RawLoss) {r W B : ℝ} (r0 : 0 ≤ r) (B0 : 0 < B)
    (count : r/8 ≤ W/B) :
    r/4000 ≤ kind.margin^2*W/(2*B*kind.threshold) := by
  have threshold0 : 0 < kind.threshold := by cases kind <;> norm_num [RawLoss.threshold, RawLoss.meanRate, RawLoss.margin]
  have coeff : (1/500 : ℝ) ≤ kind.margin^2/(2*kind.threshold) := by
    cases kind <;> norm_num [RawLoss.threshold, RawLoss.meanRate, RawLoss.margin]
  calc
    _ = (1/500 : ℝ)*(r/8) := by ring
    _ ≤ (kind.margin^2/(2*kind.threshold))*(W/B) :=
      mul_le_mul coeff count (by positivity) ((by norm_num : (0 : ℝ) ≤ 1/500).trans coeff)
    _ = _ := by field_simp [B0.ne',threshold0.ne']

set_option maxRecDepth 1500 in
/-- The three concrete narrow raw-loss tests satisfy a uniform
inverse-degree-power tail on the actual extended startup law. -/
theorem eventually_prefix_rawLoss_tails (scale tailPower : Nat) (scaleLarge : 6560 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D M : Nat} {G : Graph (Fin n)} {E : Fin n → Type u},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400)
        (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D) (prepared : NarrowPartition partition old regular)
        (bits : Fin n → Bool) (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
        (p : Fin n → ℚ) (p0 : ∀ x, 0 ≤ p x) (p1 : ∀ x, p x ≤ 1)
        (extra : ∀ x, FiniteProbability (E x)),
      Section5CutGood old regular partition.cutTag (prefixMissingCap D) (cutError D) bits →
      (∀ x, (p x : ℝ) ≤ 1/(dyadicDegreeRoot D scale : ℝ)^55) →
      ∀ b, 0 < (prepared.layout partition old regular).need b → ∀ kind,
        (independentTrials (fun x => (narrowTrials bits nonempty timePositive p p0 p1 x).product (extra x))).mass
          (fun ω => rawLossBad old bits (prepared.layout partition old regular) partition.sparse
            (old.missingColor regular) kind b (fun x => (ω x).1)) ≤ 1/(D : ℚ)^tailPower := by
  let C := denseBoundaryConstant scale
  let j := 2*scale*tailPower+1
  let room := max (max 4000 (4*(C+1))) (2*j.factorial*4000^j)
  have s0 : 0 < scale := by omega
  obtain ⟨rCut,rPos,rLarge⟩ := eventually_dyadicDegreeRoot_ge scale room s0
  obtain ⟨pCut,_,pLarge⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000016 4 s0
  let cutoff := max (max rCut pCut) (2^40)
  refine ⟨cutoff,rPos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n D M G E hD partition old regular prepared bits live timePositive p p0 p1 extra cut pBound b active kind
  let L := prepared.layout partition old regular
  let r := dyadicDegreeRoot D scale
  let ρ := (41/20 : ℝ)/(D : ℝ)
  let θ := 1/(r : ℝ)^55
  let H := ⌊(63/500 : ℝ)*(D : ℝ)⌋₊
  let K := prefixNarrowDegreeCap D scale
  let Kmiss := prefixMissingCap D
  let width := denseNarrowWidth D scale
  let missing := old.missingColor regular
  let geo := prepared.geometry
  have Dlarge : 2^40 ≤ D := (le_max_right _ _).trans hD
  have D8 : 8 ≤ D := (by decide : 8 ≤ (2 : Nat)^40).trans Dlarge
  have D0 : 0 < D := by omega
  have d0 : (0 : ℝ) < D := by exact_mod_cast D0
  have rootRoom : room ≤ r := rLarge D ((le_max_left _ _).trans ((le_max_left _ _).trans hD))
  have r4000 : 4000 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans rootRoom)
  have r0 : 0 < r := by omega
  have r2 : 2 ≤ r := by omega
  have rR : (0 : ℝ) < r := by exact_mod_cast r0
  have rR1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have rR4000 : (4000 : ℝ) ≤ r := by exact_mod_cast r4000
  have roomC : 4*(C+1) ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans rootRoom)
  have missRoom : Kmiss ≤ r := pLarge D ((le_max_right _ _).trans ((le_max_left _ _).trans hD))
  have ⟨rD,Dr⟩ := dyadicDegreeRoot_power_bounds D0 s0
  have cuts := sparse_raw_cut_bounds partition old regular bits cut (cutError_le_degree_over_thousand Dlarge)
  have raw (x : Fin n) : 1/((crossingHeads G bits x).length : ℝ) ≤ ρ := by
    have h0 : (0 : ℝ) < (crossingHeads G bits x).length := by exact_mod_cast live x
    have tc : (499/1000 : ℝ)*(D : ℝ) ≤ (crossingHeads G bits x).length := by
      have h := (Rat.cast_le (K := ℝ)).mpr (cuts.1 x)
      push_cast at h
      exact h
    dsimp [ρ]
    apply (div_le_div_iff₀ h0 d0).mpr
    nlinarith only [tc, d0]
  have hCap : (H : ℝ) ≤ (63/500 : ℝ)*(D : ℝ) := Nat.floor_le (by positivity)
  have hRate : (H : ℝ)*ρ ≤ 13/50 := by
    calc
      _ ≤ ((63/500 : ℝ)*(D : ℝ))*ρ := mul_le_mul_of_nonneg_right hCap (by dsimp [ρ]; positivity)
      _ = (63/500 : ℝ)*(41/20 : ℝ) := by dsimp [ρ]; field_simp [d0.ne']
      _ ≤ _ := by norm_num
  have Cplus : C+1 ≤ r := (by omega : C+1 ≤ 4*(C+1)).trans roomC
  have Kroot : K ≤ r^(scale-199) := by
    change C*r^(scale-400)+r^(scale-200) ≤ _
    calc
      _ ≤ C*r^(scale-200)+r^(scale-200) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right r0 (by omega))) le_rfl
      _ = (C+1)*r^(scale-200) := by ring
      _ ≤ r*r^(scale-200) := Nat.mul_le_mul_right _ Cplus
      _ = _ := by rw [mul_comm r,← pow_succ,show scale-200+1=scale-199 by omega]
  have Ksmall : 200*K ≤ D := by
    calc
      _ ≤ r*r^(scale-199) := Nat.mul_le_mul (by omega) Kroot
      _ = r^(scale-199+1) := by rw [pow_succ,mul_comm]
      _ ≤ r^scale := Nat.pow_le_pow_right r0 (by omega)
      _ ≤ _ := rD
  have kRate : (K : ℝ)*ρ ≤ 1/50 := by
    have h : (200 : ℝ)*(K : ℝ) ≤ D := by exact_mod_cast Ksmall
    have q : (K : ℝ) ≤ (D : ℝ)/200 := (le_div_iff₀ (by norm_num)).mpr (by linarith only [h])
    calc
      _ ≤ ((D : ℝ)/200)*ρ := mul_le_mul_of_nonneg_right q (by dsimp [ρ]; positivity)
      _ = (41/20 : ℝ)/200 := by dsimp [ρ]; field_simp [d0.ne']
      _ ≤ _ := by norm_num
  have mRate : (Kmiss : ℝ)*θ ≤ 1/50 := by
    have small : (50 : ℝ)*(Kmiss : ℝ) ≤ (r : ℝ)^55 := by
      calc
        _ ≤ (r : ℝ)*(r : ℝ) := mul_le_mul (by linarith only [rR4000])
          (by exact_mod_cast missRoom) (Nat.cast_nonneg _) rR.le
        _ = (r : ℝ)^2 := (pow_two _).symm
        _ ≤ _ := pow_le_pow_right₀ rR1 (by decide)
    dsimp [θ]
    rw [mul_one_div]
    exact (div_le_div_iff₀ (pow_pos rR _) (by norm_num)).mpr (by simpa only [one_mul,mul_comm] using small)
  have heads (y : Fin n) (hy : y ∈ L.block b) :
      ((crossingHeads G bits y).toFinset ∩ partition.sparse).card ≤ H := by
    apply Nat.le_floor
    have h := (Rat.cast_le (K := ℝ)).mpr (cuts.2 b y hy)
    push_cast at h
    exact h
  have rows (x : Fin n) (hx : x ∈ L.goodRows b) : (neighbors G x ∩ partition.sparse).card ≤ K := by
    refine (Finset.card_le_card (s := neighbors G x ∩ partition.sparse) (t := L.exteriorNeighbors (G := G) b x) ?_).trans
      (geo.exterior b x hx)
    intro y hy
    obtain ⟨adj,sparse⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_sdiff.mpr ⟨adj,(partition.mem_sparse y).mp sparse b⟩
  have neutrals (x : Fin n) (_ : x ∈ L.goodRows b) (c : Fin (D+1)) :
      ((neighbors G x ∩ partition.sparse).filter (fun v => missing v = c)).card ≤ Kmiss :=
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans (geo.missing_count x c)
  have rate := rawLoss_cell_rate old bits L partition.sparse missing live timePositive p p0 p1 kind b (ρ := ρ) (θ := θ)
    (by dsimp [ρ]; positivity) (by dsimp [θ]; positivity) raw pBound heads rows neutrals hRate kRate mRate
  let W := ((L.raw old b).card : ℝ)
  let B := (kind.drawCap L b width : ℝ)
  have Need : (1 : ℝ) ≤ L.need b := by exact_mod_cast (Nat.succ_le_of_lt active)
  have den : (0 : ℝ) < ((D/4 : Nat) : ℝ) := by exact_mod_cast (show 0 < D/4 by omega)
  have density : ((D/4 : Nat) : ℝ) ≤ W := by
    have a := mul_le_mul_of_nonneg_right Need den.le
    have h : (L.need b : ℝ)*((D/4 : Nat) : ℝ) ≤ (3/5 : ℝ)*W := geo.raw_density b active
    have W0 : 0 ≤ W := Nat.cast_nonneg _
    linarith only [a,h,W0]
  have rawNonempty : (L.raw old b).Nonempty := by
    have h : 0 < W := den.trans_le density
    dsimp [W] at h
    exact Finset.card_pos.mp (by exact_mod_cast h)
  have cap : kind.drawCap L b width ≤ r^(scale-1) := by
    unfold RawLoss.drawCap
    apply max_le (Nat.one_le_pow _ _ r0)
    cases kind with
    | head =>
      refine (geo.color_count b).trans ?_
      change 4*C*r^(scale-400) ≤ _
      have bound : 4*C ≤ r := (by omega : 4*C ≤ 4*(C+1)).trans roomC
      exact (Nat.mul_le_mul_right _ bound).trans ((show r*r^(scale-400) = r^(scale-400+1) by
        rw [pow_succ,mul_comm]).le.trans (Nat.pow_le_pow_right r0 (by omega)))
    | color | neutral => exact le_rfl
  have capR : B ≤ (r : ℝ)^(scale-1) := by dsimp [B]; exact_mod_cast cap
  have cap0 : 0 < B := by dsimp [B]; exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left ..)
  have ratio : (r : ℝ)/8 ≤ W/B := by
    apply (le_div_iff₀ cap0).mpr
    have floor : (D : ℝ)/8 ≤ ((D/4 : Nat) : ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      exact_mod_cast (show D ≤ D/4*8 by omega)
    calc
      _ ≤ ((r : ℝ)/8)*(r : ℝ)^(scale-1) := mul_le_mul_of_nonneg_left capR (by positivity)
      _ = ((r : ℝ)^(scale-1)*(r : ℝ))/8 := by ring
      _ = (r : ℝ)^scale/8 := by rw [← pow_succ (r : ℝ) (scale-1),show scale-1+1=scale by omega]
      _ ≤ (D : ℝ)/8 := div_le_div_of_nonneg_right (by exact_mod_cast rD) (by norm_num)
      _ ≤ _ := floor.trans density
  have tail := rawLossBad_mass_le old bits L partition.sparse missing live timePositive p p0 p1 kind b width
    rawNonempty (geo.column_count b) rate
  have exponent := rawLoss_exponent_ge kind rR.le cap0 ratio
  have eSmall : 2*Real.exp (-((r : ℝ)/4000)) ≤ 1/(D : ℝ)^tailPower := by
    apply two_exp_neg_le_inverse_power_of_scale (D := (D : ℝ)) (u := (r : ℝ)) (alpha := 1/4000)
      d0 rR (by norm_num) (2*scale) tailPower
    · exact_mod_cast Dr.le.trans (by
        calc
          _ ≤ r^scale*r^scale := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r2 _)
          _ = r^(2*scale) := by rw [← pow_add,show scale+scale=2*scale by omega])
    · rw [show (1/4000 : ℝ)*(r : ℝ)=(r : ℝ)/4000 by ring]
    · have reaches : 2*j.factorial*4000^j ≤ r := (le_max_right _ _).trans rootRoom
      rw [← show j=2*scale*tailPower+1 by rfl,div_pow,one_pow,div_div_eq_mul_div,div_one]
      exact_mod_cast reaches
  rw [mass_independentTrials_product_fst]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  have mono := Real.exp_le_exp.mpr (neg_le_neg exponent)
  rw [neg_mul,neg_div] at tail
  exact tail.trans (mono.trans (by linarith only [eSmall,Real.exp_nonneg (-((r : ℝ)/4000))]))

end

end WeakTotalColoring
