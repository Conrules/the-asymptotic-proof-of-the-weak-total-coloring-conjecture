import WeakTotalColoringMathlib.OptionWeightedAsymptoticScales

namespace WeakTotalColoring.OptionTable

noncomputable section

def weightedOptionRounds (D : Nat) : Nat := 512*(optionScaleExponent D/2048+1)

def weightedOptionInitialMass (D scale C : Nat) : ℚ :=
  20*((C : ℚ)+1)*(D : ℚ)/(weightedOptionRoot D scale : ℚ)^40

def weightedOptionMassIncrement (D scale C : Nat) : ℚ :=
  weightedOptionInitialMass D scale C / ((D.log2 : ℚ)+1)

def weightedOptionThreshold (D scale C : Nat) (fixedColor : Bool) : ℚ :=
  if fixedColor then ((C : ℚ)+1)*(D : ℚ)/(weightedOptionRoot D scale : ℚ)
  else 200*((D.log2 : ℚ)+1)*weightedOptionInitialMass D scale C

theorem weightedOptionRoot_pos (D scale : Nat) : 0 < weightedOptionRoot D scale :=
  pow_pos (dyadicDegreeRoot_pos _ _) _

theorem weightedOptionRoot_pow_le {D scale : Nat} (hD : 0 < D) (s0 : 0 < scale)
    {j : Nat} (hj : 10*j ≤ scale) :
    weightedOptionRoot D scale^j ≤ D := by
  unfold weightedOptionRoot
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (dyadicDegreeRoot_pos D scale) hj).trans (dyadicDegreeRoot_power_bounds hD s0).1

theorem weightedOptionRoot_le_scale (D scale : Nat) (scaleLarge : 6560 ≤ scale) :
    weightedOptionRoot D scale^41 ≤ 2^optionScaleExponent D := by
  unfold weightedOptionRoot dyadicDegreeRoot optionScaleExponent
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have le := (Nat.mul_le_mul_left (D.log2/scale) scaleLarge).trans (Nat.div_mul_le_self D.log2 scale)
  have five : (D.log2/scale*(10*41))*16 ≤ D.log2 := by simpa only [Nat.mul_assoc] using le
  exact ((Nat.le_div_iff_mul_le (by decide : 0 < (16 : Nat))).mpr five).trans (by omega)

theorem weightedOption_scale_le_root_pow {D scale : Nat} (D0 : 0 < D) (s0 : 0 < scale)
    (large : 4096 ≤ optionScaleExponent D) (rootLarge : 2 ≤ dyadicDegreeRoot D scale) :
    2^optionScaleExponent D ≤ weightedOptionRoot D scale^scale := by
  let r := dyadicDegreeRoot D scale
  have log : optionScaleExponent D ≤ D.log2 := by unfold optionScaleExponent at *; omega
  have toD := (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) log).trans (Nat.log2_self_le D0.ne')
  have up : D ≤ 2^scale*r^scale := (dyadicDegreeRoot_power_bounds D0 s0).2.le
  have r0 : 0 < r := dyadicDegreeRoot_pos _ _
  calc
    _ ≤ D := toD
    _ ≤ 2^scale*r^scale := up
    _ ≤ r^scale*r^scale := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rootLarge _)
    _ = r^(scale+scale) := by rw [pow_add]
    _ ≤ r^(10*scale) := Nat.pow_le_pow_right r0 (by omega)
    _ = _ := by rw [pow_mul]; rfl

theorem weightedOptionRounds_le {D : Nat} (large : 4096 ≤ optionScaleExponent D) :
    weightedOptionRounds D ≤ D.log2+1 := by
  unfold weightedOptionRounds optionScaleExponent at *
  omega

theorem weightedOption_polylog_room {D scale C I k : Nat}
    (room : (10000*(C+I+20))*(D.log2+1)^(k+3) ≤ weightedOptionRoot D scale)
    {a j : Nat} (aBound : a ≤ 10000*(C+I+20)) (jBound : j ≤ k+3) :
    a*(D.log2+1)^j ≤ weightedOptionRoot D scale :=
  (Nat.mul_le_mul aBound (Nat.pow_le_pow_right (by omega) jBound)).trans room

theorem weightedOption_max_mass {D scale C : Nat} (large : 4096 ≤ optionScaleExponent D) {I : Type*} (t : I) :
    weightedMassAllowance (weightedOptionRounds D) (fun _ => weightedOptionInitialMass D scale C)
      (fun _ => weightedOptionMassIncrement D scale C) 0 t ≤ 2*weightedOptionInitialMass D scale C := by
  let L := (D.log2 : ℚ)+1
  let M := weightedOptionInitialMass D scale C
  have l0 : 0 < L := by dsimp [L]; positivity
  have M0 : 0 ≤ M := by unfold M weightedOptionInitialMass; positivity
  have rounds : (weightedOptionRounds D : ℚ) ≤ L := by
    dsimp [L]
    exact_mod_cast weightedOptionRounds_le large
  change M+((weightedOptionRounds D-0 : Nat) : ℚ)*(M/L) ≤ 2*M
  rw [Nat.sub_zero]
  have h := mul_le_mul_of_nonneg_right rounds (div_nonneg M0 l0.le)
  rw [mul_comm L, div_mul_cancel₀ _ l0.ne'] at h
  linarith only [h]

theorem weightedOptionThreshold_inputs {D scale C I k H : Nat} (D0 : 0 < D) (H0 : 0 < H)
    (scaleLarge : 6560 ≤ scale)
    (room : (10000*(C+I+20))*(D.log2+1)^(k+3) ≤ weightedOptionRoot D scale)
    (fixed : Bool)
    (cap : if fixed then H*weightedOptionRoot D scale^2 ≤ (C+1)*D else H ≤ (D.log2+1)^k) :
    H ≤ D ∧
    (2*((H.log2 : ℚ)+1)*(H : ℚ)*((weightedOptionAtomSize D I : ℚ)+1) ≤ weightedOptionThreshold D scale C fixed) ∧
    (48*((H.log2 : ℚ)+1)*(2*weightedOptionInitialMass D scale C) ≤ weightedOptionThreshold D scale C fixed) ∧
    (weightedOptionRoot D scale : ℚ)*(H : ℚ) ≤ weightedOptionThreshold D scale C fixed := by
  let U := (weightedOptionRoot D scale : ℚ)
  let L := (D.log2 : ℚ)+1
  let M := weightedOptionInitialMass D scale C
  let K := (H.log2 : ℚ)+1
  let F := weightedOptionThreshold D scale C fixed
  let X := (weightedOptionAtomSize D I : ℚ)+1
  let d := (D : ℚ)
  let B := (C : ℚ)+1
  have U0 : 0 < U := by dsimp [U]; exact_mod_cast weightedOptionRoot_pos D scale
  have U1 : 1 ≤ U := by dsimp [U]; exact_mod_cast Nat.succ_le_of_lt (weightedOptionRoot_pos D scale)
  have d0 : 0 < d := by dsimp [d]; exact_mod_cast D0
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [Nat.cast_nonneg (α := ℚ) D.log2]
  have B0 : 0 < B := by dsimp [B]; positivity
  have M0 : 0 ≤ M := by unfold M weightedOptionInitialMass; positivity
  have Hle : H ≤ D := by
    cases fixed with
    | false =>
      have Hu : H ≤ weightedOptionRoot D scale :=
        cap.trans (by simpa using weightedOption_polylog_room room (a := 1) (j := k) (by omega) (by omega))
      exact Hu.trans (by simpa only [pow_one] using weightedOptionRoot_pow_le D0 (by omega : 0 < scale) (j := 1) (by omega))
    | true =>
      have grow : C+1 ≤ weightedOptionRoot D scale := by
        simpa only [pow_zero,mul_one] using weightedOption_polylog_room room (a := C+1) (j := 0) (by omega) (by omega)
      have power := Nat.pow_le_pow_right (weightedOptionRoot_pos D scale) (show 1 ≤ 2 by decide)
      have square := grow.trans (by simpa only [pow_one] using power)
      exact Nat.le_of_mul_le_mul_right (cap.trans ((Nat.mul_le_mul_right D square).trans_eq (Nat.mul_comm _ _)))
        (pow_pos (weightedOptionRoot_pos D scale) _)
  have KLe : K ≤ L := by
    have h : H.log2+1 ≤ D.log2+1 := Nat.succ_le_of_lt (Finset.mem_range.mp (coefficientBands_cover D H Hle H0))
    dsimp [K,L]
    exact_mod_cast h
  have Xle : X ≤ ((I : ℚ)+12)*L := by
    unfold X weightedOptionAtomSize
    push_cast
    change ((I : ℚ)+1)*L+10+1 ≤ ((I : ℚ)+12)*L
    linarith only [L1]
  have X0 : 0 ≤ X := by dsimp [X]; positivity
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have Hn : (0 : ℚ) ≤ H := Nat.cast_nonneg _
  have area : 2*K*X ≤ U := by
    have limit : (2*((I : ℚ)+12))*L^2 ≤ U := by
      have nat := weightedOption_polylog_room room (a := 2*(I+12)) (j := 2) (by omega) (by omega)
      dsimp [L,U]
      exact_mod_cast nat
    calc
      _ ≤ 2*L*(((I : ℚ)+12)*L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left KLe (by norm_num)) Xle X0 (by positivity)
      _ = (2*((I : ℚ)+12))*L^2 := by ring
      _ ≤ _ := limit
  have raw : U*(H : ℚ) ≤ F := by
    cases fixed with
    | false =>
      have hu : (H : ℚ) ≤ U := by
        have h : H ≤ weightedOptionRoot D scale :=
          cap.trans (by simpa using weightedOption_polylog_room room (a := 1) (j := k) (by omega) (by omega))
        dsimp [U]
        exact_mod_cast h
      have enough : U^42 ≤ d := by
        dsimp [U,d]
        exact_mod_cast weightedOptionRoot_pow_le D0 (by omega : 0 < scale) (j := 42) (by omega)
      have middle : U^2 ≤ d/U^40 := by
        apply (le_div_iff₀ (pow_pos U0 _)).mpr
        rw [← pow_add]
        exact enough
      have one : 1 ≤ 4000*L*B := by
        have u : 1 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℚ) C]
        have prod := mul_le_mul L1 u (by norm_num : (0 : ℚ) ≤ 1) (by positivity : 0 ≤ L)
        have h : 1 ≤ L*B := by simpa using prod
        nlinarith only [h]
      calc
        _ ≤ U^2 := (mul_le_mul_of_nonneg_left hu U0.le).trans_eq (by ring)
        _ ≤ d/U^40 := middle
        _ ≤ (4000*L*B)*(d/U^40) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ d/U^40)
        _ = F := by dsimp [F,weightedOptionThreshold,M,weightedOptionInitialMass,L,B,d,U]; ring
    | true =>
      have hu : (H : ℚ)*U^2 ≤ B*d := by
        dsimp [U,B,d]
        exact_mod_cast cap
      change U*(H : ℚ) ≤ B*d/U
      apply (le_div_iff₀ U0).mpr
      exact (show (U*(H : ℚ))*U = (H : ℚ)*U^2 by ring).trans_le hu
  refine ⟨Hle,?_,?_,raw⟩
  · exact ((show 2*K*(H : ℚ)*X = (2*K*X)*(H : ℚ) by ring).le.trans
      (mul_le_mul_of_nonneg_right area Hn)).trans raw
  · cases fixed with
    | false =>
      have h0 := mul_le_mul_of_nonneg_right KLe (show 0 ≤ 2*M by positivity)
      change 48*K*(2*M) ≤ 200*L*M
      nlinarith only [h0,mul_nonneg (show 0 ≤ L by linarith only [L1]) M0]
    | true =>
      have power : 1920*B*L ≤ U^39 := by
        have h : 1920*B*L ≤ U := by
          have nat := weightedOption_polylog_room room (a := 1920*(C+1)) (j := 1) (by omega) (by omega)
          dsimp [B,L,U]
          exact_mod_cast (by simpa only [pow_one] using nat :
            (1920*(C+1))*(D.log2+1) ≤ weightedOptionRoot D scale)
        exact h.trans (by simpa only [pow_one] using pow_le_pow_right₀ U1 (by decide : 1 ≤ 39))
      have hK : 48*K*(2*M) ≤ 48*L*(2*M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left KLe (by norm_num)) (by positivity)
      apply hK.trans
      have B1 : 1 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℚ) C]
      change 48*L*(2*(20*B*d/U^40)) ≤ B*d/U
      suffices small : 48*L*(2*(20*B*d/U^40)) ≤ d/U from small.trans
        (div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right B1 d0.le) U0.le)
      rw [show 48*L*(2*(20*B*d/U^40)) = (1920*B*L*d)/U^40 by ring]
      apply (div_le_div_iff₀ (pow_pos U0 _) U0).mpr
      rw [show U^40 = U^39*U by rw [← pow_succ]]
      exact (show (1920*B*L*d)*U = (1920*B*L)*(d*U) by ring).trans_le
        ((mul_le_mul_of_nonneg_right power (mul_nonneg d0.le U0.le)).trans_eq (by ring))

end

end WeakTotalColoring.OptionTable
