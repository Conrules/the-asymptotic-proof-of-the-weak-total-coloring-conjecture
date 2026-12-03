import WeakTotalColoringMathlib.SparseLoadTails
import WeakTotalColoringMathlib.SparseStartupTailScales
import WeakTotalColoringMathlib.Theorem18SparseStartupPlan

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure FiniteProbability VirtualColoring GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (trials : Trials (OptionCoordinate G bits D M P))

def loadExposureWidth (K : Nat) : Nat := 4*(K+2)

set_option maxHeartbeats 900000 in
/-- The geometric cap exceptions for either load are polynomially small. -/
theorem loadStatistic_failure_mass (kind : LoadStatistic n D)
    (regular : G.Regular D) (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D)
    (D4 : 4≤D) (K power : Nat) (small : loadExposureWidth K≤D)
    (logEnough : 4*(power+5)≤D.log2+1)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card≤K)
    (head : ∀ i y, (trials i).mass (headQuery bits (optionRawProjection bits) y i)≤4/(D:Rat))
    (colors : ∀ i c, (trials i).mass (fun w => decide (drawnColor old bits i (optionRawProjection bits i w)=c))≤4/(D:Rat)) :
    let J := virtualExposureCap D (loadExposureWidth K)
    (independentTrials trials).toReal.mass (fun a =>
      ¬ (kind.design old R missing bits).Good old bits (optionRawProjection bits) (D*J) J a) ≤
      1/(D:ℝ)^power := by
  let U := loadExposureWidth K
  let design := kind.design old R missing bits
  have D0 : 0<D := by omega
  have d0 : (0:ℝ)<D := by exact_mod_cast D0
  have U0 : 0<U := by dsimp [U,loadExposureWidth]; omega
  have U2 : 2≤U := by dsimp [U,loadExposureWidth]; omega
  have headsBound := kind.headWidth (old := old) (missing := missing) (bits := bits) augmented
  have colorsBound := kind.colorWidth (old := old) (missing := missing) (bits := bits) regular augmented
  have direct := kind.directWidth (old := old) (bits := bits) regular augmented K cap
  have directDU : design.direct.card≤D*U := direct.trans (by
    calc
      _ = D*(2*(K+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [U,loadExposureWidth]; omega))
  have headDU : design.heads.card≤D*U := headsBound.trans (by
    rw [Nat.mul_comm 2 D]
    exact Nat.mul_le_mul_left _ U2)
  have mult (c : Fin (D+1)) : colorMultiplicity design c≤U :=
    (kind.multiplicity (old := old) (R := R) (bits := bits) K cap c).trans (by dsimp [U,loadExposureWidth]; omega)
  have castRate : ((4/(D:Rat):Rat):ℝ)=4/(D:ℝ) := by push_cast; rfl
  have countMean := design.primary_mass_sum_le old bits (optionRawProjection bits) trials
    (fun i => (regular i).le) (show 0≤(4/(D:Rat)) by positivity) head colors
  have meanReal := (Rat.cast_le (K := ℝ)).mpr countMean
  push_cast [Rat.cast_sum] at meanReal
  have reduce : (D:ℝ)*(4/(D:ℝ))=4 := by field_simp
  rw [reduce] at meanReal
  have budget : ∑ i, ((trials i).mass (design.primaryTest old bits (optionRawProjection bits) i):ℝ) ≤
      ((32*D*U:Nat):ℝ) := by
    have a : (design.direct.card:ℝ)≤(D:ℝ)*U := by exact_mod_cast directDU
    have b : (design.heads.card:ℝ)≤2*(D:ℝ) := by exact_mod_cast headsBound
    have c : (design.colors.card:ℝ)≤4*(D:ℝ) := by exact_mod_cast colorsBound
    have d : 1≤(U:ℝ) := by exact_mod_cast (show 1≤U by omega)
    have w := mul_le_mul_of_nonneg_left d d0.le
    push_cast
    linarith only [meanReal,a,b,c,w]
  have each (i : Fin n) (q : ProposalKey n D) :
      (trials i).toReal.mass (coordinateKey old bits (optionRawProjection bits) i q)≤4/(D:ℝ) := by
    rw [← castRate]
    cases q with
    | inl c =>
      have h := (Rat.cast_le (K := ℝ)).mpr (colors i c)
      rw [← mass_toReal] at h
      change (trials i).toReal.mass (fun a => drawnColor old bits i (optionRawProjection bits i a)=c)≤_
      simpa only [decide_eq_true_eq] using h
    | inr y =>
      have h := (Rat.cast_le (K := ℝ)).mpr (head i y)
      rw [← mass_toReal] at h
      change (trials i).toReal.mass (fun a => drawnHead bits i (optionRawProjection bits i a)=y)≤_
      simpa only [headQuery,decide_eq_true_eq] using h
  have exc := goodVirtualExposure_failure_mass old bits (optionRawProjection bits) design trials regular D0 U
    (power+5) U0 logEnough directDU headDU mult budget each
  have cnt := testedProposalKeys_card_le design regular
  have peak : design.direct.card+D*(design.heads.card+design.colors.card)≤7*D^2 := by
    have H : design.heads.card+design.colors.card≤6*D :=
      (Nat.add_le_add headsBound colorsBound).trans_eq (by ring)
    calc
      _ ≤ D*D+D*(6*D) := Nat.add_le_add (directDU.trans (Nat.mul_le_mul_left _ small)) (Nat.mul_le_mul_left _ H)
      _ = _ := by ring
  have keyBound : (testedProposalKeys (G := G) design).card+1≤D^5 := by
    have dp : D≤D^3 := by
      simpa using (Nat.pow_le_pow_right D0 (show (1:Nat)≤3 by decide))
    have d2 : 2*D≤D*D := Nat.mul_le_mul_right D (by omega)
    have d3 : D*D≤D^3 := by
      rw [pow_succ,pow_two]; exact Nat.le_mul_of_pos_right _ D0
    have lower : D+2≤D^3 := (show D+2≤2*D by omega).trans (d2.trans d3)
    calc
      _ ≤ D+1+D*(7*D^2)+1 := Nat.add_le_add_right (cnt.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ peak) _)) _
      _ = D+2+7*D^3 := by ring
      _ ≤ 8*D^3 := by omega
      _ ≤ D^5 := by
        rw [show D^5=D^2*D^3 by rw [← pow_add]]
        exact Nat.mul_le_mul_right _ ((by decide : 8≤4^2).trans (Nat.pow_le_pow_left D4 2))
  refine exc.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr keyBound) (by positivity)).trans_eq ?_)
  rw [pow_add,Nat.cast_pow]
  field_simp

theorem loadExposureWidth_degreeRoot (scale : Nat) (scale0 : 0<scale) :
    ∃ D₀ : Nat, 0<D₀ ∧ ∀ D≥D₀,
      let K := prefixMissingCap D
      let U := loadExposureWidth K
      let J := virtualExposureCap D U
      let r := dyadicDegreeRoot D scale
      K+1≤r ∧ U≤r ∧ J≤r := by
  obtain ⟨D₀,pos,large⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 3072004608 6 scale0
  refine ⟨D₀,pos,fun D hD => ?_⟩
  let ell := D.log2+1
  let K := prefixMissingCap D
  let U := loadExposureWidth K
  let J := virtualExposureCap D U
  let r := dyadicDegreeRoot D scale
  change K+1≤r ∧ U≤r ∧ J≤r
  have h : 3072004608*ell^6≤r := large D hD
  have e1 : 1≤ell := by dsimp [ell]; omega
  have e2 : 1≤ell^2 := Nat.one_le_pow _ _ (by omega)
  have e4 : 1≤ell^4 := Nat.one_le_pow _ _ (by omega)
  have Uab : U≤48000072*ell^4 := by
    unfold U loadExposureWidth K prefixMissingCap ColorCut.cutMissingCap
    change 4*(12000016*ell^4+2)≤_
    omega
  have Jbound : J≤3072004608*ell^6 := by
    change 32*U*(1+ell^2)≤_
    calc
      _ ≤ (32*(48000072*ell^4))*(2*ell^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ Uab) (by omega)
      _ = _ := by ring
  have uj : U≤J := by
    change U≤32*U*(1+ell^2)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<32)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨(show K+1≤U by dsimp [U,loadExposureWidth]; omega).trans (uj.trans (Jbound.trans h)),
    uj.trans (Jbound.trans h),Jbound.trans h⟩

set_option maxHeartbeats 1000000 in
/-- The row and conflict load upper sums have the concrete initial-test
deviation bound at the common degree cutoff. -/
theorem eventually_loadStatistic_abs_tail (scale : Nat) (largeScale : 1110≤scale) :
    ∃ D₀ : Nat, 0<D₀ ∧ ∀ {n D M P : Nat} {G : Graph (Fin n)} {B : Type u}, D₀≤D →
      ∀ (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D) (missing : Fin n → Fin (D+1))
        (bits : Fin n → Bool) (trials : Trials (OptionCoordinate G bits D M P))
        (kind : LoadStatistic n D) (quota : Fin n → Nat),
      G.Regular D → (∀ x, (R.sourceGraph G).degree x≤2*D) →
      (∀ x, (R.artificialNeighbors (G := G) x).card≤D) →
      (∀ x ∈ R.sparse, D≤10*quota x) →
      (∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card≤prefixMissingCap D) →
      (∀ i y, (trials i).mass (headQuery bits (optionRawProjection bits) y i)≤4/(D:Rat)) →
      (∀ i c, (trials i).mass (fun w => decide (drawnColor old bits i (optionRawProjection bits i w)=c))≤4/(D:Rat)) →
      let Q := independentTrials trials
      let X := kind.value old R missing bits quota
      let z : ℝ := (dyadicDegreeRoot D scale:ℝ)^(scale-550)
      Q.toReal.mass (fun a => 2*z≤|(X a:ℝ)-(Q.expectation X:ℝ)|)≤1/(D:ℝ)^50 := by
  have scale0 : 0<scale := by omega
  obtain ⟨aCut,aPos,arith⟩ := eventually_startup_tail_arithmetic scale largeScale
  obtain ⟨wCut,_,wide⟩ := loadExposureWidth_degreeRoot scale scale0
  refine ⟨max aCut (max wCut (2^500)),aPos.trans_le (le_max_left _ _),?_⟩
  intro n D M P G B hD old R missing bits trials kind quota regular aug added quotaLower cap head colors
  have hA : aCut≤D := (le_max_left _ _).trans hD
  have hW : wCut≤D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hLog : 2^500≤D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  have D4 : 4≤D := (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 2≤500)).trans hLog
  have D0 : 0<D := by omega
  have dr : (0:ℝ)<D := by exact_mod_cast D0
  have dk : 500≤D.log2 := (Nat.le_log2 D0.ne').mpr hLog
  let K := prefixMissingCap D
  let U := loadExposureWidth K
  let J := virtualExposureCap D U
  let r := dyadicDegreeRoot D scale
  let z : ℝ := (r:ℝ)^(scale-550)
  let t : ℝ := 1/(D:ℝ)^55
  let design := kind.design old R missing bits
  let Q := independentTrials trials
  let θ := Q.toReal.mass (fun a => ¬design.Good old bits (optionRawProjection bits) (D*J) J a)
  let L : ℝ := ((30*loadChangeCount K J:Nat):ℝ)
  let budget : ℝ := 1000*D*r
  have r1 : 1≤r := Nat.succ_le_of_lt (dyadicDegreeRoot_pos _ _)
  have rr : (1:ℝ)≤r := by exact_mod_cast r1
  have kGrow : K+1≤r := (wide D hW).1
  have uGrow : U≤r := (wide D hW).2.1
  have jGrow : J≤r := (wide D hW).2.2
  have rootDegree : r≤D := by
    have b := (dyadicDegreeRoot_power_bounds D0 scale0).1
    change r^scale≤D at b
    exact (show r≤r^scale by simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0<r by omega) (show 1≤scale by omega))).trans b
  have θsmall : θ≤1/(D:ℝ)^120 :=
    loadStatistic_failure_mass old R missing bits trials kind regular aug D4 K 120 (uGrow.trans rootDegree)
      (by omega) cap head colors
  have θ0 : 0≤θ := Q.toReal.mass_nonneg _
  have Lpos : 0<L := by
    dsimp only [L]
    exact_mod_cast (show 0<30*loadChangeCount K J by unfold loadChangeCount; positivity)
  have κr : (K:ℝ)+1≤r := by exact_mod_cast kGrow
  have jr : (J:ℝ)≤r := by exact_mod_cast jGrow
  have Lbound : L≤10000*(r:ℝ)^2 := by
    have left : 4*((K:ℝ)+1)+1≤5*(r:ℝ) := by linarith only [κr,rr]
    have right : 1+8*(J:ℝ)≤9*(r:ℝ) := by linarith only [jr,rr]
    have p := mul_le_mul left right
      (add_nonneg (by norm_num : (0:ℝ)≤1) (mul_nonneg (by norm_num : (0:ℝ)≤8) (Nat.cast_nonneg J)))
      (mul_nonneg (by norm_num : (0:ℝ)≤5) (Nat.cast_nonneg r))
    have rsq := mul_le_mul_of_nonneg_right rr (Nat.cast_nonneg (α := ℝ) r)
    dsimp only [L,loadChangeCount]
    push_cast
    nlinarith only [p,κr,rsq]
  have budgetPos : 0<budget := by unfold budget; positivity
  have budgetFit : (8:ℝ)*(2*D*((K:ℝ)+1)+(8*D+(D:ℝ)*J*2)*((D:ℝ)*((4/(D:Rat):Rat):ℝ)))≤budget := by
    have castRate : ((4/(D:Rat):Rat):ℝ)=4/(D:ℝ) := by push_cast; rfl
    have reduce : (D:ℝ)*(4/(D:ℝ))=4 := by field_simp
    rw [castRate,reduce]
    have m₁ := mul_le_mul_of_nonneg_left κr (show 0≤(D:ℝ) by positivity)
    have m₂ := mul_le_mul_of_nonneg_left jr (show 0≤(D:ℝ) by positivity)
    have m₃ := mul_le_mul_of_nonneg_left rr (show 0≤(D:ℝ) by positivity)
    dsimp only [budget]
    nlinarith only [m₁,m₂,m₃,show 0≤(D:ℝ)*(r:ℝ) by positivity]
  obtain ⟨z0,t0,numerics⟩ := arith D hA
  have adjusted := numerics L budget (60*D) θ Lpos Lbound budgetPos le_rfl (by positivity) le_rfl θ0 θsmall
  have bound := loadStatistic_abs_tail old R missing bits trials kind quota D0 regular aug added K J quotaLower cap
    (by positivity : 0≤(4/(D:Rat))) head colors budget z t budgetPos z0 t0 budgetFit
  refine (Q.toReal.mass_mono_of_event_imp ?_).trans (bound.trans adjusted.2)
  intro a ha
  exact adjusted.1.trans ha

end
end WeakTotalColoring.SparseStartup
