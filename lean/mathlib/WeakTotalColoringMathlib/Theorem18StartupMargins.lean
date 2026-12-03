import WeakTotalColoringMathlib.Theorem18StartupGeometry
import WeakTotalColoringMathlib.SparseStartupQuotaScales

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets
open scoped Classical BigOperators
noncomputable section

def prefixJointError (D scale : Nat) : ℝ := rootRate (dyadicDegreeRoot D scale) 540

variable {n D scale : Nat} {G : Graph (Fin n)} (partition : DenseDecomposition G D scale 400)
variable (old : EdgeColoring G (Fin (D+1))) (J : Nat)

structure PrefixStartupMargins : Prop where
  deficitNonneg : 0≤prefixLoadDeficit D scale
  deficitLeOne : prefixLoadDeficit D scale≤1
  slackRoom : ((prefixStartupSlack D scale 500:Rat):ℝ)≤prefixLoadDeficit D scale/2
  deviationRoom : 2*(dyadicDegreeRoot D scale:ℝ)^(scale-550)≤(D:ℝ)*prefixLoadDeficit D scale/4
  cutRoom : 4*(((2*(ColorCut.cutError D:Rat)+prefixMissingCap D:Rat):ℝ)/(D:ℝ))≤prefixLoadDeficit D scale
  targetLeFailure : (prefixNeutralTarget D scale:ℝ)≤prefixFailureLimit
  quotaLower : ∀ x ∈ partition.sparse, D≤10*prefixStartupQuota partition old J x
  quotaUpper : ∀ x ∈ partition.sparse, 2*(prefixStartupQuota partition old J x:ℝ)/(D:ℝ)≤2
  nonheavyQuotaBase : ∀ x ∈ partition.sparse,
    0≤(D:ℝ)/2*(prefixFailureLimit*(prefixAuxiliaryOccupancy (D := D) G x-(prefixNeutralTarget D scale:ℝ))-
      2*((prefixNarrowMargin partition x:ℝ)/(D:ℝ))-prefixRowError D scale)
  lossBudget : ∀ x ∈ partition.sparse,
    2*((prefixNarrowMargin partition x:ℝ)/(D:ℝ))+prefixRowError D scale+2/(D:ℝ)+prefixJointError D scale≤
      (prefixNeutralTarget D scale:ℝ)*(prefixAuxiliaryOccupancy (D := D) G x-prefixFailureLimit)/2
  headBudget : prefixJointError D scale≤prefixFailureLimit*(prefixNeutralTarget D scale:ℝ)/2
  colorBudget : ∀ x ∈ partition.sparse, (denseSparseRestrictions partition old J).heavyBlocks x≠∅ →
    (prefixExtraRate D scale:ℝ)+prefixJointError D scale≤
      prefixFailureLimit*(prefixAuxiliaryOccupancy (D := D) G x-prefixFailureLimit)/2
  gapOrdinary : ∀ x ∈ partition.sparse, prefixLoadDeficit D scale≤
    (prefixNeutralTarget D scale:ℝ)*(prefixAuxiliaryOccupancy (D := D) G x-prefixFailureLimit)/4
  gapHeavyHead : prefixLoadDeficit D scale≤prefixFailureLimit*(prefixNeutralTarget D scale:ℝ)/4
  gapHeavyColor : ∀ x ∈ partition.sparse, prefixLoadDeficit D scale≤
    prefixFailureLimit*(prefixAuxiliaryOccupancy (D := D) G x-prefixFailureLimit)/4
  rareTarget : ∀ x ∈ partition.sparse, (denseSparseRestrictions partition old J).heavyBlocks x≠∅ →
    (prefixNeutralTarget D scale:ℝ)≤prefixExteriorFraction partition x/50
  extraScale : ∀ x ∈ partition.sparse, (denseSparseRestrictions partition old J).heavyBlocks x≠∅ →
    50*((prefixNeutralTarget D scale:ℝ)+prefixDropBudget D scale+(prefixNarrowMargin partition x:ℝ)/(D:ℝ))≤
      (prefixExtraRate D scale:ℝ)*prefixExteriorFraction partition x

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1250000 in
theorem prefix_startup_margins (geo : PrefixStartupGeometry partition old J) (Dpos : 0<D)
    (sLarge : 6560≤scale) (rBig : 400≤dyadicDegreeRoot D scale) :
    PrefixStartupMargins partition old J := by
  let r := dyadicDegreeRoot D scale
  let F := prefixFailureLimit
  let τ := rootRate r 60
  let δ := rootRate r 480
  let extraRate := rootRate r 30
  let u := rootRate r 530
  let e := rootRate r 330
  let η := rootRate r 540
  let p (x : Fin n) := prefixAuxiliaryOccupancy (D := D) G x
  let W (x : Fin n) := prefixExteriorFraction partition x
  let ℓ (x : Fin n) := (prefixNarrowMargin partition x:ℝ)/(D:ℝ)
  have r0 : 0<r := dyadicDegreeRoot_pos _ _
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr r0
  have rBigR : (400:ℝ)≤r := by exact_mod_cast rBig
  have d0 : (0:ℝ)<D := Nat.cast_pos.mpr Dpos
  have regrowth : r^scale≤D := (dyadicDegreeRoot_power_bounds Dpos (by omega)).1
  have rate {a b : Nat} (h : a≤b) : rootRate r b≤rootRate r a := rootRate_antitone r0 h
  have rate0 (a : Nat) : 0≤rootRate r a := rootRate_nonneg r a
  have unit : rootRate r 0=1 := by simp [rootRate]
  have coeff {a b : Nat} (c : ℝ) (hc : c≤400) (hab : a<b) : c*rootRate r b≤rootRate r a :=
    rootRate_coefficient r0 (hc.trans rBigR) hab
  have inv : 1/(D:ℝ)≤rootRate r 602 := inverse_degree_le_rootRate r0 regrowth (by omega)
  have invAt {a : Nat} (ha : a≤602) : 1/(D:ℝ)≤rootRate r a := inv.trans (rate ha)
  have tCast : (prefixNeutralTarget D scale:ℝ)=τ := by unfold prefixNeutralTarget τ rootRate; push_cast; rfl
  have extraCast : (prefixExtraRate D scale:ℝ)=extraRate := by unfold prefixExtraRate extraRate rootRate; push_cast; rfl
  have sCast : (prefixStartupSlack D scale 500:ℝ)=rootRate r 500 := by
    unfold prefixStartupSlack rootRate
    push_cast
    rfl
  have Fhalf : 1/2≤F := prefixFailureLimit_half_le
  have F1 : F≤1 := prefixFailureLimit_le_one
  have F0 : 0≤F := by linarith only [Fhalf]
  have tle : τ≤F := by
    have h := (coeff (a := 0) (b := 60) 2 (by norm_num) (by decide)).trans_eq unit
    linarith only [Fhalf,h]
  have pLo (x : Fin n) (sparse : x∈partition.sparse) : F≤p x := by
    have h := geo.occupancy x sparse
    have w := (geo.exterior x).1
    exact (le_add_of_nonneg_right (mul_nonneg (rate0 1) (add_nonneg (rate0 400) w))).trans h
  have p1 (x : Fin n) : p x≤1 := prefixAuxiliaryOccupancy_le_one _ _
  have excess (x : Fin n) (sparse : x∈partition.sparse) : rootRate r 401+rootRate r 1*W x≤p x-F := by
    have h := geo.occupancy x sparse
    change F+rootRate r 1*(rootRate r 400+W x)≤p x at h
    rw [mul_add,rootRate_mul r 1 400] at h
    linarith only [h]
  have balance (x : Fin n) (sparse : x∈partition.sparse) :
      rootRate r 461+rootRate r 61*W x≤τ*(p x-F) := by
    have h := mul_le_mul_of_nonneg_left (excess x sparse) (rate0 60)
    change τ*(rootRate r 401+rootRate r 1*W x)≤τ*(p x-F) at h
    rw [mul_add,← mul_assoc,show τ*rootRate r 401=rootRate r 461 from rootRate_mul r 60 401,
      show τ*rootRate r 1=rootRate r 61 from rootRate_mul r 60 1] at h
    exact h
  have narrow0 (x : Fin n) : 0≤ℓ x := div_nonneg (Nat.cast_nonneg _) d0.le
  have narrowSmall (x : Fin n) : ℓ x≤τ := by
    have narrow := geo.narrowLoss x
    have w1 := (geo.exterior x).2
    have h := mul_le_mul_of_nonneg_left w1 (rate0 370)
    have h0 := rate (show 370≤600 by decide)
    have h1 := coeff (a := 60) (b := 370) 2 (by norm_num) (by decide)
    change ℓ x≤rootRate r 370*W x+rootRate r 600 at narrow
    change W x≤1 at w1
    rw [mul_one] at h
    linarith only [narrow,h,h0,h1]
  have floorRoom (x : Fin n) : τ+2*ℓ x+u+2/(D:ℝ)≤1/20 := by
    have h := (coeff (a := 0) (b := 60) 120 (by norm_num) (by decide)).trans_eq unit
    have i := invAt (a := 60) (by decide)
    have ue : u≤τ := rate (by decide)
    rw [show (2:ℝ)/(D:ℝ)=2*(1/(D:ℝ)) by ring]
    linarith only [h,i,ue,narrowSmall x]
  have pProduct (x : Fin n) (sparse : x∈partition.sparse) : (1/4:ℝ)≤F*p x := by
    have h := mul_le_mul Fhalf (Fhalf.trans (pLo x sparse)) (by norm_num : (0:ℝ)≤1/2) F0
    linarith only [h]
  have baseNonnegative (x : Fin n) (sparse : x∈partition.sparse) :
      0≤(D:ℝ)/2*(F*(p x-τ)-2*ℓ x-u) := by
    have cancel := mul_le_mul_of_nonneg_right F1 (rate0 60)
    have room := floorRoom x
    have ii : 0≤2/(D:ℝ) := div_nonneg (by norm_num) d0.le
    exact mul_nonneg (div_nonneg d0.le (by norm_num)) (by nlinarith only [cancel,room,ii,pProduct x sparse])
  have gapH : δ≤F*τ/4 := by
    have tprod := mul_le_mul_of_nonneg_right Fhalf (rate0 60)
    have h := coeff (a := 60) (b := 480) 8 (by norm_num) (by decide)
    linarith only [tprod,h]
  have hBound : η≤F*τ/2 := by
    have tprod := mul_le_mul_of_nonneg_right Fhalf (rate0 60)
    have h := coeff (a := 60) (b := 540) 4 (by norm_num) (by decide)
    linarith only [tprod,h]
  refine ⟨rate0 _,unit ▸ rate (by decide : 0≤480),?_,?_,?_,tCast.symm ▸ tle,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sCast]
    change rootRate r 500≤δ/2
    linarith only [coeff (a := 480) (b := 500) 2 (by norm_num) (by decide)]
  · have h := rootRate_times_degree_ge r0 (by omega : 550≤scale) regrowth
    have growth := mul_le_mul_of_nonneg_left (coeff (a := 480) (b := 550) 8 (by norm_num) (by decide)) d0.le
    change 2*(r:ℝ)^(scale-550)≤(D:ℝ)*δ/4
    linarith only [h,growth]
  · have h := mul_le_mul_of_nonneg_left geo.cutError (show 0≤(4:ℝ) by norm_num)
    exact h.trans (coeff 4 (by norm_num) (by decide : 480<600))
  · intro x sparse
    unfold prefixStartupQuota
    rw [tCast]
    split
    · exact nonheavyQuota_ge_degree_tenth Dpos Fhalf F1 (pLo x sparse) (rate0 60) (floorRoom x)
    · exact heavyQuota_ge_degree_tenth Dpos Fhalf (pLo x sparse) (rate0 60) (rate0 330)
  · intro x sparse
    unfold prefixStartupQuota
    rw [tCast]
    have score : F*p x≤1 := by
      have p0 : 0≤p x := F0.trans (pLo x sparse)
      simpa using mul_le_mul F1 (p1 x) p0 (by norm_num : (0:ℝ)≤1)
    have lossReduce := mul_nonneg F0 (rate0 60)
    split
    · apply (div_le_iff₀ d0).mpr
      have floor := Nat.floor_le (baseNonnegative x sparse)
      have base : (D:ℝ)/2*(F*(p x-τ)-2*ℓ x-u)≤(D:ℝ)/2 :=
        (mul_le_mul_of_nonneg_left (by linarith only [score,lossReduce,narrow0 x,rate0 530])
          (div_nonneg d0.le (by norm_num))).trans_eq (mul_one _)
      have h := floor.trans base
      change 2*((⌊(D:ℝ)/2*(F*(p x-τ)-2*ℓ x-u)⌋₊:Nat):ℝ)≤2*(D:ℝ)
      linarith only [h,d0]
    · apply (div_le_iff₀ d0).mpr
      have base0 : 0≤(D:ℝ)/2*(F*p x+F*τ+2*e) :=
        mul_nonneg (div_nonneg d0.le (by norm_num))
          (add_nonneg (add_nonneg (mul_nonneg F0 (F0.trans (pLo x sparse))) lossReduce)
            (mul_nonneg (by norm_num) (rate0 330)))
      have ceiling := Nat.ceil_lt_add_one base0
      have room := floorRoom x
      have et : e≤τ := rate (by decide)
      have small : F*τ≤τ := (mul_le_mul_of_nonneg_right F1 (rate0 60)).trans_eq (one_mul _)
      have τSmall : τ≤1/20 := by
        have h2 : 0≤2/(D:ℝ) := div_nonneg (by norm_num) d0.le
        linarith only [room,narrow0 x,rate0 530,h2]
      have sum : F*p x+F*τ+2*e+2/(D:ℝ)≤2 :=
        by linarith only [score,small,et,room,narrow0 x,rate0 530,τSmall]
      have big := mul_le_mul_of_nonneg_left sum (div_nonneg d0.le (by norm_num : (0:ℝ)≤2))
      have divCancel : (D:ℝ)/2*(2/(D:ℝ))=1 := by field_simp
      rw [mul_add,divCancel] at big
      change 2*((⌈(D:ℝ)/2*(F*p x+F*τ+2*e)⌉₊:Nat):ℝ)≤2*(D:ℝ)
      nlinarith only [big,divCancel,ceiling]
  · intro x sparse
    rw [tCast]
    exact baseNonnegative x sparse
  · intro x sparse
    change 2*ℓ x+u+2/(D:ℝ)+η≤_ 
    rw [tCast]
    have narrow := geo.narrowLoss x
    change ℓ x≤rootRate r 370*W x+rootRate r 600 at narrow
    have a := mul_le_mul_of_nonneg_right (coeff (a := 61) (b := 370) 4 (by norm_num) (by decide)) (geo.exterior x).1
    have err₁ := rate (show 530≤600 by decide)
    have err₂ := rate (show 530≤540 by decide)
    have err₃ := invAt (a := 530) (by decide)
    have b := coeff (a := 461) (b := 530) 12 (by norm_num) (by decide)
    have h := balance x sparse
    have div : (2:ℝ)/(D:ℝ)=2*(1/(D:ℝ)) := by ring
    rw [div]
    linarith only [narrow,a,err₁,err₂,err₃,b,h]
  · rw [tCast]
    exact hBound
  · intro x sparse heavy
    rw [extraCast]
    change extraRate+η≤F*(p x-F)/2
    have lower := excess x sparse
    have Wmin := geo.heavyExterior x sparse heavy
    have w := mul_le_mul_of_nonneg_left Wmin (rate0 1)
    rw [rootRate_mul r 1 21] at w
    have eW : rootRate r 22≤p x-F := by linarith only [lower,w,rate0 401]
    have scaleF := mul_le_mul_of_nonneg_right Fhalf (sub_nonneg.mpr (pLo x sparse))
    have errs := rate (show 30≤540 by decide)
    have h := coeff (a := 22) (b := 30) 8 (by norm_num) (by decide)
    linarith only [eW,scaleF,errs,h]
  · intro x sparse
    rw [tCast]
    change δ≤τ*(p x-F)/4
    have h := balance x sparse
    have W0 := (geo.exterior x).1
    have prod := mul_nonneg (rate0 61) W0
    have fit := coeff (a := 461) (b := 480) 4 (by norm_num) (by decide)
    linarith only [h,prod,fit]
  · rw [tCast]
    exact gapH
  · intro x sparse
    change δ≤F*(p x-F)/4
    have h := balance x sparse
    have extra := mul_le_mul_of_nonneg_right tle (sub_nonneg.mpr (pLo x sparse))
    have prod := mul_nonneg (rate0 61) (geo.exterior x).1
    have fit := coeff (a := 461) (b := 480) 4 (by norm_num) (by decide)
    linarith only [h,extra,prod,fit]
  · intro x sparse heavy
    rw [tCast]
    have h := geo.heavyExterior x sparse heavy
    change rootRate r 21≤W x at h
    change τ≤W x/50
    have fit := coeff (a := 21) (b := 60) 50 (by norm_num) (by decide)
    linarith only [h,fit]
  · intro x sparse heavy
    rw [tCast,extraCast]
    have h := mul_le_mul_of_nonneg_left (geo.heavyExterior x sparse heavy) (rate0 30)
    rw [show extraRate*rootRate r 21=rootRate r 51 from rootRate_mul r 30 21] at h
    have fit := coeff (a := 51) (b := 60) 150 (by norm_num) (by decide)
    have et : e≤τ := rate (by decide)
    change 50*(τ+e+ℓ x)≤extraRate*W x
    linarith only [h,fit,et,narrowSmall x]

end
end WeakTotalColoring
