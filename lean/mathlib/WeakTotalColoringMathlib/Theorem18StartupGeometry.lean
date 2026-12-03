import WeakTotalColoringMathlib.Theorem18StartupParameters
import WeakTotalColoringMathlib.SparseLoadCounts
import WeakTotalColoringMathlib.SparseStartupRootRates

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets VirtualColoring VirtualAuxiliary ColorCut
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)} (partition : DenseDecomposition G D scale 400)
variable (old : EdgeColoring G (Fin (D+1))) (J : Nat)

theorem dense_neighbor_count_eq_sdiff (x : Fin n) (regular : G.Regular D) :
    (neighbors G x \ partition.sparse).card=prefixDenseNeighbors partition x := by
  have h := Finset.card_sdiff_add_card_inter (neighbors G x) partition.sparse
  rw [neighbors_card,regular] at h
  have h' := sparse_degree_add_dense partition regular x
  omega

structure PrefixStartupGeometry : Prop where
  sourceDegree : ∀ x, ((denseSparseRestrictions partition old J).sourceGraph G).degree x≤2*D
  addedDegree : ∀ x, ((denseSparseRestrictions partition old J).artificialNeighbors (G := G) x).card≤D
  cutError : ((2*(ColorCut.cutError D:ℚ)+prefixMissingCap D:ℚ):ℝ)/(D:ℝ)≤rootRate (dyadicDegreeRoot D scale) 600
  exterior : ∀ x, 0≤prefixExteriorFraction partition x ∧ prefixExteriorFraction partition x≤1
  occupancy : ∀ x ∈ partition.sparse,
    prefixFailureLimit+rootRate (dyadicDegreeRoot D scale) 1*
        (rootRate (dyadicDegreeRoot D scale) 400+prefixExteriorFraction partition x)≤
      prefixAuxiliaryOccupancy (D := D) G x
  heavyExterior : ∀ x ∈ partition.sparse, (denseSparseRestrictions partition old J).heavyBlocks x≠∅ →
    rootRate (dyadicDegreeRoot D scale) 21≤prefixExteriorFraction partition x
  artificialShare : ∀ x,
    (((denseSparseRestrictions partition old J).artificialNeighbors (G := G) x).card:ℝ)≤
      (D:ℝ)*prefixExteriorFraction partition x/2
  forbiddenAndAdded : ∀ x,
    (((denseSparseRestrictions partition old J).forbidden x).card:ℝ)+
      (((denseSparseRestrictions partition old J).artificialNeighbors (G := G) x).card:ℝ)≤
        (D:ℝ)*prefixDropBudget D scale/4
  narrowLoss : ∀ x, (prefixNarrowMargin partition x:ℝ)/(D:ℝ)≤
    rootRate (dyadicDegreeRoot D scale) 370*prefixExteriorFraction partition x+
      rootRate (dyadicDegreeRoot D scale) 600

set_option maxRecDepth 1600 in
set_option maxHeartbeats 800000 in
theorem eventually_prefix_startup_geometry (scale J : Nat) (sLarge : 6560≤scale) :
    ∃ cutoff : Nat, 0<cutoff ∧ ∀ {n D : Nat} {G : Graph (Fin n)}, cutoff≤D →
      ∀ (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1))), G.Regular D →
      PrefixStartupGeometry partition old J := by
  let C := denseBoundaryConstant scale
  have s0 : 0<scale := by omega
  let expC : ℝ := Real.exp (-8)/256
  have expPos : 0<expC := div_pos (Real.exp_pos _) (by norm_num)
  obtain ⟨E,hE⟩ := exists_nat_ge (1/expC)
  let gate := max 400 (max E (max (2^scale*(C+1)) (3072*C)))
  obtain ⟨rCut,rPos,rLarge⟩ := eventually_dyadicDegreeRoot_ge scale gate s0
  obtain ⟨oCut,_,occ⟩ := eventually_auxiliary_sparse_occupancy scale (by omega)
  obtain ⟨bCut,_,boundaryCut⟩ := eventually_blockRestrictions_bounds.{0} scale 100 20 C (8*J+3)
    (by decide) (by decide) (by decide) (by omega)
  obtain ⟨pCut,_,poly⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000057 4 s0
  let cutoff := max (max rCut oCut) (max (max bCut pCut) (32*(16*C+1)))
  refine ⟨cutoff,rPos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n D G enough partition old regular
  have hR : rCut≤D := (le_max_left _ _).trans ((le_max_left _ _).trans enough)
  have hO : oCut≤D := (le_max_right _ _).trans ((le_max_left _ _).trans enough)
  have hB : bCut≤D := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans enough))
  have hP : pCut≤D := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans enough))
  have hSmall : 32*(16*C+1)≤D := (le_max_right _ _).trans ((le_max_right _ _).trans enough)
  have D0 : 0<D := rPos.trans_le hR
  have D8 : 8≤D := (show 8≤32*(16*C+1) by omega).trans hSmall
  have d0 : (0:ℝ)<D := by exact_mod_cast D0
  let r := dyadicDegreeRoot D scale
  let R := denseSparseRestrictions partition old J
  have r0 : 0<r := dyadicDegreeRoot_pos D scale
  have rGate : gate≤r := rLarge D hR
  have rBig : 400≤r := (le_max_left _ _).trans rGate
  have rBigR : (400:ℝ)≤r := by exact_mod_cast rBig
  have rE : E≤r := (le_max_left _ _).trans ((le_max_right _ _).trans rGate)
  have r2C : 2^scale*(C+1)≤r := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans rGate))
  have rMargin : 3072*C≤r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans rGate))
  have r2 : 2^scale≤r := (Nat.le_mul_of_pos_right _ (by omega)).trans r2C
  have degLower : r^scale≤D := (dyadicDegreeRoot_power_bounds D0 s0).1
  have l4 : D.log2+1≤(D.log2+1)^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<D.log2+1) (by decide : 1≤4))
  have pBig := poly D hP
  change 12000057*(D.log2+1)^4≤r at pBig
  have kUpper : prefixMissingCap D≤r :=
    (Nat.mul_le_mul_right _ (by decide : 12000016≤12000057)).trans pBig
  have logUpper : 41*(D.log2+1)≤r :=
    (Nat.mul_le_mul (by decide : 41≤12000057) l4).trans pBig
  have structural := boundaryCut D hB old partition.blocks partition.sparse regular
    (fun ⦃_ _⦄ h => partition.blocks_disjoint h) (partition_boundary_scaled partition D0 (by omega))
  have hArt (x : Fin n) : (R.artificialNeighbors (G := G) x).card≤(2^scale*C)*r^(scale-360) := by
    have h := structural.2.2.2.1 x
    change (R.artificialNeighbors (G := G) x).card≤(2^scale*C)*r^(scale-4*100+2*20) at h
    rw [show scale-4*100+2*20=scale-360 by omega] at h
    exact h
  have hForbid (x : Fin n) : (R.forbidden x).card≤(2^scale*C)*r^(scale-379) := by
    have h := structural.2.2.2.2.1 x
    change (R.forbidden x).card≤(2^scale*C)*r^(scale-4*100+20+1) at h
    rw [show scale-4*100+20+1=scale-379 by omega] at h
    exact h
  have cardRate {A k : Nat} (h : A≤(2^scale*C)*r^(scale-k)) (hK : 351≤k) (hScale : k≤scale) :
      (A:ℝ)≤(D:ℝ)*rootRate r 350 := by
    have cGate : 2^scale*C≤r := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans r2C
    have powerBound : A*r^350≤D := by
      calc
        _ ≤ ((2^scale*C)*r^(scale-k))*r^350 := Nat.mul_le_mul_right _ h
        _ = (2^scale*C)*r^(scale-k+350) := by rw [pow_add]; ring
        _ ≤ r^scale := scaled_dyadic_power_le r0 cGate (by omega)
        _ ≤ D := degLower
    unfold rootRate
    rw [mul_one_div]
    apply (le_div_iff₀ (show 0<(r:ℝ)^350 by exact pow_pos (Nat.cast_pos.mpr r0) _)).mpr
    exact_mod_cast powerBound
  have art (x : Fin n) := cardRate (hArt x) (by decide : 351≤360) (by omega : 360≤scale)
  have forbidden (x : Fin n) := cardRate (hForbid x) (by decide : 351≤379) (by omega : 379≤scale)
  have invD : 1/(D:ℝ)≤rootRate r 602 := inverse_degree_le_rootRate r0 degLower (by omega)
  have weak {a : Nat} (ha : a≤602) : 1/(D:ℝ)≤rootRate r a :=
    invD.trans (rootRate_antitone r0 ha)
  have rateCoef {a b : Nat} {c : ℝ} (hc : c≤r) (hab : a<b) :
      c*rootRate r b≤rootRate r a := rootRate_coefficient r0 hc hab
  refine ⟨structural.2.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have rateSmall := rootRate_antitone r0 (show 0≤350 by omega)
    have leOne : rootRate r 350≤1 := by simpa [rootRate] using rateSmall
    have h := (art x).trans ((mul_le_mul_of_nonneg_left leOne d0.le).trans_eq (mul_one _))
    exact_mod_cast h
  · have norm := cutError_normalized_le_rootRate D0 s0 (by omega : 4*601≤scale)
    have sparse := (mul_le_mul_of_nonneg_left invD (Nat.cast_nonneg (α := ℝ) (prefixMissingCap D))).trans
      (rateCoef (by exact_mod_cast kUpper) (by decide : 601<602))
    have extra := rateCoef (by linarith only [rBigR] : (3:ℝ)≤r) (by decide : 600<601)
    push_cast
    rw [add_div,mul_div_assoc,← mul_one_div (prefixMissingCap D:ℝ) (D:ℝ)]
    linarith only [norm,sparse,extra]
  · intro x
    refine ⟨by unfold prefixExteriorFraction; positivity,?_⟩
    apply (div_le_one d0).mpr
    exact_mod_cast (prefixDenseNeighbors_le_degree partition x).trans_eq (regular x)
  · intro x hx
    have h := occ D hO partition regular
      (by unfold virtualProposalClock; omega) (by positivity) ((div_le_one d0).mpr
        (by exact_mod_cast Nat.succ_le_of_lt D0)) x hx
    dsimp only at h
    rw [dense_neighbor_count_eq_sdiff partition x regular] at h
    have h' : prefixFailureLimit+expC*(rootRate r 400+prefixExteriorFraction partition x)≤
        prefixAuxiliaryOccupancy (D := D) G x := h
    have eRate : rootRate r 1≤expC := by
      have eUpper : 1/expC≤(r:ℝ) := hE.trans (by exact_mod_cast rE)
      unfold rootRate
      rw [pow_one]
      exact (div_le_iff₀ (Nat.cast_pos.mpr r0)).mpr (by
        rw [mul_comm]
        exact (div_le_iff₀ expPos).mp eUpper)
    have sum0 : 0≤rootRate r 400+prefixExteriorFraction partition x :=
      add_nonneg (rootRate_nonneg r 400) (by unfold prefixExteriorFraction; positivity)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right eRate sum0)).trans h'
  · intro x sparse heavy
    exact prefixExteriorFraction_ge_on_heavy partition old J x sparse
      (Finset.nonempty_iff_ne_empty.mpr heavy) D0 (by omega) r2
  · intro x
    by_cases hx : x∈partition.sparse
    · by_cases h : R.heavyBlocks x=∅
      · have zero := (structural.2.2.2.2.2.2 x (Finset.card_eq_zero.mpr h)).1
        change (R.artificialNeighbors (G := G) x).card=0 at zero
        rw [zero,Nat.cast_zero]
        unfold prefixExteriorFraction
        positivity
      · have outside := prefixExteriorFraction_ge_on_heavy partition old J x hx
          (Finset.nonempty_iff_ne_empty.mpr h) D0 (by omega) r2
        change rootRate r 21≤prefixExteriorFraction partition x at outside
        have fit := rateCoef (by linarith only [rBigR] : (2:ℝ)≤r) (by decide : 21<350)
        have real : rootRate r 350≤prefixExteriorFraction partition x/2 := by linarith only [outside,fit]
        exact (art x).trans ((mul_le_mul_of_nonneg_left real d0.le).trans_eq (by ring))
    · have zero : (R.artificialNeighbors (G := G) x).card=0 := Finset.card_eq_zero.mpr (by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx (Finset.mem_filter.mp hy).2.1)
      rw [zero,Nat.cast_zero]
      unfold prefixExteriorFraction
      positivity
  · intro x
    have fit := rateCoef (by linarith only [rBigR] : (8:ℝ)≤r) (by decide : 330<350)
    have sum := add_le_add (forbidden x) (art x)
    have mul := mul_le_mul_of_nonneg_left fit d0.le
    change _ ≤ (D:ℝ)*rootRate r 330/4
    linarith only [sum,mul]
  · intro x
    have actual := prefixNarrowMargin_normalized_le partition x D8 (by omega) hSmall
    have rate := rateCoef (show (3072:ℝ)*(C:ℝ)≤r by exact_mod_cast rMargin) (by decide : 370<400)
    have rate2 := (mul_le_mul_of_nonneg_left invD (show 0≤(41:ℝ)*((D.log2:ℝ)+1) by positivity)).trans
      (rateCoef (by exact_mod_cast logUpper) (by decide : 600<602))
    have e0 : 0≤prefixExteriorFraction partition x := by unfold prefixExteriorFraction; positivity
    have h := add_le_add (mul_le_mul_of_nonneg_right rate e0) rate2
    refine actual.trans ?_
    simpa only [rootRate,mul_one_div] using h

end
end WeakTotalColoring
