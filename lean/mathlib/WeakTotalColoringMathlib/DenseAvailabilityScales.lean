import WeakTotalColoringMathlib.DyadicDegreeScale
import WeakTotalColoringMathlib.Section5CutScales
import WeakTotalColoringMathlib.EntropySpreadScales

namespace WeakTotalColoring.DenseAssignments

open ColorCut EntropyReplay

structure AvailabilityScales (D scale C initialPower : Nat) : Prop where
  rootLarge : 1000 ≤ dyadicDegreeRoot D scale
  belowDegree : 1000*(dyadicDegreeRoot D scale)^(scale-2) ≤ D
  gap : C*(dyadicDegreeRoot D scale)^(scale-400) ≤ (dyadicDegreeRoot D scale)^(scale-2)
  pairs : (dyadicDegreeRoot D scale)^(scale-200) ≤ (dyadicDegreeRoot D scale)^(scale-2)
  narrow : (8*C)*(dyadicDegreeRoot D scale)^(scale-401) ≤ (dyadicDegreeRoot D scale)^(scale-2)
  exterior : (dyadicDegreeRoot D scale)^(scale-100) ≤ (dyadicDegreeRoot D scale)^(scale-2)
  missing : cutMissingCap 12000016 D ≤ (dyadicDegreeRoot D scale)^(scale-20)
  initialLoss : 100*(D/(D.log2+1)^initialPower) ≤ D
  moderate : C*(dyadicDegreeRoot D scale)^(scale-399)+C*(dyadicDegreeRoot D scale)^(scale-380) ≤
    (dyadicDegreeRoot D scale)^(scale-2)
  heavyPairBans : (2*(2^scale)*(dyadicDegreeRoot D scale)^20)*
    (C*(dyadicDegreeRoot D scale)^(scale-399)+2*(C*(dyadicDegreeRoot D scale)^(scale-380))) ≤
    (dyadicDegreeRoot D scale)^(scale-2)
  replay :
    let r := dyadicDegreeRoot D scale
    let L := r^(scale-2)
    let W := 2*r^(scale-20)
    let M := C*r^(2*scale-400)
    ∃ R J : Nat, 1 ≤ R ∧ 8*R < L ∧
      2*W ≤ L/(W.log2+1) ∧ 12*M ≤ R*(L/(W.log2+1)) ∧
      J*(2*W) ≤ L/(W.log2+1) ∧ 4*D*(D+1) ≤ 2^(J+1)

/-- The integer exponents use `400/scale`, `20/scale`, and
`1/scale` as the boundary, heavy-attachment, and narrow losses. -/
theorem eventually_availability_scales (scale C initialPower : Nat) (scaleBig : 401 ≤ scale)
    (powerPos : 1 ≤ initialPower) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, AvailabilityScales D scale C initialPower := by
  have scalePos : 0 < scale := by omega
  let catalogue := 4*(2^scale)^2
  obtain ⟨replayStart,replay⟩ := eventually_entropy_spread_parameters
    (scale-20) (2*scale-400) (scale-2) (scale-2) (2*scale) 2 C catalogue
    (by omega) (by omega) (by omega)
  let minRoot := max 1000 (max (max (8*C) (6*2^scale*C)) replayStart)
  obtain ⟨rootStart,rootPos,roots⟩ := eventually_dyadicDegreeRoot_ge scale minRoot scalePos
  obtain ⟨logStart,_,logs⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 12000016 4 scalePos
  let start := max rootStart (max logStart (2^100))
  refine ⟨start,rootPos.trans_le (Nat.le_max_left _ _),?_⟩
  intro D large
  let r := dyadicDegreeRoot D scale
  let L := r^(scale-2)
  let W := 2*r^(scale-20)
  let M := C*r^(2*scale-400)
  have r0 : 0 < r := dyadicDegreeRoot_pos D scale
  have d0 := rootPos.trans_le ((Nat.le_max_left _ _).trans large)
  have rBig : minRoot ≤ r := roots D ((Nat.le_max_left _ _).trans large)
  have r1000 : 1000 ≤ r := (Nat.le_max_left _ _).trans rBig
  have limits := (Nat.le_max_right _ _).trans rBig
  have r8C : 8*C ≤ r := (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans limits)
  have rHeavy : 6*2^scale*C ≤ r := (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans limits)
  have die := dyadicDegreeRoot_power_bounds d0 scalePos
  have frac : 1000*L ≤ D := (scaled_dyadic_power_le r0 r1000 (by omega : scale-2 < scale)).trans die.1
  have logCap : cutMissingCap 12000016 D ≤ r^(scale-20) := by
    have bound := logs D ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans large))
    exact bound.trans (by simpa only [pow_one] using
      (Nat.pow_le_pow_right r0 (by omega : 1 ≤ scale-20)))
  have denom : 100 ≤ (D.log2+1)^initialPower := by
    have lower := (Nat.le_log2 d0.ne').mpr ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans large))
    exact (by omega : 100 ≤ D.log2+1).trans (by simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < D.log2+1) powerPos))
  have divides : 100*(D/(D.log2+1)^initialPower) ≤ D := by
    exact (Nat.mul_le_mul_right _ denom).trans ((Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self D _))
  have moderateLe : C*r^(scale-399) ≤ C*r^(scale-380) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right r0 (by omega))
  have combined : C*r^(scale-399)+C*r^(scale-380) ≤ L := by
    calc
      _ ≤ (2*C)*r^(scale-380) := by rw [Nat.mul_assoc]; omega
      _ ≤ _ := scaled_dyadic_power_le r0 (by omega) (by omega)
  have heavy : (2*2^scale*r^20)*(C*r^(scale-399)+2*(C*r^(scale-380))) ≤ L := by
    calc
      _ ≤ (2*2^scale*r^20)*(3*(C*r^(scale-380))) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (6*2^scale*C)*r^(scale-360) := by
        rw [show scale-360=20+(scale-380) by omega,pow_add]
        ring
      _ ≤ _ := scaled_dyadic_power_le r0 rHeavy (by omega)
  refine ⟨r1000,frac,scaled_dyadic_power_le r0 (by omega) (by omega),
    Nat.pow_le_pow_right r0 (by omega),scaled_dyadic_power_le r0 r8C (by omega),
    Nat.pow_le_pow_right r0 (by omega),logCap,divides,combined,heavy,?_⟩
  have size : D+1 ≤ 2^scale*r^scale := die.2
  have slots : 4*D*(D+1) ≤ catalogue*r^(2*scale) := by
    calc
      _ ≤ 4*(2^scale*r^scale)*(2^scale*r^scale) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans size)) size
      _ = _ := by dsimp [catalogue]; rw [Nat.mul_comm 2 scale,pow_mul]; ring
  exact replay r ((Nat.le_max_right _ _).trans limits) W L M (4*D*(D+1)) L
    (by dsimp [W]; positivity) le_rfl le_rfl le_rfl slots le_rfl

end WeakTotalColoring.DenseAssignments
