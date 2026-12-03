import WeakTotalColoringMathlib.Theorem18SparseRawCut
import WeakTotalColoringMathlib.SparseStartupQuotaScales

namespace WeakTotalColoring

open DenseAssignments SparseStartup NarrowCells ColorCut GraphFinsets VirtualColoring FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)}
    (partition : DenseDecomposition G D scale 400)

def prefixNarrowMarginCharge (x : Fin n) : ℝ :=
  16*Real.exp 1*(2/((D/4 : Nat) : ℝ))*(prefixNarrowColorCap D scale : ℝ)*
      ((∑ b, (neighbors G x ∩ partition.blocks b).card : Nat) : ℝ) +
    8*((Layout.scoreWitnessSize (prefixNarrowOptionCap D scale*(4*D)) : ℝ)+1)

def prefixNarrowMargin (x : Fin n) : Nat := ⌈prefixNarrowMarginCharge partition x⌉₊

theorem prefixNarrowMargin_bounds (x : Fin n) :
    prefixNarrowMarginCharge partition x ≤ (prefixNarrowMargin partition x : ℝ) ∧
    (prefixNarrowMargin partition x : ℝ) ≤ prefixNarrowMarginCharge partition x+1 := by
  have nonneg : 0 ≤ prefixNarrowMarginCharge partition x := by unfold prefixNarrowMarginCharge; positivity
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one nonneg).le⟩

def prefixStartupSlack (D scale slackPower : Nat) : ℚ := 1/(dyadicDegreeRoot D scale : ℚ)^slackPower

def prefixNeutralTarget (D scale : Nat) : ℚ := 1/(dyadicDegreeRoot D scale : ℚ)^60

def prefixStartupFailure (D : Nat) : ℚ := 1/(D : ℚ)^40

variable (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D) (J : Nat) (bits : Fin n → Bool)
    {M P : Nat} (live : ∀ x, 0 < (crossingHeads G bits x).length)
    (timePositive : 0 < M) (priorityPositive : 0 < P)
    (extra : ∀ _x : Fin n, FiniteProbability (Fin (D+1) → Bool))

/-- The canonical startup law has the exact independent priority,
calibrated thinning, and caller-supplied extra-option coins. -/
def prefixStartupTrials (x : Fin n) : FiniteProbability
    (StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x) :=
  startupTrials old (denseSparseRestrictions partition old J) (old.missingColor regular) bits
    live timePositive priorityPositive extra (prefixNeutralTarget D scale)
      (by unfold prefixNeutralTarget; positivity) x

theorem prefixStartupLocalBudget {D : Nat} (D8 : 8 ≤ D) :
    4*prefixStartupFailure D*(((max ((2*D)*D) ((2*D+1)^5)*
      (3*D+((2*D+1)^5)*(D+3)+D*(D+3)) : Nat) : ℚ)+1) ≤ 1 := by
  let a := D^2
  have D0 : 0 < D := by omega
  have three : 3*D ≤ a := by
    have value : 3*D ≤ D*D := Nat.mul_le_mul_right _ (by omega)
    simpa only [a,pow_two] using value
  have degree : 2*D+1 ≤ a := (by omega : 2*D+1 ≤ 3*D).trans three
  have colors : D+3 ≤ a := (by omega : D+3 ≤ 3*D).trans three
  have fifth : (2*D+1)^5 ≤ D^10 := by
    exact (Nat.pow_le_pow_left degree _).trans_eq (by dsimp [a]; rw [← pow_mul])
  have headSize : (2*D)*D ≤ D^10 := by
    calc
      _ = 2*D^2 := by ring
      _ ≤ D*D^2 := Nat.mul_le_mul_right _ (by omega)
      _ = D^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right D0 (by decide)
  have rows : max ((2*D)*D) ((2*D+1)^5) ≤ D^10 := max_le headSize fifth
  have colorSize : ((2*D+1)^5)*(D+3) ≤ D^12 :=
    (Nat.mul_le_mul fifth colors).trans_eq (by dsimp [a]; rw [← pow_add])
  have testSize : D*(D+3) ≤ D^12 := by
    exact (Nat.mul_le_mul_left D colors).trans ((by dsimp [a]; ring : D*a = D^3).le.trans
      (Nat.pow_le_pow_right D0 (by decide)))
  have card : 3*D+((2*D+1)^5)*(D+3)+D*(D+3) ≤ D^13 := by
    have first := three.trans (show a ≤ D^12 from Nat.pow_le_pow_right D0 (by decide))
    have h : 3*D+((2*D+1)^5)*(D+3)+D*(D+3) ≤ D^12+D^12+D^12 :=
      Nat.add_le_add (Nat.add_le_add first colorSize) testSize
    calc
      _ ≤ D^12+D^12+D^12 := h
      _ = 3*D^12 := by ring
      _ ≤ D*D^12 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let dep := max ((2*D)*D) ((2*D+1)^5)*(3*D+((2*D+1)^5)*(D+3)+D*(D+3))
  have bound : dep ≤ D^23 := (Nat.mul_le_mul rows card).trans_eq (by rw [← pow_add])
  have plus : dep+1 ≤ 2*D^23 := by
    have h : 1 ≤ D^23 := Nat.one_le_pow _ _ D0
    omega
  have total : 4*(dep+1) ≤ D^40 := by
    calc
      _ ≤ 4*(2*D^23) := Nat.mul_le_mul_left _ plus
      _ = 8*D^23 := by ring
      _ ≤ D*D^23 := Nat.mul_le_mul_right _ D8
      _ = D^24 := by ring
      _ ≤ _ := Nat.pow_le_pow_right D0 (by decide)
  change 4*(1/(D : ℚ)^40)*((dep : ℚ)+1) ≤ 1
  rw [show 4*(1/(D : ℚ)^40)*((dep : ℚ)+1) = (4*((dep : ℚ)+1))/(D : ℚ)^40 by ring]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast total)

set_option maxRecDepth 1200 in
theorem eventually_prefix_augmented_degree (scale J : Nat) (scaleLarge : 6560 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ {n D : Nat} {G : Graph (Fin n)},
      cutoff ≤ D → ∀ (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1))),
      G.Regular D → ∀ x, ((denseSparseRestrictions partition old J).augmented G).degree x ≤ 2*D := by
  let C := denseBoundaryConstant scale
  have s0 : 0 < scale := by omega
  obtain ⟨dCut,dPos,source⟩ := eventually_blockRestrictions_bounds.{0} scale 100 20 C (8*J+3)
    (by decide) (by decide) (by decide) (by omega)
  obtain ⟨rCut,_,enough⟩ := eventually_dyadicDegreeRoot_ge scale (2^scale*C) s0
  refine ⟨max dCut rCut,dPos.trans_le (le_max_left _ _),?_⟩
  intro n D G big partition old regular x
  let R := denseSparseRestrictions partition old J
  let r := dyadicDegreeRoot D scale
  have D0 : 0 < D := dPos.trans_le ((le_max_left _ _).trans big)
  have r0 : 0 < r := dyadicDegreeRoot_pos _ _
  have cut := source D ((le_max_left _ _).trans big) old partition.blocks partition.sparse regular
    (fun ⦃_ _⦄ h => partition.blocks_disjoint h) (partition_boundary_scaled partition D0 (by omega))
  have added : (R.artificialNeighbors (G := G) x).card ≤ (2^scale*C)*r^(scale-360) := by
    have actual : (R.artificialNeighbors (G := G) x).card ≤ (2^scale*C)*r^(scale-4*100+2*20) :=
      cut.2.2.2.1 x
    rw [show scale-4*100+2*20=scale-360 by omega] at actual
    exact actual
  have room : 2^scale*C ≤ r := enough D ((le_max_right _ _).trans big)
  have addD : (R.artificialNeighbors (G := G) x).card ≤ D := by
    calc
      _ ≤ (2^scale*C)*r^(scale-360) := added
      _ ≤ r*r^(scale-360) := Nat.mul_le_mul_right _ room
      _ = r^(scale-360+1) := by rw [pow_succ,mul_comm]
      _ ≤ r^scale := Nat.pow_le_pow_right r0 (by omega)
      _ ≤ _ := (dyadicDegreeRoot_power_bounds D0 s0).1
  exact (R.augmented_degree_le x).trans (by rw [regular x]; omega)

end

end WeakTotalColoring
