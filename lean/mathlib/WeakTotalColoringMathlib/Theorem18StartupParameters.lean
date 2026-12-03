import WeakTotalColoringMathlib.Theorem18SparseMargins
import WeakTotalColoringMathlib.AuxiliaryDenseNeighbors
import WeakTotalColoringMathlib.SparseStartupNumerics

namespace WeakTotalColoring

open DenseAssignments SparseStartup FiniteProbability VirtualColoring
open scoped Classical BigOperators
noncomputable section

def prefixFailureLimit : ℝ := 1-retentionLimit

theorem prefixFailureLimit_half_le : (1/2:ℝ)≤prefixFailureLimit := by
  unfold prefixFailureLimit retentionLimit
  linarith only [Real.exp_nonneg (-2)]

theorem prefixFailureLimit_le_one : prefixFailureLimit≤1 := by
  unfold prefixFailureLimit retentionLimit
  have h : Real.exp (-2)≤1 := (Real.exp_le_one_iff).mpr (by norm_num)
  linarith only [h]

def prefixAuxiliaryOccupancy {n D : Nat} (G : Graph (Fin n)) (x : Fin n) : ℝ :=
  let inverseBound : 1/(D:ℝ)≤1 := by
    rcases Nat.eq_zero_or_pos D with rfl | pos
    · simp
    have positive : (0:ℝ)<D := by exact_mod_cast pos
    exact (div_le_one positive).mpr (by exact_mod_cast (Nat.succ_le_of_lt pos))
  let Q := VirtualAuxiliary.auxLaw n (1/(D:ℝ)) (by positivity) inverseBound
    (show 0<VirtualAuxiliary.virtualProposalClock D by unfold VirtualAuxiliary.virtualProposalClock; omega)
  Q.mass (VirtualAuxiliary.auxiliaryEmpty G x)

theorem prefixAuxiliaryOccupancy_le_one {n D : Nat} (G : Graph (Fin n)) (x : Fin n) :
    prefixAuxiliaryOccupancy (D := D) G x≤1 := by
  unfold prefixAuxiliaryOccupancy
  apply RealFiniteProbability.mass_le_one

def prefixExtraRate (D scale : Nat) : Rat := 1/(dyadicDegreeRoot D scale:Rat)^30

theorem prefixExtraRate_nonneg (D scale : Nat) : 0≤prefixExtraRate D scale := by
  unfold prefixExtraRate
  positivity

theorem prefixExtraRate_le_one (D scale : Nat) : prefixExtraRate D scale≤1 := by
  have h : (1:Rat)≤dyadicDegreeRoot D scale := by exact_mod_cast (Nat.succ_le_of_lt (dyadicDegreeRoot_pos _ _))
  exact (div_le_one (pow_pos (zero_lt_one.trans_le h) _)).mpr (one_le_pow₀ h)

def prefixExtraTrials {n : Nat} (D scale : Nat) : (x : Fin n) → FiniteProbability (Fin (D+1) → Bool) :=
  extraOptionTrials (fun _ : Fin n => prefixExtraRate D scale)
    (fun _ => prefixExtraRate_nonneg D scale) (fun _ => prefixExtraRate_le_one D scale)

def prefixDropBudget (D scale : Nat) : ℝ := 1/(dyadicDegreeRoot D scale:ℝ)^330

def prefixRowError (D scale : Nat) : ℝ := 1/(dyadicDegreeRoot D scale:ℝ)^530

def prefixLoadDeficit (D scale : Nat) : ℝ := 1/(dyadicDegreeRoot D scale:ℝ)^480

def prefixStartupQuota {n D scale : Nat} {G : Graph (Fin n)}
    (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1))) (J : Nat) (x : Fin n) :
    Nat :=
  if (denseSparseRestrictions partition old J).heavyBlocks x=∅ then
    nonheavyQuota prefixFailureLimit (prefixAuxiliaryOccupancy (D := D) G x) (prefixNeutralTarget D scale:ℝ)
      ((prefixNarrowMargin partition x:ℝ)/(D:ℝ)) (prefixRowError D scale) D
  else
    heavyQuota prefixFailureLimit (prefixAuxiliaryOccupancy (D := D) G x) (prefixNeutralTarget D scale:ℝ)
      (prefixDropBudget D scale) D

end
end WeakTotalColoring
