import WeakTotalColoringMathlib.Theorem18Prefix
import Mathlib.Data.Nat.Cast.Order.Field

namespace WeakTotalColoring

open DenseAssignments CoordinateKempeMixing NeutralSelection
open scoped Classical

theorem denseInitiallyModerateLoss_cast_le (D J : Nat) :
    (denseInitiallyModerateLoss D J : ℝ) ≤ initialWideError D J := by
  unfold denseInitiallyModerateLoss initialWideError
  have cast : ((D/(D.log2+1)^(8*J+3) : Nat) : ℝ) ≤
      (D:ℝ)/(((D.log2+1)^(8*J+3) : Nat):ℝ) := Nat.cast_div_le
  rw [Nat.cast_pow] at cast
  exact cast

theorem eventually_old_light_footprint_fit (scale : Nat) (fit : 401 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n M : Nat} {G : Graph (Fin n)} {partition : DenseDecomposition G D scale 400}
      {regular : G.Regular D} {timePositive : 0 < M} {ε : ℚ}
      (initial : BalancedPartitionCut partition regular timePositive ε (denseHeavyThreshold D scale+1)),
      ∀ b c, lightMissingFootprint initial.coloring regular (partition.blocks b).toList
        (denseHeavyThreshold D scale+1) c ≤ finalReplayBudget D scale := by
  have scalePos : 0 < scale := by omega
  let coeff := 1056*2^(scale+1)
  obtain ⟨top,tp,largeRoot⟩ := eventually_dyadicDegreeRoot_ge scale coeff scalePos
  obtain ⟨bottom,_,largeLog⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 48000000 4 scalePos
  refine ⟨max top bottom,tp.trans_le (Nat.le_max_left _ _),?_⟩
  intro D big n M G partition regular timePositive ε initial b c
  let r := dyadicDegreeRoot D scale
  let H := denseHeavyThreshold D scale
  let ell := (D.log2+1)^4
  let L := finalReplayBudget D scale
  have rpos : 0 < r := dyadicDegreeRoot_pos D scale
  have hpos : 1 ≤ H := Nat.pow_pos rpos
  have cb : coeff ≤ r := largeRoot D ((Nat.le_max_left _ _).trans big)
  have logs : 48000000*ell ≤ r := largeLog D ((Nat.le_max_right _ _).trans big)
  have radius : 2*(528*partition.radius) ≤ L := by
    calc
      _ ≤ 2*(528*(2^(scale+1)*r^(scale-400))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ partition.radiusDyadic)
      _ = coeff*r^(scale-400) := by dsimp only [coeff]; ring
      _ ≤ _ := scaled_dyadic_power_le rpos cb (by omega)
  have light : 2*(12000000*(max 1 (H+1))*ell) ≤ L := by
    have cap : max 1 (H+1) ≤ 2*H := by omega
    calc
      _ ≤ 2*(12000000*(2*H)*ell) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap))
      _ = (48000000*ell)*H := by ring
      _ ≤ r*H := Nat.mul_le_mul_right _ logs
      _ = r^(scale-19) := by
        change r*r^(scale-20) = _
        rw [Nat.mul_comm,← pow_succ,show scale-20+1=scale-19 by omega]
      _ ≤ _ := Nat.pow_le_pow_right rpos (by omega)
  apply (initial.lightMissing b c).trans
  change 528*partition.radius+12000000*(max 1 (H+1))*ell ≤ L
  omega

end WeakTotalColoring
