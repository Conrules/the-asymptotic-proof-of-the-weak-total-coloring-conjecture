import WeakTotalColoringMathlib.DenseBlockMissingColors
import WeakTotalColoringMathlib.Section5AuxiliarySelection

namespace WeakTotalColoring.ColorCut

noncomputable section

universe u v

variable {n : Nat} {G : Graph (Fin n)}
variable {Tag : Type u} [DecidableEq Tag]
variable {I : Type v} [DecidableEq I]

private theorem cutMissingSites_eq_missingCount {D : Nat} (old : EdgeColoring G (Fin (D + 1)))
    (regular : G.Regular D) (v : Fin n) (c : Fin (D + 1)) :
    (cutMissingSites old regular (cutNeighbors G v) c).length =
      CoordinateKempeMixing.missingCount old regular (G.adj v) c := by
  unfold cutMissingSites cutNeighbors CoordinateKempeMixing.missingCount
  rw [List.filter_filter]
  simp only [Bool.and_comm]

/-- One uniform degree cutoff supplies the balanced old coloring and all
initial cut counts together, while keeping its block and light-footprint
bounds available for subsequent sections. -/
theorem eventually_balanced_coloring_and_cut (ε : ℚ) (positive : 0 < ε) (small : ε ≤ 1) :
    ∃ cutoff : Nat, 128 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n M : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag] {I : Type v} [DecidableEq I],
      ∀ (_old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
        (timePositive : 0 < M) (degree : 2 ≤ D)
        (tag : Fin n → Tag) (indices : List I) (block : I → List (Fin n)) (light : Nat),
        indices.Nodup →
        (∀ i, (block i).Nodup) →
        (∀ i, (block i).length ≤ 2 * D) →
        (∀ i j, i ≠ j → ∀ x ∈ block i, x ∉ block j) →
      ∃ (coloring : EdgeColoring G (Fin (D + 1))) (bits : Fin n → Bool),
        Section5CutGood coloring regular tag (cutMissingCap 12000016 D) (cutError D) bits ∧
        (cutError D + (cutMissingCap 12000016 D : ℚ) / 2) ^ 4 ≤ 256 * (D : ℚ) ^ 3 ∧
        (∀ v c, (CoordinateKempeMixing.missingCount coloring regular (G.adj v) c : ℚ) ≤
          (cutMissingCap 12000016 D : ℚ)) ∧
        (∀ i ∈ indices, ∀ c, (CoordinateKempeMixing.missingCount coloring regular
            (fun x => decide (x ∈ block i)) c : ℚ) ≤ (cutMissingCap 12000016 D : ℚ)) ∧
        (∀ i ∈ indices, ∀ c, (CoordinateKempeMixing.lightMissingFootprint coloring regular (block i) light c : ℚ) ≤
          (1 + 1 / MixingPotentials.logarithmicReserve D) ^ (2 : Nat) *
              ((G.boundarySize (fun x => decide (x ∈ block i)) : ℚ) * CoordinateKempeMixing.uniformCoefficient D) +
            12000000 * ((max 1 light : Nat) : ℚ) * MixingPotentials.logarithmicReserve D ^ (4 : Nat)) ∧
        (∀ v, (CoordinateKempeMixing.equalMissingCount coloring regular v : ℚ) ≤ (2 + ε) * D) ∧
        ∀ x c, let f := auxiliaryComparison coloring timePositive degree x c
          |f bits - (RandomCut.law n).toReal.expectation f| < auxiliaryTolerance D := by
  obtain ⟨startColor, _, colorStage⟩ := CoordinateKempeMixing.eventually_dense_block_missing_colors.{0,v} ε positive small
  obtain ⟨startCut, cut128, cutStage⟩ := eventually_section5_cut_with_auxiliary.{u} 12000016 (by decide)
  refine ⟨max startColor startCut, cut128.trans (Nat.le_max_right _ _), ?_⟩
  intro D large n M G Tag _ I _ old regular timePositive degree tag indices block light nd ndBlock blockSize disjoint
  have colorBig := (Nat.le_max_left startColor startCut).trans large
  have cutBig := (Nat.le_max_right startColor startCut).trans large
  obtain ⟨coloring, hN, hB, hL, equal⟩ := colorStage D colorBig old regular indices block light
    nd ndBlock blockSize disjoint
  have castK : (cutMissingCap 12000016 D : ℚ) =
      12000016 * MixingPotentials.logarithmicReserve D ^ (4 : Nat) := by
    unfold cutMissingCap MixingPotentials.logarithmicReserve
    push_cast <;> rfl
  have missingBound (v : Fin n) (c : Fin (D + 1)) :
      (cutMissingSites coloring regular (cutNeighbors G v) c).length ≤ cutMissingCap 12000016 D := by
    rw [cutMissingSites_eq_missingCount]
    have h := hN v c
    change (CoordinateKempeMixing.missingCount coloring regular (G.adj v) c : ℚ) ≤
      12000016 * MixingPotentials.logarithmicReserve D ^ (4 : Nat) at h
    rw [← castK] at h
    exact_mod_cast h
  have goals := cutStage D cutBig
  obtain ⟨bits, cut, comparisons⟩ := goals.2 coloring regular tag timePositive degree missingBound
  refine ⟨coloring, bits, cut, goals.1, ?_, ?_, hL, equal, comparisons⟩
  · intro v c
    rw [castK]
    exact hN v c
  · intro i hi c
    rw [castK]
    exact hB i hi c

end

end WeakTotalColoring.ColorCut

