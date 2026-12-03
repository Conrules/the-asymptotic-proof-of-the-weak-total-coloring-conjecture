import WeakTotalColoringMathlib.PaletteGrouping
import WeakTotalColoringMathlib.VizingBridge
import WeakTotalColoringMathlib.WithinGroupMixing

namespace WeakTotalColoring

universe u

/-- Theorem 1.9 of the weak total coloring paper. -/
theorem theorem_1_9 : Theorem19.{u} := by
  let S : Nat := 2^160
  let threshold := max 20000000 (S*S)
  apply theorem_1_9_of_grouped_missing threshold
  intro V G D enough regular
  classical
  have substantial : 20000000 ≤ D := (le_max_left _ _).trans enough
  have room : S ≤ (D+1)/S := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < S)).mpr
    exact ((le_max_right _ _).trans enough).trans (Nat.le_succ _)
  obtain ⟨initial⟩ := exists_edgeColoring_succ G D (fun x => (regular x).le)
  obtain ⟨groups, old, _, sizes, _, bounds⟩ :=
    PaletteGroups.exists_balanced_grouped_coloring regular initial S (by rfl) room substantial
  exact ⟨groups, old, sizes, fun x => bounds.codegree_upper _ x rfl,
    fun x => bounds.neighbor_upper _ x rfl, bounds.pairs_upper⟩

end WeakTotalColoring
