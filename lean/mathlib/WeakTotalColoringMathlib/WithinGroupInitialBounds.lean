import WeakTotalColoringMathlib.AbsentColorInitial
import WeakTotalColoringMathlib.PaletteGroupStatistics
import WeakTotalColoringMathlib.WithinGroupColumnShapes

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel OldColoringBasic GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D : Nat} {V : Type u} {G : Graph V} [DecidableEq V]
variable (groups : PaletteGroups (D+1))
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)
variable (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

include size in
theorem palette_size_lower (g : Fin groups.count) : 2^n ≤ groups.size g := by
  rcases size g with exactSize | larger <;> omega

include size in
theorem palette_size_upper (g : Fin groups.count) : groups.size g ≤ 2^n+1 := by
  rcases size g with exactSize | larger <;> omega

theorem initial_probability_le (large : 100000 ≤ 2^n) (d : Word n) (c a : Fin (D+1)) :
    firstProbability groups size d 0 c a ≤ (1 + 1/100000 : ℝ)/groups.size (groups.groupOf c) := by
  have groupSizePos : 0 < (groups.size (groups.groupOf c) : ℝ) :=
    Nat.cast_pos.mpr ((by decide : 0 < 100000).trans_le (large.trans (palette_size_lower groups size _)))
  by_cases same : groups.groupOf c = groups.groupOf a
  · cases bigger : extra (n := n) groups (groups.groupOf a) with
    | false =>
      have exactSize : groups.size (groups.groupOf a) = 2^n := by
        rcases size (groups.groupOf a) with h | h
        · exact h
        · have flag := (extra_eq_true_iff (n := n) groups _).mpr h
          simp [bigger] at flag
      rw [firstProbability_initial_small groups size d same bigger, weight, remainingWeight_real_eq,
        same, exactSize]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    | true =>
      have exactSize := (extra_eq_true_iff (n := n) groups _).mp bigger
      rw [firstProbability_initial_large groups size d same bigger, same, exactSize, Nat.cast_add, Nat.cast_one]
      exact twoPass_probability_le large d _ _
  · rw [show firstProbability groups size d 0 c a = 0 by simp [firstProbability, same]]
    exact div_nonneg (by norm_num) groupSizePos.le

theorem initial_probability_ge (large : 100000 ≤ 2^n) (d : Word n) {c a : Fin (D+1)}
    (same : groups.groupOf c = groups.groupOf a) (ordinary : (label groups size c).isSome = true) :
    (1 - 1/100000 : ℝ)/groups.size (groups.groupOf c) ≤ firstProbability groups size d 0 c a := by
  cases bigger : extra (n := n) groups (groups.groupOf a) with
  | false =>
    have exactSize : groups.size (groups.groupOf a) = 2^n := by
      rcases size (groups.groupOf a) with h | h
      · exact h
      · have flag := (extra_eq_true_iff (n := n) groups _).mpr h
        simp [bigger] at flag
    rw [firstProbability_initial_small groups size d same bigger, weight, remainingWeight_real_eq,
      same, exactSize]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  | true =>
    have exactSize := (extra_eq_true_iff (n := n) groups _).mp bigger
    rw [firstProbability_initial_large groups size d same bigger, same, exactSize, Nat.cast_add, Nat.cast_one]
    cases hc : label groups size c with
    | none => simp [hc] at ordinary
    | some cWord => exact twoPass_ordinary_probability_ge large d _ cWord

theorem missingGroup_eq_colorVertices (g : Fin groups.count) :
    missingGroup groups old regular g = PaletteGroups.colorVertices old regular (groups.palette g) := by
  ext x
  rw [mem_missingGroup, PaletteGroups.mem_colorVertices, groups.mem_palette]

theorem codegreePotential_group_sum (g : Fin groups.count) (x : V) :
    (∑ y ∈ missingGroup groups old regular g, overlapWeight G x y) =
      (PaletteGroups.codegreeSum old regular (groups.palette g) x : ℝ) := by
  rw [missingGroup_eq_colorVertices, PaletteGroups.codegreeSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases same : x = y
  · subst y
    simp [overlapWeight, PaletteGroups.offDiagonalCodegree]
  · simp [overlapWeight, PaletteGroups.offDiagonalCodegree, same, Ne.symm same]

theorem initial_codegreePotential_le (large : 100000 ≤ 2^n) (d : Word n) (x : V) (c : Fin (D+1))
    (bound : (PaletteGroups.codegreeSum old regular (groups.palette (groups.groupOf c)) x : ℝ) ≤
      (1+1/100000:ℝ)*(groups.size (groups.groupOf c) : ℝ)*D) :
    codegreePotential G (fun y => firstProbability groups size d 0 c (old.missingColor regular y)) x ≤
      (1+1/100000:ℝ)^2 * D := by
  let g := groups.groupOf c
  let N : ℝ := (groups.size g : ℝ)
  let upper : ℝ := (1+1/100000:ℝ)/N
  have Npos : 0 < N :=
    Nat.cast_pos.mpr ((by decide : 0 < 100000).trans_le (large.trans (palette_size_lower groups size _)))
  have restrict :
      codegreePotential G (fun y => firstProbability groups size d 0 c (old.missingColor regular y)) x =
      ∑ y ∈ missingGroup groups old regular g,
        overlapWeight G x y * firstProbability groups size d 0 c (old.missingColor regular y) := by
    unfold codegreePotential
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y _ hy
    have h : g ≠ groups.groupOf (old.missingColor regular y) :=
      fun he => hy ((mem_missingGroup groups old regular).mpr he.symm)
    have eq : firstProbability groups size d 0 c (old.missingColor regular y) = 0 :=
      probability_off_group groups size false d 0 h
    rw [eq, mul_zero]
  calc
    _ = _ := restrict
    _ ≤ (∑ y ∈ missingGroup groups old regular g, overlapWeight G x y) * upper := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (initial_probability_le groups size large d c _) (overlapWeight_nonneg x y)
    _ ≤ ((1+1/100000:ℝ)*N*D)*upper := by
      rw [codegreePotential_group_sum]
      exact mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (1+1/100000:ℝ)^2 * D := by dsimp [upper]; field_simp [Npos.ne']

theorem length_filtered_star_total (g : Fin groups.count) (x : V)
    (same : groups.groupOf (old.missingColor regular x) = g) :
    (∑ v ∈ neighbors G x, (((neighbors G v).erase x).filter
        (fun y => groups.groupOf (old.missingColor regular y) = g)).card) =
      PaletteGroups.codegreeSum old regular (groups.palette g) x := by
  rw [PaletteGroups.codegreeSum_eq_neighbor_excess old regular _ x ((groups.mem_palette _ _).mpr same)]
  apply Finset.sum_congr rfl
  intro v hv
  have vx : x ∈ neighbors G v := (mem_neighbors _ _ _).mpr (G.adj_symm ((mem_neighbors _ _ _).mp hv))
  let full := neighbors G v ∩ PaletteGroups.colorVertices old regular (groups.palette g)
  have xFull : x ∈ full := Finset.mem_inter.mpr
    ⟨vx, (PaletteGroups.mem_colorVertices old regular _ _).mpr ((groups.mem_palette _ _).mpr same)⟩
  have card : ((neighbors G v).erase x).filter
      (fun y => groups.groupOf (old.missingColor regular y) = g) = full.erase x := by
    ext y
    simp [full, Finset.mem_filter, Finset.mem_inter, PaletteGroups.mem_colorVertices,
      groups.mem_palette, and_assoc]
  rw [card, Finset.card_erase_of_mem xFull]
  rfl

theorem initial_occupancy (large : 10^6 ≤ 2^n) (d : Word n) (x : V) (c : Fin (D+1))
    (same : groups.groupOf c = groups.groupOf (old.missingColor regular x))
    (bound : (PaletteGroups.codegreeSum old regular (groups.palette (groups.groupOf c)) x : ℝ) ≤
      (1+1/100000:ℝ)*(groups.size (groups.groupOf c) : ℝ)*D) :
    (0.63210 : ℝ) * D ≤ KempeOccupancy.potential G (neighbors G)
      (fun y => firstProbability groups size d 0 c (old.missingColor regular y)) x := by
  let g := groups.groupOf c
  let p := fun y => firstProbability groups size d 0 c (old.missingColor regular y)
  apply initial_occupancy_ge G regular (large.trans (palette_size_lower groups size g)) p
    (fun y => groups.groupOf (old.missingColor regular y) = g) x
  · exact fun y => (firstProbability_range groups size d 0 c _).1
  · exact fun y => initial_probability_le groups size (by omega) d c _
  · exact fun y outside => probability_off_group groups size false d 0 (Ne.symm outside)
  · have h := congrArg (fun t : Nat => (t : ℝ)) (length_filtered_star_total groups old regular g x same.symm)
    push_cast at h
    exact h.trans_le bound

end
end WeakTotalColoring.WithinGroupPalette
