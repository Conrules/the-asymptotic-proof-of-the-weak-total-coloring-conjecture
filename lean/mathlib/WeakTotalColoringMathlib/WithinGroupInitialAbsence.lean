import WeakTotalColoringMathlib.WithinGroupInitialBounds

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel OldColoringBasic GraphFinsets AbsentColorPotential
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D : Nat} {V : Type u} {G : Graph V} [DecidableEq V]
variable (groups : PaletteGroups (D+1))
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)
variable (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

theorem sum_palette_sizes : (∑ g, groups.size g) = D+1 := by
  have h := Fintype.card_congr groups.color
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

theorem groupNeighbor_eq_filter (g : Fin groups.count) (v : V) :
    (neighbors G v ∩ PaletteGroups.colorVertices old regular (groups.palette g)) =
      (neighbors G v).filter (fun y => groups.groupOf (old.missingColor regular y) = g) := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_filter, PaletteGroups.mem_colorVertices, groups.mem_palette]

theorem sum_groupNeighbor (v : V) :
    (∑ g, PaletteGroups.neighborCount old regular (groups.palette g) v) = D := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun y : V => groups.groupOf (old.missingColor regular y))
    (s := neighbors G v) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have total := (neighbors_card G v).trans (regular v)
  calc
    _ = ∑ g, ((neighbors G v).filter (fun y => groups.groupOf (old.missingColor regular y) = g)).card :=
      Finset.sum_congr rfl fun g _ => by rw [PaletteGroups.neighborCount, groupNeighbor_eq_filter]
    _ = _ := h.symm.trans total

def distinguished : Finset (Fin (D+1)) :=
  Finset.univ.filter (fun c => label groups size c = none)

theorem distinguished_count_le (large : 10^6 ≤ 2^n) :
    ((distinguished groups size).card : ℝ) ≤ ((D : ℝ)+1)/10^6 := by
  have injective : Set.InjOn groups.groupOf (↑(distinguished groups size) : Set (Fin (D+1))) := by
    intro a ha c hc same
    have ha' := (Finset.mem_filter.mp ha).2
    have hc' := (Finset.mem_filter.mp hc).2
    exact color_eq_of_group_label groups size same (ha'.trans hc'.symm)
  have count : (distinguished groups size).card ≤ groups.count := by
    rw [← Finset.card_image_of_injOn injective]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have total : groups.count * 10^6 ≤ D+1 := by
    calc
      _ = ∑ _ : Fin groups.count, (10^6 : Nat) := by simp
      _ ≤ ∑ g, groups.size g := Finset.sum_le_sum fun g _ => large.trans (palette_size_lower groups size g)
      _ = _ := sum_palette_sizes groups
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^6)).mpr
  exact_mod_cast (Nat.mul_le_mul_right (10^6) count).trans total

private theorem sum_by_palette (f : Fin groups.count → ℝ) :
    (∑ c : Fin (D+1), f (groups.groupOf c)) = ∑ g, (groups.size g : ℝ)*f g := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := groups.groupOf)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro g _
  have fiber : (Finset.univ.filter (fun c => groups.groupOf c = g)) = groups.palette g := by
    ext c
    simp [groups.mem_palette]
  rw [fiber]
  calc
    _ = ∑ _ ∈ groups.palette g, f g := Finset.sum_congr rfl fun c hc => by rw [(groups.mem_palette _ _).mp hc]
    _ = _ := by simp [groups.palette_card]

theorem orderedLeafPairs_real (g : Fin groups.count) (v : V) :
    let load : ℝ := PaletteGroups.neighborCount old regular (groups.palette g) v
    ((PaletteGroups.orderedLeafPairs old regular (groups.palette g) v).card : ℝ) = load*(load-1) := by
  let load := PaletteGroups.neighborCount old regular (groups.palette g) v
  rw [PaletteGroups.orderedLeafPairs_card]
  change ((load*(load-1) : Nat) : ℝ) = (load:ℝ)*((load:ℝ)-1)
  by_cases empty : load = 0
  · simp [empty]
  · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ load), Nat.cast_one]

/-- Initialize the absence statistic with the group count and pair-load
estimates from the splitting stage. -/
theorem initial_absence (large : 10^6 ≤ 2^n) (degree : 10^6 ≤ D) (d : Word n) (v : V)
    (pairs : (∑ g, ((PaletteGroups.orderedLeafPairs old regular (groups.palette g) v).card : ℝ) /
        groups.size g) ≤ (1 + 1/100000 : ℝ)*D) :
    KempeAbsence.potential (G := G) (fun c y => firstProbability groups size d 0 c (old.missingColor regular y)) v ≤
      0.607*D := by
  let load (g : Fin groups.count) : ℝ := PaletteGroups.neighborCount old regular (groups.palette g) v
  let p (c : Fin (D+1)) (y : V) := firstProbability groups size d 0 c (old.missingColor regular y)
  let term (g : Fin groups.count) := Real.exp (-initialRate * (load g/groups.size g))
  have perColor (c : Fin (D+1)) :
      (∏ y ∈ neighbors G v, Real.sqrt (1-p c y)) ≤ term (groups.groupOf c) +
        if c ∈ distinguished groups size then 1 else 0 := by
    let g := groups.groupOf c
    have pRange (y : V) := firstProbability_range groups size d 0 c (old.missingColor regular y)
    by_cases special : c ∈ distinguished groups size
    · rw [if_pos special]
      refine (Finset.prod_le_one (fun y _ => Real.sqrt_nonneg _) (fun y _ => ?_)).trans ?_
      · exact (Real.sqrt_le_sqrt (by linarith [(pRange y).1])).trans_eq Real.sqrt_one
      · linarith [(Real.exp_pos (-initialRate * (load g/groups.size g))).le]
    · rw [if_neg special, add_zero]
      have ordinary : (label groups size c).isSome = true := by
        cases hc : label groups size c
        · exfalso
          exact special (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        · rfl
      let leaves := neighbors G v
      have product : (∏ y ∈ leaves, Real.sqrt (1-p c y)) ≤ Real.exp (-(∑ y ∈ leaves, p c y)/2) := by
        rw [← Finset.prod_coe_sort leaves (fun y => Real.sqrt (1-p c y)), ← Finset.sum_coe_sort leaves (p c)]
        exact absence_product_le_exp (A := leaves) (fun y => p c y) (fun y => (pRange (y : V)).2)
      let groupLeaves := leaves ∩ PaletteGroups.colorVertices old regular (groups.palette g)
      have lower : load g*((1-1/100000:ℝ)/groups.size g) ≤ ∑ y ∈ leaves, p c y := by
        calc
          _ = ∑ _ ∈ groupLeaves, ((1-1/100000:ℝ)/groups.size g) := by
            simp [groupLeaves, leaves, load, g, PaletteGroups.neighborCount]
          _ ≤ ∑ y ∈ groupLeaves, p c y := Finset.sum_le_sum fun y hy =>
            initial_probability_ge groups size (by omega) d
              ((groups.mem_palette _ _).mp ((PaletteGroups.mem_colorVertices old regular _ _).mp
                (Finset.mem_inter.mp hy).2)).symm ordinary
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun y _ _ => (pRange y).1)
      apply product.trans
      apply Real.exp_le_exp.mpr
      change -(∑ y ∈ leaves, p c y)/2 ≤ -initialRate*(load g/groups.size g)
      calc
        _ ≤ -(load g*((1-1/100000:ℝ)/groups.size g))/2 := by linarith only [lower]
        _ = _ := by unfold initialRate; ring
  have counted : (∑ c : Fin (D+1), if c ∈ distinguished groups size then (1 : ℝ) else 0) =
      ((distinguished groups size).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have actualPairs : (∑ g, load g*(load g-1)/groups.size g) ≤ (1 + 1/100000 : ℝ)*D := by
    refine (Finset.sum_congr rfl fun g _ => ?_).le.trans pairs
    exact congrArg (· / (groups.size g : ℝ)) (orderedLeafPairs_real groups old regular g v).symm
  have numeric := initial_profile_upper (Finset.univ : Finset (Fin groups.count))
    (fun g => (groups.size g : ℝ)) load (D : ℝ) ((distinguished groups size).card : ℝ)
    (by exact_mod_cast degree) (distinguished_count_le groups size large)
    (fun g _ => by exact_mod_cast large.trans (palette_size_lower groups size g))
    (fun g _ => by dsimp [load]; positivity)
    (by exact_mod_cast sum_palette_sizes groups)
    (by dsimp [load]; exact_mod_cast sum_groupNeighbor groups old regular v) actualPairs
  unfold KempeAbsence.potential
  calc
    _ ≤ ∑ c : Fin (D+1), (term (groups.groupOf c) + if c ∈ distinguished groups size then 1 else 0) :=
      Finset.sum_le_sum fun c _ => perColor c
    _ = ((distinguished groups size).card : ℝ) + ∑ g, (groups.size g : ℝ)*term g := by
      rw [Finset.sum_add_distrib, counted, sum_by_palette]
      exact add_comm _ _
    _ ≤ _ := numeric

end
end WeakTotalColoring.WithinGroupPalette
