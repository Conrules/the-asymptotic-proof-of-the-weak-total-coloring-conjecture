import WeakTotalColoringMathlib.WithinGroupGlobalSchedule

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel
open scoped Classical
noncomputable section

variable {n : Nat}

theorem agree_symm {r : Nat} {a c : Word n} (h : Agree r a c) : Agree r c a :=
  fun i hi => (h i hi).symm

theorem agree_trans {r : Nat} {a b c : Word n} (ab : Agree r a b) (bc : Agree r b c) : Agree r a c :=
  fun i hi => (ab i hi).trans (bc i hi)

theorem ordinaryKernel_eq_of_agree {r : Nat} {a c : Word n} (agrees : Agree r a c) :
    ordinaryKernel r a = ordinaryKernel r c := by
  funext b
  simp only [ordinaryKernel]
  exact if_congr ⟨fun h => agree_trans h agrees, fun h => agree_trans h (agree_symm agrees)⟩ rfl rfl

/-- A varying binary target vector uses one of the two current halves. -/
theorem ordinaryKernel_varying_vectors (i : Fin n) (c a : Word n)
    (varies : ordinaryKernel (i.val+1) c a ≠ ordinaryKernel (i.val+1) c (flipWord i a)) :
    Agree i.val a c ∧
      (ordinaryKernel (i.val+1) c = ordinaryKernel (i.val+1) a ∨
      ordinaryKernel (i.val+1) c = ordinaryKernel (i.val+1) (flipWord i a)) := by
  have agrees : Agree i.val a c := by
    by_contra outside
    have first := fun h => outside ((agree_succ i a c).mp h).1
    have other := fun h => outside ((agree_succ_flip i a c).mp h).1
    exact varies (by simp only [ordinaryKernel, if_neg first, if_neg other])
  refine ⟨agrees, ?_⟩
  by_cases same : a i = c i
  · exact Or.inl (ordinaryKernel_eq_of_agree (agree_symm ((agree_succ i a c).mpr ⟨agrees,same⟩)))
  · exact Or.inr (ordinaryKernel_eq_of_agree (agree_symm ((agree_succ_flip i a c).mpr ⟨agrees,same⟩)))

/-- The number of ordinary colors in the parent cell of this round. -/
def width (i : Fin n) : ℝ := ((2^(n-i.val) : Nat) : ℝ)

theorem width_one (i : Fin n) : 1 ≤ width i := by
  unfold width
  exact_mod_cast Nat.one_le_pow (n-i.val) 2 (by decide)

theorem weight_eq_inv_width (i : Fin n) : weight (n-i.val) = 1/width i :=
  remainingWeight_real_eq _

theorem nextWeight_eq_two_div (i : Fin n) : weight (n-(i.val+1)) = 2/width i := by
  have h := weight_halve i
  rw [weight_eq_inv_width] at h
  linarith only [h, show (2 : ℝ)/width i = 2*(1/width i) by ring]

theorem ordinaryKernel_swing (i : Fin n) (c a : Word n) :
    |ordinaryKernel (i.val+1) c a - ordinaryKernel (i.val+1) c (flipWord i a)| ≤ 2/width i := by
  have nonnegative := (weight_pos (n-(i.val+1))).le
  rw [← nextWeight_eq_two_div i]
  by_cases first : Agree (i.val+1) a c <;> by_cases other : Agree (i.val+1) (flipWord i a) c <;>
    simp only [ordinaryKernel, first, other, if_true, if_false, sub_self, sub_zero, zero_sub,
      abs_zero, abs_neg, abs_of_nonneg nonnegative, le_refl, nonnegative]

variable {k : Nat} (groups : PaletteGroups k)
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)

theorem partner_fixed_of_extraLabel (second : Bool) (i : Fin n) (a : Fin k)
    (noOrdinary : label groups size a = none) :
    partner groups size second i a = a := by
  apply color_eq_of_group_label groups size (partner_group groups size second i a)
  simp [partner_label, noOrdinary]

theorem secondPartner_fixed_of_small (i : Fin n) (a : Fin k)
    (smaller : extra (n := n) groups (groups.groupOf a) = false) :
    partner groups size true i a = a :=
  color_eq_of_group_label groups size (partner_group groups size true i a)
    (by simp [partner_label, smaller])

theorem partner_label_of_moves (second : Bool) (i : Fin n) (a : Fin k)
    (moves : partner groups size second i a ≠ a) :
    label groups size (partner groups size second i a) = flipLabel i (label groups size a) := by
  rw [partner_label]
  split
  · rename_i excluded
    obtain ⟨rfl, smaller⟩ := excluded
    exact False.elim (moves (secondPartner_fixed_of_small groups size i a smaller))
  · rfl

end
end WeakTotalColoring.WithinGroupPalette
