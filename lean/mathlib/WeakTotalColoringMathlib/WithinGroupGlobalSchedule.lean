import WeakTotalColoringMathlib.WithinGroupBinarySchedule
import Mathlib.Data.Nat.Init
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel
open scoped Classical BigOperators
noncomputable section

variable {k n : Nat} (groups : PaletteGroups k)
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)

theorem color_eq_of_group_label {a c : Fin k} (sameGroup : groups.groupOf a = groups.groupOf c)
    (sameLabel : label groups size a = label groups size c) : a = c := by
  apply (chart groups size).injective
  rcases hA : chart groups size a with ⟨gA, bA⟩
  rcases hC : chart groups size c with ⟨gC, bC⟩
  have hg : gA = gC := by
    simpa only [← chart_group (size := size), hA, hC] using sameGroup
  subst gC
  let getLabel (s : Σ g : Fin groups.count, Labels n (extra (n := n) groups g)) : Label n := s.2.1
  have hb : bA = bC := Subtype.ext
    ((congrArg getLabel hA).symm.trans (sameLabel.trans (congrArg getLabel hC)))
  subst bC
  rfl

/-- In the first pass a large group uses the final probabilities through the
interchange and second pass. An ordinary group finishes after this pass. -/
def firstProbability (designated : Word n) (r : Nat) (c a : Fin k) : ℝ :=
  if groups.groupOf c = groups.groupOf a then
    if extra (n := n) groups (groups.groupOf a) = true then
      firstExtraKernel designated r (label groups size c) (label groups size a)
    else passKernel r (label groups size c) (label groups size a)
  else 0

/-- In the second pass only groups with an extra color are randomized. -/
def secondProbability (r : Nat) (c a : Fin k) : ℝ :=
  if groups.groupOf c = groups.groupOf a then
    if extra (n := n) groups (groups.groupOf a) = true then
      passKernel r (label groups size c) (label groups size a)
    else if a = c then 1 else 0
  else 0

theorem firstProbability_range (designated : Word n) (r : Nat) (c a : Fin k) :
    0 ≤ firstProbability groups size designated r c a ∧ firstProbability groups size designated r c a ≤ 1 := by
  unfold firstProbability
  split
  · split
    · exact firstExtraKernel_range _ _ _ _
    · exact passKernel_range _ _ _
  · norm_num

theorem secondProbability_range (r : Nat) (c a : Fin k) :
    0 ≤ secondProbability groups size r c a ∧ secondProbability groups size r c a ≤ 1 := by
  unfold secondProbability
  split
  · split
    · exact passKernel_range _ _ _
    · split <;> norm_num
  · norm_num

theorem firstProbability_round (designated : Word n) (i : Fin n) (c a : Fin k) :
    firstProbability groups size designated i.val c a =
      (firstProbability groups size designated (i.val+1) c a +
        firstProbability groups size designated (i.val+1) c (partner groups size false i a))/2 := by
  simp only [firstProbability, partner_group, partner_label, Bool.false_eq_true, false_and, if_false]
  by_cases same : groups.groupOf c = groups.groupOf a
  · by_cases larger : extra (n := n) groups (groups.groupOf a) = true
    · simpa only [if_pos same, if_pos larger] using firstExtraKernel_round designated i
        (label groups size c) (label groups size a)
    · simpa only [if_pos same, if_neg larger] using passKernel_round i
        (label groups size c) (label groups size a)
  · simp [same]

theorem secondProbability_round (i : Fin n) (c a : Fin k) :
    secondProbability groups size i.val c a =
      (secondProbability groups size (i.val+1) c a +
        secondProbability groups size (i.val+1) c (partner groups size true i a))/2 := by
  by_cases same : groups.groupOf c = groups.groupOf a
  · cases h : extra (n := n) groups (groups.groupOf a) with
    | false =>
      have fixed : partner groups size true i a = a :=
        color_eq_of_group_label groups size (partner_group groups size true i a)
          (by simp [partner_label, h])
      rw [fixed]
      simp only [secondProbability, if_pos same, h, Bool.false_eq_true, if_false]
      ring
    | true =>
      simp only [secondProbability, partner_group, partner_label, same, h,
        Bool.true_eq_false, and_false, if_false, if_true]
      exact passKernel_round i (label groups size c) (label groups size a)
  · simp [secondProbability, partner_group, same]

theorem color_label_eq_iff {a c : Fin k} (same : groups.groupOf c = groups.groupOf a) :
    label groups size a = label groups size c ↔ a = c :=
  ⟨color_eq_of_group_label groups size same.symm, congrArg (label groups size)⟩

theorem secondProbability_terminal (c a : Fin k) :
    secondProbability groups size n c a = if a = c then 1 else 0 := by
  by_cases same : groups.groupOf c = groups.groupOf a
  · simp [secondProbability, same, passKernel_terminal, color_label_eq_iff groups size same]
  · have distinct : a ≠ c := fun h => same ((congrArg groups.groupOf h).symm)
    simp [secondProbability, same, distinct]

theorem firstProbability_end (designated : Word n) (c a : Fin k) :
    firstProbability groups size designated n c a =
      secondProbability groups size 0 c (interchange groups size designated a) := by
  by_cases same : groups.groupOf c = groups.groupOf a
  · by_cases larger : extra (n := n) groups (groups.groupOf a) = true
    · simp [firstProbability, secondProbability, same, larger, interchange_group, interchange_label,
        firstExtraKernel_end]
    · have fixed : interchange groups size designated a = a :=
        color_eq_of_group_label groups size (interchange_group groups size designated a)
          (by simp [interchange_label, larger])
      rw [fixed]
      simp [firstProbability, secondProbability, same, larger, passKernel_terminal,
        color_label_eq_iff groups size same]
  · simp [firstProbability, secondProbability, interchange_group, same]

private theorem sum_average_one (f g : Fin k → ℝ)
    (hf : (∑ c, f c) = 1) (hg : (∑ c, g c) = 1) :
    (∑ c, (f c + g c)/2) = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hf, hg]
  norm_num

theorem secondProbability_sum (r : Nat) (beforeEnd : r ≤ n) (a : Fin k) :
    (∑ c, secondProbability groups size r c a) = 1 := by
  revert a
  refine Nat.decreasingInduction (motive := fun r _ => ∀ a : Fin k,
    (∑ c, secondProbability groups size r c a) = 1) ?_ ?_ beforeEnd
  · intro s hs ih a
    let i : Fin n := ⟨s, hs⟩
    calc
      _ = ∑ c, (secondProbability groups size (s+1) c a +
          secondProbability groups size (s+1) c (partner groups size true i a))/2 :=
        Finset.sum_congr rfl (fun c _ => secondProbability_round groups size i c a)
      _ = 1 := sum_average_one _ _ (ih a) (ih (partner groups size true i a))
  · intro a
    simp_rw [secondProbability_terminal, eq_comm (a := a)]
    simp

theorem firstProbability_sum (designated : Word n) (r : Nat) (beforeEnd : r ≤ n) (a : Fin k) :
    (∑ c, firstProbability groups size designated r c a) = 1 := by
  revert a
  refine Nat.decreasingInduction (motive := fun r _ => ∀ a : Fin k,
    (∑ c, firstProbability groups size designated r c a) = 1) ?_ ?_ beforeEnd
  · intro s hs ih a
    let i : Fin n := ⟨s, hs⟩
    calc
      _ = ∑ c, (firstProbability groups size designated (s+1) c a +
          firstProbability groups size designated (s+1) c (partner groups size false i a))/2 :=
        Finset.sum_congr rfl (fun c _ => firstProbability_round groups size designated i c a)
      _ = 1 := sum_average_one _ _ (ih a) (ih (partner groups size false i a))
  · intro a
    simp_rw [firstProbability_end]
    exact secondProbability_sum groups size 0 (Nat.zero_le n) _

theorem firstProbability_initial_large (designated : Word n) {c a : Fin k}
    (same : groups.groupOf c = groups.groupOf a)
    (larger : extra (n := n) groups (groups.groupOf a) = true) :
    firstProbability groups size designated 0 c a =
      (massAt (twoPass designated (label groups size a)) (label groups size c) : ℝ) := by
  simp only [firstProbability, if_pos same, if_pos larger, firstExtraKernel_initial]

theorem firstProbability_initial_small (designated : Word n) {c a : Fin k}
    (same : groups.groupOf c = groups.groupOf a)
    (smaller : extra (n := n) groups (groups.groupOf a) = false) :
    firstProbability groups size designated 0 c a = weight n := by
  have aSome := label_isSome_of_small groups size a smaller
  have cSome := label_isSome_of_small groups size c (by rwa [same])
  cases ha : label groups size a with
  | none => simp [ha] at aSome
  | some aWord =>
    cases hc : label groups size c with
    | none => simp [hc] at cSome
    | some cWord =>
      simp [firstProbability, same, smaller, ha, hc, passKernel, ordinaryKernel_initial]

/-- Apply the deterministic interchange to the current edge coloring. -/
def interchangePerm (designated : Word n) : Equiv.Perm (Fin k) where
  toFun := interchange groups size designated
  invFun := interchange groups size designated
  left_inv := interchange_involutive groups size designated
  right_inv := interchange_involutive groups size designated

end
end WeakTotalColoring.WithinGroupPalette
