import WeakTotalColoringMathlib.WithinGroupHalfVectors

namespace WeakTotalColoring.WithinGroupPalette

open BinaryCoordinateMixing WithinGroupKernel
open scoped Classical
noncomputable section

variable {k n : Nat} (groups : PaletteGroups k)
variable (size : ∀ g, groups.size g = 2 ^ n ∨ groups.size g = 2 ^ n + 1)

def probability (second : Bool) (d : Word n) (r : Nat) (c a : Fin k) : ℝ :=
  if second then secondProbability groups size r c a
  else firstProbability groups size d r c a

theorem probability_round (second : Bool) (d : Word n) (i : Fin n) (c a : Fin k) :
    probability groups size second d i.val c a =
      (probability groups size second d (i.val+1) c a +
        probability groups size second d (i.val+1) c (partner groups size second i a))/2 := by
  cases second
  · exact firstProbability_round groups size d i c a
  · exact secondProbability_round groups size i c a

theorem probability_off_group (second : Bool) (d : Word n) (r : Nat) {c a : Fin k}
    (outside : groups.groupOf c ≠ groups.groupOf a) :
    probability groups size second d r c a = 0 := by
  cases second <;> simp [probability, firstProbability, secondProbability, outside]

/-- The vector for one binary target, supported on the indicated group and prefix cell. -/
def binaryVector (g : Fin groups.count) (r : Nat) (target : Word n) (a : Fin k) : ℝ :=
  if groups.groupOf a = g then
    match label groups size a with
    | none => 0
    | some b => ordinaryKernel r target b
  else 0

/-- All ordinary target colors in a large group share this first-pass vector. -/
def complementVector (g : Fin groups.count) (r : Nat) (d : Word n) (a : Fin k) : ℝ :=
  if groups.groupOf a = g then (1 - passKernel r (some d) (label groups size a))*weight n else 0

theorem binaryVector_of_group {g : Fin groups.count} {a : Fin k} {b : Word n}
    (same : groups.groupOf a = g) (lab : label groups size a = some b)
    (r : Nat) (target : Word n) :
    binaryVector groups size g r target a = ordinaryKernel r target b := by
  simp [binaryVector, same, lab]

theorem binaryVector_eq_of_ordinaryKernel_eq {r : Nat} {target other : Word n}
    (same : ordinaryKernel r target = ordinaryKernel r other) (g : Fin groups.count) :
    binaryVector groups size g r target = binaryVector groups size g r other := by
  funext a
  simp only [binaryVector, same]

theorem firstProbability_small_profile (d : Word n) (c : Fin k) (target : Word n)
    (smaller : extra (n := n) groups (groups.groupOf c) = false)
    (labelC : label groups size c = some target) (r : Nat) :
    firstProbability groups size d r c = binaryVector groups size (groups.groupOf c) r target := by
  funext a
  by_cases groupEq : groups.groupOf c = groups.groupOf a
  · have smallerA : extra (n := n) groups (groups.groupOf a) = false := groupEq ▸ smaller
    cases hc : label groups size a <;>
      simp [firstProbability, binaryVector, groupEq, hc, labelC, smallerA, passKernel]
  · simp [firstProbability, binaryVector, groupEq, Ne.symm groupEq]

theorem firstProbability_extra_profile (d : Word n) (c : Fin k)
    (larger : extra (n := n) groups (groups.groupOf c) = true)
    (labelC : label groups size c = none) (r : Nat) :
    firstProbability groups size d r c = binaryVector groups size (groups.groupOf c) r d := by
  funext a
  by_cases groupEq : groups.groupOf c = groups.groupOf a
  · have largerA : extra (n := n) groups (groups.groupOf a) = true := groupEq ▸ larger
    cases hc : label groups size a <;> simp [firstProbability, binaryVector, groupEq, hc, labelC,
      largerA, firstExtraKernel, passKernel]
  · simp [firstProbability, binaryVector, groupEq, Ne.symm groupEq]

theorem firstProbability_complement_profile (d : Word n) (c : Fin k) (target : Word n)
    (larger : extra (n := n) groups (groups.groupOf c) = true)
    (labelC : label groups size c = some target) (r : Nat) :
    firstProbability groups size d r c = complementVector groups size (groups.groupOf c) r d := by
  funext a
  by_cases groupEq : groups.groupOf c = groups.groupOf a
  · have largerA : extra (n := n) groups (groups.groupOf a) = true := groupEq ▸ larger
    simp [firstProbability, complementVector, groupEq, labelC, largerA, firstExtraKernel]
  · simp [firstProbability, complementVector, groupEq, Ne.symm groupEq]

theorem secondProbability_ordinary_profile (c : Fin k) (target : Word n)
    (larger : extra (n := n) groups (groups.groupOf c) = true)
    (labelC : label groups size c = some target) (r : Nat) :
    secondProbability groups size r c = binaryVector groups size (groups.groupOf c) r target := by
  funext a
  by_cases groupEq : groups.groupOf c = groups.groupOf a
  · have largerA : extra (n := n) groups (groups.groupOf a) = true := groupEq ▸ larger
    cases hc : label groups size a <;>
      simp [secondProbability, binaryVector, groupEq, hc, labelC, largerA, passKernel]
  · simp [secondProbability, binaryVector, groupEq, Ne.symm groupEq]

/-- Every target whose probability changes at a moving color is either a
binary target or part of the shared ordinary first-pass vector. -/
theorem probability_varying_profile (second : Bool) (d : Word n) (i : Fin n) (c a : Fin k)
    (varies : probability groups size second d (i.val+1) c a ≠
      probability groups size second d (i.val+1) c (partner groups size second i a)) :
    groups.groupOf c = groups.groupOf a ∧
    ∃ b : Word n, label groups size a = some b ∧
      ((∃ target : Word n, Agree i.val b target ∧
        (ordinaryKernel (i.val+1) target = ordinaryKernel (i.val+1) b ∨
         ordinaryKernel (i.val+1) target = ordinaryKernel (i.val+1) (flipWord i b)) ∧
        ∀ r, probability groups size second d r c = binaryVector groups size (groups.groupOf a) r target) ∨
       (∀ r, probability groups size second d r c = complementVector groups size (groups.groupOf a) r d)) := by
  have moving : partner groups size second i a ≠ a := fun h => varies (by rw [h])
  have groupEq : groups.groupOf c = groups.groupOf a := by
    by_contra outside
    have partnerOutside : groups.groupOf c ≠ groups.groupOf (partner groups size second i a) := by
      rwa [partner_group]
    exact varies ((probability_off_group groups size second d _ outside).trans
      (probability_off_group groups size second d _ partnerOutside).symm)
  cases ha : label groups size a with
  | none => exact False.elim (moving (partner_fixed_of_extraLabel groups size second i a ha))
  | some b =>
    refine ⟨groupEq, b, rfl, ?_⟩
    have nextLabel : label groups size (partner groups size second i a) = some (flipWord i b) := by
      rw [partner_label_of_moves groups size second i a moving, ha]
      rfl
    have useNarrow (t : Word n)
        (profile : ∀ r, probability groups size second d r c = binaryVector groups size (groups.groupOf a) r t) :
        Agree i.val b t ∧
          (ordinaryKernel (i.val+1) t = ordinaryKernel (i.val+1) b ∨
           ordinaryKernel (i.val+1) t = ordinaryKernel (i.val+1) (flipWord i b)) := by
      apply ordinaryKernel_varying_vectors i t b
      simpa only [profile, binaryVector_of_group groups size rfl ha,
        binaryVector_of_group groups size (partner_group groups size second i a) nextLabel] using varies
    cases second with
    | false =>
      cases larger : extra (n := n) groups (groups.groupOf c) with
      | false =>
        have labelSome := label_isSome_of_small groups size c larger
        cases hc : label groups size c with
        | none => simp [hc] at labelSome
        | some target =>
          have profile (r : Nat) : probability groups size false d r c =
              binaryVector groups size (groups.groupOf a) r target := by
            change firstProbability groups size d r c = _
            simpa only [groupEq] using
              firstProbability_small_profile groups size d c target larger hc r
          exact Or.inl ⟨target, (useNarrow target profile).1, (useNarrow target profile).2, profile⟩
      | true =>
        cases hc : label groups size c with
        | none =>
          have profile (r : Nat) : probability groups size false d r c =
              binaryVector groups size (groups.groupOf a) r d := by
            change firstProbability groups size d r c = _
            simpa only [groupEq] using
              firstProbability_extra_profile groups size d c larger hc r
          exact Or.inl ⟨d, (useNarrow d profile).1, (useNarrow d profile).2, profile⟩
        | some target =>
          refine Or.inr fun r => ?_
          change firstProbability groups size d r c = _
          simpa only [groupEq] using
            firstProbability_complement_profile groups size d c target larger hc r
    | true =>
      cases larger : extra (n := n) groups (groups.groupOf c) with
      | false =>
        exact False.elim (moving (secondPartner_fixed_of_small groups size i a (groupEq ▸ larger)))
      | true =>
        cases hc : label groups size c with
        | none =>
          exfalso
          have largeA : extra (n := n) groups (groups.groupOf a) = true := groupEq ▸ larger
          exact varies (by simp [probability, secondProbability, groupEq, largeA, partner_group,
            passKernel, ha, nextLabel, hc])
        | some target =>
          have profile (r : Nat) : probability groups size true d r c =
              binaryVector groups size (groups.groupOf a) r target := by
            change secondProbability groups size r c = _
            simpa only [groupEq] using
              secondProbability_ordinary_profile groups size c target larger hc r
          exact Or.inl ⟨target, (useNarrow target profile).1, (useNarrow target profile).2, profile⟩

end
end WeakTotalColoring.WithinGroupPalette
