import WeakTotalColoringMathlib.RainbowHostSparsification
import WeakTotalColoringMathlib.SequentialMatchingAfterCleanup

namespace WeakTotalColoring.ConflictCleanup

open Talagrand.NibbleConcentration
open scoped Classical
noncomputable section

universe u v
variable {n : Nat} {Slot : Type u} {Test : Type v}
variable (H : MultiHypergraph Slot (Fin n))

def plainSample (bits : Fin n → Bool) (slotCap : Nat) : ConflictCleanup H where
  conflict := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩
  sampled := bits
  degreeLimit := slotCap
  conflictLimit := 0
  heavyLimit := 0
  mixedLimit := 2

private theorem degreeEq (bits : Fin n → Bool) (s : Slot) :
    slotDegree (H := H) bits s = (H.restrictItems bits).degree s := by
  rw [H.restrict_degree]
  rfl

private theorem codegreeEq (bits : Fin n → Bool) (s t : Slot) :
    slotCodegree (H := H) bits s t = (H.restrictItems bits).codegree s t := by
  rw [H.restrict_codegree]
  rfl

theorem plainSample_kept (bits : Fin n → Bool) (slotCap : Nat)
    (degrees : ∀ s, (H.restrictItems bits).degree s ≤ slotCap)
    (codegrees : ∀ {s t}, s ≠ t → H.codegree s t ≤ 2) : (plainSample H bits slotCap).kept = bits := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [kept_iff]
  constructor
  · exact fun h => h.1
  · refine fun hit => ⟨hit, fun marked => ?_⟩
    cases marked with
    | degree atSlot big =>
      rename_i s
      have size : slotDegree (H := H) bits s ≤ slotCap := by rw [degreeEq]; exact degrees s
      exact (not_lt_of_ge size) big
    | conflict big =>
      change (0 : Nat) < (H.items.filter fun j => bits j && false).length at big
      simp at big
    | partners _ large =>
      obtain ⟨_, together⟩ := large
      change (0 : Nat) < (H.items.filter fun _ => false).length at together
      simp at together
    | heavyOther _ _ _ heavy =>
      change (0 : Nat) < (H.items.filter fun _ => false).length at heavy
      simp at heavy
    | @mixed s _ bad =>
      change (2 : Nat) < (H.items.filter fun j => bits j && (false && H.contains j s)).length at bad
      simp at bad
    | shortCycle positive cycle _ _ edges _ _ _ =>
      exact Bool.noConfusion (edges.2 ⟨0, positive⟩)
    | @codegree s t distinct _ _ big =>
      have bound : slotCodegree (H := H) bits s t ≤ 2 := by
        rw [codegreeEq]
        exact (H.restrict_codegree_le bits s t).trans (codegrees distinct)
      exact (not_lt_of_ge bound) big

/-- A conflict-free sparse sample and a checked row-by-row schedule
produce near-perfect target coverage. No target slot in a test is
filled when its sampled degree already exceeds the lower cutoff. -/
theorem matching_of_plain_sample {k d rowSize multiplicity : Nat} (zero : Fin k) (d0 : 0 < d)
    {γ : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1)
    (uniform : H.IsUniform k) (codegrees : ∀ {s t}, s ≠ t → H.codegree s t ≤ 2)
    (tests : List Test) (testsDistinct : tests.Nodup) (row : Test → List Slot)
    (size : ∀ t ∈ tests, (row t).length ≤ rowSize) (distinct : ∀ t ∈ tests, (row t).Nodup)
    (times : ∀ s, (testsAtSlot tests row s).length ≤ multiplicity)
    (bits : Fin n → Bool)
    (degreeCap : ∀ s, (H.restrictItems bits).degree s ≤ ⌊(1+γ/2)*(d : ℝ)⌋₊)
    (targetDegree : ∀ t ∈ tests, ∀ s ∈ row t, ⌈(1-γ/2)*(d : ℝ)⌉₊ ≤ (H.restrictItems bits).degree s)
    (plan : SequentialPlan k 2 (k * ⌊(1+γ/2)*(d : ℝ)⌋₊) rowSize ⌊(1+γ/2)*(d : ℝ)⌋₊ multiplicity)
    (initialHeight : plan.h 0 = (d : Rat)) (initialGamma : plan.gamma 0 = γ) (initialWidth : 0 ≤ plan.w 0) :
    ∃ chosen : List (Fin n), H.IsMatching chosen ∧
      ∀ t ∈ tests, (H.uncoveredIn chosen (row t) : ℝ) ≤
        (1 - (plan.epsilon : ℝ)/2) ^ plan.rounds * ((row t).length : ℝ) +
          plan.error / ((plan.epsilon : ℝ)/2) := by
  let sample := plainSample H bits ⌊(1+γ/2)*(d : ℝ)⌋₊
  obtain ⟨chosen, matching, _, coverage⟩ := matching_after_cleanup_sequential zero d0 γ0 γ1 H sample
    tests testsDistinct row uniform (fun _ _ impossible => Bool.noConfusion impossible) rfl size distinct times
    plan initialHeight initialGamma
    (by
      have h : 0 ≤ (plan.w 0 : ℝ) := by exact_mod_cast initialWidth
      change ((0 : Nat) : ℝ) ≤ (plan.w 0 : ℝ) * (d : ℝ)
      rw [Nat.cast_zero]
      exact mul_nonneg h (Nat.cast_nonneg _))
  refine ⟨chosen, matching, fun t ht => ?_⟩
  have noLow : lowSlotCount H (row t) ⌈(1-γ/2)*(d : ℝ)⌉₊ sample.kept = 0 := by
    unfold lowSlotCount
    have kept := plainSample_kept H bits ⌊(1+γ/2)*(d : ℝ)⌋₊ degreeCap @codegrees
    rw [← List.countP_eq_length_filter, List.countP_eq_zero]
    intro s hs
    change sample.kept = bits at kept
    rw [kept, degreeEq]
    exact fun h => (not_lt_of_ge (targetDegree t ht s hs)) (of_decide_eq_true h)
  simpa [noLow] using coverage t ht

end
end WeakTotalColoring.ConflictCleanup
