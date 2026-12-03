import WeakTotalColoringMathlib.PaletteDepthSchedule
import WeakTotalColoringMathlib.PaletteSplitGeometry

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open GraphFinsets PaletteAveraging

universe u

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (regular : G.Regular D) {groups : PaletteGroups (D+1)} {d R : ℕ}
    (plan : DepthAverages groups d R)

namespace DepthAverages

def linearForecast
    (parent : V → groups.Parent d) (sideSize : groups.Parent d → Bool → ℝ)
    (current : EdgeColoring G (Fin (D+1))) (t : ℕ) (which : Bool) (r : V × Bool) : ℝ :=
  ∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize (splitWeights G D which) r y *
    (plan.probability t r.2 (current.missingColor regular y) : ℝ)

def pairForecast (parent : V → groups.Parent d) (sideSize : groups.Parent d → Bool → ℝ)
    (current : EdgeColoring G (Fin (D+1))) (t : ℕ) (v : V) : ℝ :=
  ∑ q ∈ (splitPairs G parent (groups.parentActive d) v).product (Finset.univ : Finset Bool),
    pairCoeff D parent sideSize q *
      ((plan.probability t q.2 (current.missingColor regular q.1.1) : ℝ) *
       (plan.probability t q.2 (current.missingColor regular q.1.2) : ℝ))

omit [DecidableEq V] in
private theorem priorProbability_eq (current : EdgeColoring G (Fin (D+1))) (t : ℕ) (ht : t < R) (b : Bool) (x : V) :
    priorValue current regular (plan.partner t) (fun c => (plan.probability t b c : ℝ)) x =
      (plan.probability (t+1) b (current.missingColor regular x) : ℝ) := by
  rw [plan.probability_step t ht b]
  push_cast
  simp only [priorValue, bitValue, Bool.false_eq_true, if_false, if_true]
  ring

theorem recolor_preserves_parent (current : EdgeColoring G (Fin (D+1))) (t : ℕ)
    (bits : Coin (G := G) (D := D) → Bool) (x : V) :
    groups.parentOf d ((KempeRound.recolor current (plan.partner t) (plan.partner_involutive t) bits).missingColor regular x) =
      groups.parentOf d (current.missingColor regular x) := by
  have h := KempeRound.recolor_missingColor current (plan.partner t)
    (fun c => plan.partner_involutive t c) bits regular x
  rw [h]
  unfold KempeRound.applyColor
  split
  · exact plan.partner_preserves_group _ _
  · rfl

/-- Run the interval's chosen pairings in reverse. Each step preserves
the parent palette and adds only the single-round error. -/
theorem exists_coloring_after_depth
    (parent : V → groups.Parent d) (parentSize : groups.Parent d → ℝ) (sideSize : groups.Parent d → Bool → ℝ)
    (hD : 0 < D) (s : ℝ) (sLarge : 400 ≤ s) (positive : ∀ a b, 0 < sideSize a b)
    (largeParent : ∀ a, groups.parentActive d a → s ≤ parentSize a)
    (largeSide : ∀ a, groups.parentActive d a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (rowMass : ∀ b x, groups.parentActive d (parent x) →
      (∑ y ∈ sameParent G parent x, splitWeights G D b x y) ≤ 2 * parentSize (parent x))
    (codegreeMass : ∀ x, groups.parentActive d (parent x) →
      (∑ v ∈ neighbors G x, ((otherLeaves G parent v x).card : ℝ)) ≤ 2 * (D : ℝ) * parentSize (parent x))
    (pairMass : ∀ v, parentPairMass G D parent (groups.parentActive d) parentSize v ≤ 2)
    (t : ℕ) (within : t ≤ R) (current : EdgeColoring G (Fin (D+1)))
    (stable : ∀ x, groups.parentOf d (current.missingColor regular x) = parent x) :
    ∃ final : EdgeColoring G (Fin (D+1)),
      (∀ x, groups.parentOf d (final.missingColor regular x) = parent x) ∧
      (∀ b r, groups.parentActive d (parent r.1) →
        |plan.linearForecast regular parent sideSize final 0 b r -
          plan.linearForecast regular parent sideSize current t b r| ≤
          (t : ℝ) * DyadicLayers.unconditionedThreshold 10000 (100 / s)) ∧
      ∀ v, |plan.pairForecast regular parent sideSize final 0 v -
        plan.pairForecast regular parent sideSize current t v| ≤
        (t : ℝ) * (DyadicLayers.unconditionedThreshold 10000 (100 / s) + 2 / s) := by
  let E := DyadicLayers.unconditionedThreshold 10000 (100 / s)
  induction t generalizing current with
  | zero =>
    refine ⟨current, stable, ?_, ?_⟩
    · intro b r _
      simp
    · intro v
      simp
  | succ t ih =>
    have ht : t < R := Nat.lt_of_succ_le within
    let after (b : Bool) (c : Fin (D+1)) := (plan.probability t b c : ℝ)
    have hUnit (b : Bool) (c : Fin (D+1)) : 0 ≤ after b c ∧ after b c ≤ 1 := by
      have h := plan.probability_unit t b c
      change 0 ≤ (plan.probability t b c : ℝ) ∧ (plan.probability t b c : ℝ) ≤ 1
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hWeight (b : Bool) (x y : V) : 0 ≤ splitWeights G D b x y ∧ splitWeights G D b x y ≤ 1 := by
      cases b
      · exact codegreeWeight_unit regular hD x y
      · exact adjacencyWeight_unit x y
    have hSymm (b : Bool) (x y : V) : splitWeights G D b x y = splitWeights G D b y x := by
      cases b
      · exact codegreeWeight_symm x y
      · exact adjacencyWeight_symm x y
    obtain ⟨bits, hLin, hPair⟩ := exists_joint_split_round current regular (plan.partner t) parent
      (groups.parentActive d) parentSize sideSize hD (plan.partner_involutive t) after hUnit s sLarge positive
      largeParent largeSide (splitWeights G D) hWeight hSymm rowMass codegreeMass pairMass
    let next := KempeRound.recolor current (plan.partner t) (plan.partner_involutive t) bits
    have hStable (x : V) : groups.parentOf d (next.missingColor regular x) = parent x :=
      (plan.recolor_preserves_parent regular current t bits x).trans (stable x)
    obtain ⟨final, hFinal, hFinalLin, hFinalPair⟩ := ih (Nat.le_of_lt ht) next hStable
    refine ⟨final,hFinal,?_,?_⟩
    · intro b r hr
      have hStep : |plan.linearForecast regular parent sideSize next t b r -
          plan.linearForecast regular parent sideSize current (t+1) b r| ≤ E := by
        have h := hLin b r hr
        unfold linearStatistic linearPrior at h
        simp only [after, plan.priorProbability_eq regular current t ht,
          nextValue_eq_recolor current regular (plan.partner t) (plan.partner_involutive t)] at h
        exact h
      have hRest := hFinalLin b r hr
      have hTri := abs_sub_le (plan.linearForecast regular parent sideSize final 0 b r)
        (plan.linearForecast regular parent sideSize next t b r)
        (plan.linearForecast regular parent sideSize current (t+1) b r)
      change _ ≤ ((t+1 : ℕ) : ℝ) * E
      push_cast
      linarith only [hStep,hRest,hTri]
    · intro v
      have hStep : |plan.pairForecast regular parent sideSize next t v -
          plan.pairForecast regular parent sideSize current (t+1) v| ≤ E + 2 / s := by
        have h := hPair v
        unfold pairStatistic pairPrior at h
        simp only [after, plan.priorProbability_eq regular current t ht,
          nextValue_eq_recolor current regular (plan.partner t) (plan.partner_involutive t)] at h
        exact h
      have hRest := hFinalPair v
      have hTri := abs_sub_le (plan.pairForecast regular parent sideSize final 0 v)
        (plan.pairForecast regular parent sideSize next t v)
        (plan.pairForecast regular parent sideSize current (t+1) v)
      change _ ≤ ((t+1 : ℕ) : ℝ) * (E + 2/s)
      push_cast
      linarith only [hStep,hRest,hTri]

end DepthAverages
end
end WeakTotalColoring.PaletteGroups
