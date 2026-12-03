import WeakTotalColoringMathlib.FiniteExceptionalExposure

namespace WeakTotalColoring
namespace AdaptiveExposure

universe u

noncomputable section
open scoped BigOperators Classical

variable {n : ℕ} {domain : Fin n → Type u}

/-- The number of differing coordinates, expressed as a rational number for the finite law. -/
def hammingDistance (a b : Outcome domain) : Rat :=
  ∑ i : Fin n, if a i = b i then 0 else 1

@[simp] theorem hammingDistance_self (a : Outcome domain) : hammingDistance a a = 0 := by
  simp [hammingDistance]

theorem hammingDistance_nonneg (a b : Outcome domain) : 0 ≤ hammingDistance a b := by
  unfold hammingDistance
  apply Finset.sum_nonneg
  intro i _
  split <;> norm_num

theorem hammingDistance_le_of_agree_off (i : Fin n) (a b p : Outcome domain)
    (hab : ∀ j, j ≠ i → a j = b j) : hammingDistance a p ≤ hammingDistance b p + 1 := by
  calc
    hammingDistance a p ≤ ∑ j : Fin n,
        ((if b j = p j then 0 else 1) + (if j = i then 1 else 0) : Rat) := by
      unfold hammingDistance
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · by_cases ha : a j = p j <;> by_cases hb : b j = p j <;> norm_num [hj, ha, hb]
      · rw [hab j hj]
        simp [hj]
    _ = hammingDistance b p + 1 := by
      rw [Finset.sum_add_distrib]
      simp [hammingDistance]

private def envelope (points : List (Outcome domain)) (X : Outcome domain → Rat)
    (M K : Rat) (a : Outcome domain) : Rat :=
  points.foldr (fun b bound => min (X b + K * hammingDistance a b) bound) M

private theorem le_envelope (points : List (Outcome domain)) (X : Outcome domain → Rat)
    (M K : Rat) (a : Outcome domain) {r : Rat} (hBase : r ≤ M)
    (hPoint : ∀ b ∈ points, r ≤ X b + K * hammingDistance a b) : r ≤ envelope points X M K a := by
  induction points with
  | nil => exact hBase
  | cons b points ih =>
    exact le_min (hPoint b List.mem_cons_self) (ih fun c hc => hPoint c (List.mem_cons_of_mem b hc))

private theorem envelope_le_cap (points : List (Outcome domain)) (X : Outcome domain → Rat)
    (M K : Rat) (a : Outcome domain) : envelope points X M K a ≤ M := by
  induction points with
  | nil => exact le_rfl
  | cons b points ih => exact (min_le_right _ _).trans ih

private theorem envelope_le_candidate (points : List (Outcome domain)) (X : Outcome domain → Rat)
    (M K : Rat) (a b : Outcome domain) (hb : b ∈ points) :
    envelope points X M K a ≤ X b + K * hammingDistance a b := by
  induction points with
  | nil => simp at hb
  | cons c points ih =>
    rcases List.mem_cons.mp hb with heq | hRest
    · subst c
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hRest)

private theorem envelope_oscillates (points : List (Outcome domain)) (X : Outcome domain → Rat)
    (M K : Rat) (hK : 0 ≤ K) : OscillatesBy (envelope points X M K) K := by
  intro i a b hab
  induction points with
  | nil =>
    change M ≤ M + K
    linarith
  | cons p points ih =>
    have hDist := mul_le_mul_of_nonneg_left (hammingDistance_le_of_agree_off i a b p hab) hK
    have hCandidate : X p + K * hammingDistance a p ≤ X p + K * hammingDistance b p + K := by
      linarith
    change min (X p + K * hammingDistance a p) (envelope points X M K a) ≤
      min (X p + K * hammingDistance b p) (envelope points X M K b) + K
    rcases le_total (X p + K * hammingDistance b p) (envelope points X M K b) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hCandidate
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans ih

/-- A finite bounded McShane extension from the good outcomes.
The initial cap keeps the extension bounded even when the list is empty. -/
theorem exists_bounded_lipschitz_extension (points : List (Outcome domain))
    (X : Outcome domain → Rat) (M K : Rat) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hBound : ∀ a ∈ points, |X a| ≤ M)
    (hLip : ∀ a ∈ points, ∀ b ∈ points, |X a - X b| ≤ K * hammingDistance a b) :
    ∃ Y : Outcome domain → Rat, OscillatesBy Y K ∧ (∀ a, |Y a| ≤ M) ∧ (∀ a ∈ points, Y a = X a) := by
  refine ⟨envelope points X M K, envelope_oscillates points X M K hK, ?_, ?_⟩
  · intro a
    refine abs_le.mpr ⟨le_envelope points X M K a (by linarith) ?_, envelope_le_cap points X M K a⟩
    intro b hb
    have hLower := (abs_le.mp (hBound b hb)).1
    have hTerm := mul_nonneg hK (hammingDistance_nonneg a b)
    linarith
  · intro a ha
    have hUpper := envelope_le_candidate points X M K a a ha
    rw [hammingDistance_self, mul_zero, add_zero] at hUpper
    apply le_antisymm hUpper
    apply le_envelope points X M K a (abs_le.mp (hBound a ha)).2
    intro b hb
    have hDifference := (abs_le.mp (hLip a ha b hb)).2
    linarith

namespace QueryPlan
open FiniteProbability

variable {trials : Trials domain} {prior : List (CoordinateAnswer domain)}

/-- Finite adaptive exposure concentration for a statistic that is Lipschitz on the good
event, with the clipped finite extension constructed internally. -/
theorem statistic_abs_tail (plan : QueryPlan trials prior)
    (X : Outcome domain → Rat) (good : Outcome domain → Prop)
    (M K : Rat) (hM : 0 ≤ M) (hK : 0 < K)
    (hX : plan.law.AlmostSure (fun w => |X w| ≤ M))
    (hLip : ∀ a, good a → ∀ b, good b → |X a - X b| ≤ K * hammingDistance a b)
    (hDetermines : ∀ a, good a → ∀ b, good b →
      transcriptEvent (plan.terminalTranscript a) b = true → X b = X a)
    (B z t : ℝ) (hB : 0 < B) (hz : 0 < z) (ht : 0 < t)
    (hBudget : plan.law.toReal.AlmostSure (fun w => good w → (plan.hitBudget w : ℝ) ≤ B)) :
    let badMass := plan.law.toReal.mass (fun w => ¬good w)
    plan.law.toReal.mass (fun w =>
      z + 2 * (M : ℝ) * (badMass + t) ≤ |(X w : ℝ) - (plan.law.expectation X : ℝ)|) ≤
      2 * Real.exp (-(z ^ 2) / (2 * ((K : ℝ) ^ 2 * B + (K : ℝ) * z))) + badMass / t + badMass := by
  let P := plan.law
  let keep (row : Outcome domain × Rat) := decide (good row.1 ∧ 0 < row.2)
  let points := (P.support.filter keep).map Prod.fst
  let finiteGood (w : Outcome domain) := w ∈ points
  have hPointRow (w : Outcome domain) (hw : finiteGood w) :
      ∃ r : Rat, (w, r) ∈ P.support ∧ good w ∧ 0 < r := by
    obtain ⟨⟨v, r⟩, hm, he⟩ := List.mem_map.mp hw
    change v = w at he
    subst v
    have hf : (w, r) ∈ P.support ∧ keep (w, r) = true := List.mem_filter.mp hm
    exact ⟨r, hf.1, of_decide_eq_true hf.2⟩
  have hPointGood (w : Outcome domain) (hw : finiteGood w) : good w := by
    obtain ⟨r, _, hg, _⟩ := hPointRow w hw
    exact hg
  have hPointBound (w : Outcome domain) (hw : finiteGood w) : |X w| ≤ M := by
    obtain ⟨r, hr, _, hp⟩ := hPointRow w hw
    exact hX (w, r) hr hp
  have hPointLip (a : Outcome domain) (ha : finiteGood a) (b : Outcome domain) (hb : finiteGood b) :
      |X a - X b| ≤ K * hammingDistance a b := hLip a (hPointGood a ha) b (hPointGood b hb)
  obtain ⟨Y, hOsc, hYBound, hAgree⟩ :=
    exists_bounded_lipschitz_extension points X M K hM hK.le hPointBound hPointLip
  have hGoodPoint : P.toReal.AlmostSure (fun w => good w → finiteGood w) := by
    rw [almostSure_toReal]
    intro row hm hp hg
    exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hg, hp⟩⟩, rfl⟩
  have hMass : plan.law.toReal.mass (fun w => ¬finiteGood w) = plan.law.toReal.mass (fun w => ¬good w) := by
    unfold RealFiniteProbability.mass
    apply P.toReal.expectation_congr_of_almostSure
    refine hGoodPoint.mono fun w hw => ?_
    by_cases hg : good w
    · simp [hg, hw hg]
    · have hf : ¬finiteGood w := fun hf => hg (hPointGood w hf)
      simp [hg, hf]
  have hXR : P.toReal.AlmostSure (fun w => |(X w : ℝ)| ≤ (M : ℝ)) := by
    rw [almostSure_toReal]
    exact hX.mono fun w hw => by exact_mod_cast hw
  have hYR (w : Outcome domain) : |(Y w : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hYBound w
  have hMR : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hDetermines' : P.toReal.AlmostSure (fun w => finiteGood w →
      (plan.leafLaw w).toReal.AlmostSure (fun v => finiteGood v → X v = X w)) :=
    (plan.almostSure_of_terminalTranscript good X hDetermines).mono fun w hw hw' =>
      (hw (hPointGood w hw')).mono fun v hv hv' => hv (hPointGood v hv')
  have hBudget' : P.toReal.AlmostSure (fun w => finiteGood w → (plan.hitBudget w : ℝ) ≤ B) :=
    hBudget.mono fun w hw hw' => hw (hPointGood w hw')
  have hTail := statistic_abs_tail_of_extension plan X Y finiteGood (M : ℝ) hMR K hK hOsc
    hXR hYR hAgree hDetermines' B z t hB hz ht hBudget'
  dsimp only at hTail ⊢
  simpa only [hMass] using hTail

end QueryPlan

end
end AdaptiveExposure
end WeakTotalColoring
