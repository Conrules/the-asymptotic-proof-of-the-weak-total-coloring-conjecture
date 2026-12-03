import WeakTotalColoringMathlib.OptionNarrowingIteration
import WeakTotalColoringMathlib.OptionTerminalWeighted

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u
variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem selectedScore_as_rat (choice : A.Outcome) (coefficient : A.Id → Nat) :
    (A.selectedScore choice coefficient : ℚ) = ∑ e : A.Id, if A.Selects choice e then (coefficient e : ℚ) else 0 := by
  unfold selectedScore selectedFrom
  rw [Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : A.Selects choice e <;> simp [h]

theorem selectedScore_extend_le (J : Graph (Fin n)) (sample : A.NarrowingDraw) (factor : ℚ)
    (coeff : A.Id → Nat) (later : (A.narrowed J sample factor).Outcome) :
    (A.selectedScore (A.extendNarrowedChoice J sample factor later) coeff : ℚ) ≤
      A.acceptedWeightedScore J (fun e => (coeff e : ℚ)) sample.proposals +
        ((A.narrowed J sample factor).selectedScore later
          (fun e => coeff (A.narrowedEmbedding J sample factor e)) : ℚ) := by
  rw [A.selectedScore_as_rat, (A.narrowed J sample factor).selectedScore_as_rat]
  exact A.weightedScore_extend_le J sample factor (fun e => (coeff e : ℚ)) (fun e => Nat.cast_nonneg _) later

structure WeightedNarrowingState {I : Type u} (T : Finset I) (cap : I → ℚ)
    (invariant : (I → A.Id → Nat) → Prop) where
  coeff : I → A.Id → Nat
  valid : invariant coeff
  mass : ∀ t ∈ T, A.weightedOptionMass (fun e => (coeff t e : ℚ)) ≤ cap t

/-- Choosing terminal weighted tests and bounding the accepted scores
in each round gives a weighted bound over the entire original choice. -/
theorem exists_selection_of_weighted_narrowing_rounds (J : Graph (Fin n))
    {I : Type u} (T : Finset I) (rounds : Nat) (massCap : Nat → I → ℚ) (roundCap terminalCap : I → ℚ)
    (invariant : ∀ B : OptionTable old, (I → B.Id → Nat) → Prop)
    (cap0 : ∀ t ∈ T, 0 ≤ roundCap t)
    {ρ startSlack penalty trimming error : ℚ} {L : Nat}
    (rho0 : 0 < ρ) (rhoUpper : ρ ≤ 1/4) (initialSlack : 0 < startSlack)
    (pen0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming) (error0 : 0 ≤ error)
    (large : 8 ≤ L) (small : penalty + trimming + 1 / (L : ℚ) ≤ 1/8)
    (budget : 8 * error + 32 * (penalty + trimming + 1 / (L : ℚ)) ≤
      ((1 / (1 - ρ * (3/50)) - 1) / 2) * startSlack)
    (finish : ∀ (B : OptionTable old) k, k ≤ rounds →
      ∀ (s : B.WeightedNarrowingState T (massCap k) (invariant B)),
      (∀ y, B.headLoad y ≤ 3/50) → (∀ x c, B.conflictLoad J x c ≤ 3/50) →
      ∃ choice : B.Outcome, B.CompatibleSelection J choice ∧
        (∀ t ∈ T, (B.selectedScore choice (s.coeff t) : ℚ) ≤ terminalCap t))
    (samples : ∀ (B : OptionTable old) z, 3/50 < z → z ≤ 1 - startSlack →
      (∀ y, B.headLoad y ≤ z) → (∀ x c, B.conflictLoad J x c ≤ z) →
      (∀ x, 0 < (B.row x).length → L ≤ (B.row x).length) →
      ∀ k, k+1 ≤ rounds → ∀ (s : B.WeightedNarrowingState T (massCap (k+1)) (invariant B)),
      ∃ ω : B.NarrowingDraw, B.NarrowingEstimates J ω ρ z z penalty trimming error ∧
        let f := narrowingFactor ρ z z penalty trimming
        let C := B.narrowed J ω f
        let coef := fun t (e : C.Id) => s.coeff t (B.narrowedEmbedding J ω f e)
        invariant C coef ∧ (∀ t ∈ T, B.acceptedWeightedScore J (fun e => (s.coeff t e : ℚ)) ω.proposals ≤ roundCap t) ∧
          (∀ t ∈ T, C.weightedOptionMass (fun e => (coef t e : ℚ)) ≤ massCap k t))
    {load : ℚ} (load0 : 0 ≤ load) (load1 : load ≤ 1 - startSlack)
    (heads : ∀ y, A.headLoad y ≤ load) (colors : ∀ x c, A.conflictLoad J x c ≤ load)
    (sizes : ∀ x, 0 < (A.row x).length → 8 ^ rounds * L ≤ (A.row x).length)
    (fuel : 1 - (3/50 : ℚ) < (slackMultiplier ρ (3/50)) ^ rounds * (1 - load))
    (start : A.WeightedNarrowingState T (massCap rounds) (invariant A)) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ t ∈ T, (A.selectedScore choice (start.coeff t) : ℚ) ≤ (rounds : ℚ)*roundCap t+terminalCap t := by
  let St := fun (B : OptionTable old) k => {s : B.WeightedNarrowingState T (massCap k) (invariant B) // k ≤ rounds}
  let Good := fun (B : OptionTable old) k (s : St B k) (c : B.Outcome) =>
    ∀ t ∈ T, (B.selectedScore c (s.1.coeff t) : ℚ) ≤ (k : ℚ)*roundCap t+terminalCap t
  refine A.exists_selection_of_narrowing_rounds_with_state J St Good rho0 rhoUpper initialSlack pen0 trim0 error0
    large small budget ?_ ?_ rounds load0 load1 heads colors sizes fuel ⟨start,le_rfl⟩
  · intro B k s h c
    obtain ⟨choice,valid,limits⟩ := finish B k s.2 s.1 h c
    refine ⟨choice,valid,?_⟩
    intro t tm
    have nonnegative : 0 ≤ (k : ℚ)*roundCap t := mul_nonneg (Nat.cast_nonneg _) (cap0 t tm)
    exact (limits t tm).trans (by linarith only [nonnegative])
  · intro B z lo hi h c sz k s
    obtain ⟨ω,estimates,valid,accepted,mass⟩ := samples B z lo hi h c sz k s.2 s.1
    let f := narrowingFactor ρ z z penalty trimming
    let C := B.narrowed J ω f
    let next : St C k := ⟨⟨fun t e => s.1.coeff t (B.narrowedEmbedding J ω f e),valid,mass⟩, by have := s.2; omega⟩
    refine ⟨ω,estimates,next,?_⟩
    intro later limits t tm
    have extend := B.selectedScore_extend_le J ω f (s.1.coeff t) later
    have rest := limits t tm
    change (C.selectedScore later (fun e => s.1.coeff t (B.narrowedEmbedding J ω f e)) : ℚ) ≤
      (k : ℚ)*roundCap t+terminalCap t at rest
    have add := extend.trans (add_le_add (accepted t tm) rest)
    change (B.selectedScore (B.extendNarrowedChoice J ω f later) (s.1.coeff t) : ℚ) ≤
      ((k+1 : Nat) : ℚ)*roundCap t+terminalCap t
    push_cast
    linarith only [add]

end

end WeakTotalColoring.OptionTable
