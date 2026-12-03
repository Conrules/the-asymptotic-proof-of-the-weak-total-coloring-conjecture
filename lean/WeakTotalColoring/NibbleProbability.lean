import WeakTotalColoring.Options
import WeakTotalColoring.Concentration

namespace WeakTotalColoring
namespace Nibble

open FiniteProbability

universe u v

variable {Ω : Type u}

private theorem mapped_sum_le {A : Type v} (items : List A) (f : A → Rat) (bound : Rat)
    (each : ∀ i ∈ items, f i ≤ bound) : (items.map f).sum ≤ (items.length : Rat) * bound := by
  induction items with
  | nil => simp
  | cons i items ih =>
    have first := each i List.mem_cons_self
    have rest := ih (fun i hi => each i (List.mem_cons_of_mem _ hi))
    have castOne : ((1 : Nat) : Rat) = 1 := rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, castOne, Rat.add_mul, Rat.one_mul]
    calc
      _ ≤ bound + (items.map f).sum := Rat.add_le_add_right.mpr first
      _ ≤ bound + (items.length : Rat) * bound := Rat.add_le_add_left.mpr rest
      _ = _ := by rw [Rat.add_comm]

private theorem mapped_sum_ge {A : Type v} (items : List A) (f : A → Rat) (bound : Rat)
    (each : ∀ i ∈ items, bound ≤ f i) : (items.length : Rat) * bound ≤ (items.map f).sum := by
  induction items with
  | nil => simp
  | cons i items ih =>
    have first := each i List.mem_cons_self
    have rest := ih (fun i hi => each i (List.mem_cons_of_mem _ hi))
    have castOne : ((1 : Nat) : Rat) = 1 := rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, castOne, Rat.add_mul, Rat.one_mul]
    calc
      _ = bound + (items.length : Rat) * bound := by rw [Rat.add_comm]
      _ ≤ f i + (items.length : Rat) * bound := Rat.add_le_add_right.mpr first
      _ ≤ _ := Rat.add_le_add_left.mpr rest

private theorem mass_ready_and_some_conflict (P : FiniteProbability Ω) (ready : Ω → Bool)
    (competitors : List (Ω → Bool)) :
    P.mass (fun ω => (competitors.any (fun event => event ω)) && ready ω) ≤
      (competitors.map fun event => P.mass (fun ω => event ω && ready ω)).sum := by
  have join : (fun ω => (competitors.any (fun event => event ω)) && ready ω) =
      (fun ω => (competitors.map (fun event ω => event ω && ready ω)).any (fun event => event ω)) := by
    funext ω
    induction competitors with
    | nil => rfl
    | cons e es ih =>
      simp only [List.any_cons, List.map_cons]
      rw [← ih]
      cases ready ω <;> simp
  rw [join]
  simpa only [List.map_map, Function.comp_def] using
    P.mass_any_le (competitors.map fun event ω => event ω && ready ω)

/-- The paper's compensating coin makes the probability of lying outside F
exactly `1 - loss`, given a bound on the total marginal conflict probability. -/
theorem exists_outsideF_coin (P : FiniteProbability Ω) (competitors : List (Ω → Bool)) (loss : Rat)
    (ltOne : loss < 1) (budget : (competitors.map P.mass).sum ≤ loss) :
    ∃ coin : FiniteProbability Bool,
      (P.product coin).mass (fun ω => !(competitors.any (fun event => event ω.1)) && ω.2) = 1 - loss := by
  let clear := fun ω => !(competitors.any (fun event => event ω))
  have clearLe : 1 - loss ≤ P.mass clear := by
    change 1 - loss ≤ P.mass (fun ω => !(competitors.any (fun event => event ω)))
    rw [P.mass_not, Rat.le_sub_iff]
    have h := Rat.le_trans (P.mass_any_le competitors) budget
    simpa only [Rat.sub_add_cancel] using (Rat.add_le_add_left (c := 1 - loss)).mpr h
  have posTarget : 0 < 1 - loss := (Rat.lt_iff_sub_pos _ _).mp ltOne
  have positive : 0 < P.mass clear := Rat.not_le.mp fun h =>
    Rat.not_le.mpr posTarget (Rat.le_trans clearLe h)
  obtain ⟨r, nonneg, leOne, exactMass⟩ := P.thinning_parameter clear (1 - loss)
    positive (Rat.le_of_lt posTarget) clearLe
  exact ⟨bernoulli r nonneg leOne, (P.mass_with_coin clear r nonneg leOne).trans exactMass⟩

/-- Given the probability of proposal outside F, subtract the pairwise
proposal probabilities for items that intersect the tested item. -/
theorem acceptance_mass_ge (P : FiniteProbability Ω) (proposes outsideF : Ω → Bool)
    (intersecting : List (Ω → Bool)) (p keep : Rat)
    (readyMass : P.mass (fun ω => proposes ω && outsideF ω) = p * keep)
    (independent : ∀ event ∈ intersecting, P.mass (fun ω => event ω && proposes ω) ≤ p * p) :
    p * keep - (intersecting.length : Rat) * (p * p) ≤
      P.mass (fun ω => !(intersecting.any (fun event => event ω)) && (proposes ω && outsideF ω)) := by
  let ready := fun ω => proposes ω && outsideF ω
  let clashes := fun ω => intersecting.any (fun event => event ω)
  have blocked : P.mass (fun ω => clashes ω && ready ω) ≤ (intersecting.length : Rat) * (p * p) := by
    apply Rat.le_trans (mass_ready_and_some_conflict P ready intersecting)
    apply mapped_sum_le
    intro event hEvent
    apply Rat.le_trans _ (independent event hEvent)
    apply P.mass_mono
    intro ω h
    obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨first, (Bool.and_eq_true_iff.mp second).1⟩
  rw [← readyMass, Rat.sub_right_le_iff_le_add]
  change P.mass ready ≤ P.mass (fun ω => !clashes ω && ready ω) + _
  rw [← P.mass_partition ready clashes]
  exact Rat.add_le_add_left.mpr blocked

private theorem mass_disjoint_or (P : FiniteProbability Ω) (a b : Ω → Bool)
    (disjoint : ∀ ω, a ω = true → b ω = false) :
    P.mass (fun ω => a ω || b ω) = P.mass a + P.mass b := by
  have partition := P.mass_partition (fun ω => a ω || b ω) a
  have left : (fun ω => !a ω && (a ω || b ω)) = b := by
    funext ω
    cases h : a ω
    · simp
    · simp [disjoint ω h]
  have right : (fun ω => a ω && (a ω || b ω)) = a := by
    funext ω
    cases a ω <;> rfl
  rw [left, right, Rat.add_comm] at partition
  exact partition.symm

/-- Accepted items incident to one slot are mutually exclusive. Their union
probability is the sum of their acceptance probabilities. -/
theorem mass_any_disjoint (P : FiniteProbability Ω) (accepted : List (Ω → Bool))
    (disjoint : accepted.Pairwise (fun a b => ∀ ω, a ω = true → b ω = false)) :
    P.mass (fun ω => accepted.any (fun a => a ω)) = (accepted.map P.mass).sum := by
  induction accepted with
  | nil => simp [mass_const]
  | cons a tail ih =>
    obtain ⟨ab, others⟩ := List.pairwise_cons.mp disjoint
    have tailDisjoint : ∀ ω, a ω = true → tail.any (fun b => b ω) = false := by
      intro ω ha
      apply Bool.eq_false_iff.mpr
      intro found
      obtain ⟨b, present, hb⟩ := List.any_eq_true.mp found
      exact Bool.noConfusion ((ab b present ω ha).symm.trans hb)
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    rw [mass_disjoint_or P a _ tailDisjoint, ih others]

theorem coverage_mass_ge (P : FiniteProbability Ω) (accepted : List (Ω → Bool)) (rate : Rat)
    (disjoint : accepted.Pairwise (fun a b => ∀ ω, a ω = true → b ω = false))
    (each : ∀ a ∈ accepted, rate ≤ P.mass a) :
    (accepted.length : Rat) * rate ≤ P.mass (fun ω => accepted.any (fun a => a ω)) := by
  rw [mass_any_disjoint P accepted disjoint]
  exact mapped_sum_ge accepted P.mass rate each

/-- While a fixed slot is uncovered and no local invariant has failed, its
conditional chance of remaining in that status is at most `stay`. -/
theorem pending_mass_le (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω)
    (pending : Nat → Ω → Bool) (stay : Rat) (nonneg : 0 ≤ stay)
    (oneRound : ∀ t, (start.evolve step t).AlmostSure (fun ω =>
      (step t ω).mass (pending (t + 1)) ≤ if pending t ω then stay else 0)) (rounds : Nat) :
    (start.evolve step rounds).mass (pending rounds) ≤ start.mass (pending 0) * stay ^ rounds := by
  induction rounds with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ t ih =>
    have next : (start.evolve step (t + 1)).mass (pending (t + 1)) =
        (start.evolve step t).expectation (fun ω => (step t ω).mass (pending (t + 1))) := by
      simpa only [FiniteProbability.expectation_indicator] using
        start.expectation_evolve_succ step t (fun ω => if pending (t + 1) ω then 1 else 0)
    have oneStep : (start.evolve step (t + 1)).mass (pending (t + 1)) ≤
        (start.evolve step t).mass (pending t) * stay := by
      rw [next]
      apply Rat.le_trans ((start.evolve step t).expectation_mono_of_almostSure (oneRound t))
      rw [← FiniteProbability.expectation_indicator, ← FiniteProbability.expectation_mul_right]
      apply Rat.le_iff_lt_or_eq.mpr
      right
      apply congrArg (start.evolve step t).expectation
      funext ω
      cases pending t ω <;> simp [Rat.zero_mul, Rat.one_mul]
    exact Rat.le_trans oneStep (by
      rw [Rat.pow_succ, ← Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_right ih nonneg)

/-- Uncovered slots on executions with a violation cost the additional
probability of that violation. -/
theorem uncovered_mass_le (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω)
    (pending : Nat → Ω → Bool) (stay : Rat) (nonneg : 0 ≤ stay)
    (oneRound : ∀ t, (start.evolve step t).AlmostSure (fun ω =>
      (step t ω).mass (pending (t + 1)) ≤ if pending t ω then stay else 0))
    (rounds : Nat) (uncovered violates : Ω → Bool) (δ : Rat)
    (classified : ∀ ω, uncovered ω = true → (pending rounds ω || violates ω) = true)
    (violation : (start.evolve step rounds).mass violates ≤ δ) :
    (start.evolve step rounds).mass uncovered ≤ stay ^ rounds + δ := by
  let final := start.evolve step rounds
  have initialLe : start.mass (pending 0) ≤ 1 := by
    have h := start.mass_mono (a := pending 0) (b := fun _ => true) (fun _ _ => rfl)
    simpa [FiniteProbability.mass_const] using h
  have hp := pending_mass_le start step pending stay nonneg oneRound rounds
  have pendingLe : final.mass (pending rounds) ≤ stay ^ rounds := by
    apply Rat.le_trans hp
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right initialLe (Rat.pow_nonneg nonneg)
  calc
    _ ≤ final.mass (fun ω => pending rounds ω || violates ω) := final.mass_mono classified
    _ ≤ final.mass (pending rounds) + final.mass violates := final.mass_or_le _ _
    _ ≤ stay ^ rounds + final.mass violates := Rat.add_le_add_right.mpr pendingLe
    _ ≤ _ := Rat.add_le_add_left.mpr violation

/-- The expected number of remaining target slots in a test is at most its
size times a common single-slot failure probability. -/
theorem expected_uncovered_count_le {Slot : Type v} (P : FiniteProbability Ω)
    (test : List Slot) (uncovered : Slot → Ω → Bool) (bound : Rat)
    (marginals : ∀ slot ∈ test, P.mass (uncovered slot) ≤ bound) :
    P.expectation (fun ω => (test.map fun slot => if uncovered slot ω then (1 : Rat) else 0).sum) ≤
      (test.length : Rat) * bound := by
  have total : P.expectation (fun ω => (test.map fun slot => if uncovered slot ω then (1 : Rat) else 0).sum) =
      (test.map fun slot => P.mass (uncovered slot)).sum := by
    clear marginals
    induction test with
    | nil => simp [FiniteProbability.expectation_const]
    | cons slot tail ih =>
      simp only [List.map_cons, List.sum_cons, FiniteProbability.expectation_add,
        FiniteProbability.expectation_indicator, ih]
  rw [total]
  exact mapped_sum_le test (fun slot => P.mass (uncovered slot)) bound marginals

end Nibble
end WeakTotalColoring
