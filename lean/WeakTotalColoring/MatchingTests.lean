import WeakTotalColoring.LocalTestAvoidance

namespace WeakTotalColoring
namespace Nibble

open FiniteProbability

universe u v w

variable {n : Nat} {Seed : Type u} {Slot : Type w} {Test : Type v}
variable {R : Relations (Fin n)}

def State.CoversSlot (state : State R) (incident : Fin n → Slot → Prop) (slot : Slot) : Prop :=
  ∃ i, state.selected i ∧ incident i slot

noncomputable def State.uncoveredCount (state : State R) (incident : Fin n → Slot → Prop)
    (test : List Slot) : Nat := State.count test (fun slot => ¬ state.CoversSlot incident slot)

private theorem uncovered_count_eq {a b : State R} (incident : Fin n → Slot → Prop)
    (test : List Slot) (agrees : ∀ i slot, slot ∈ test → incident i slot → a.AgreesAt b i) :
    a.uncoveredCount incident test = b.uncoveredCount incident test := by
  classical
  unfold State.uncoveredCount State.count
  apply congrArg List.length
  apply List.filter_congr
  intro slot atTest
  have same : a.CoversSlot incident slot ↔ b.CoversSlot incident slot := by
    constructor
    · rintro ⟨i, sel, atSlot⟩
      exact ⟨i, (agrees i slot atTest atSlot).1.mp sel, atSlot⟩
    · rintro ⟨i, sel, atSlot⟩
      exact ⟨i, (agrees i slot atTest atSlot).1.mpr sel, atSlot⟩
  change @decide (¬ a.CoversSlot incident slot) (Classical.propDecidable _) =
    @decide (¬ b.CoversSlot incident slot) (Classical.propDecidable _)
  rw [propext same]

def timeSeeds (rounds : Nat) (fallback : Seed) (stream : Fin n → Fin rounds → Seed) : Nat → Fin n → Seed :=
  fun t i => if ht : t < rounds then stream i ⟨t, ht⟩ else fallback

noncomputable def badCoverage (rules : Nat → LocalRule R Seed) (initial : State R)
    (rounds : Nat) (fallback : Seed) (incident : Fin n → Slot → Prop) (test : List Slot) (limit : Nat)
    (stream : Fin n → Fin rounds → Seed) : Bool :=
  decide (limit < (LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds).uncoveredCount
    incident test)

theorem badCoverage_local (rules : Nat → LocalRule R Seed) (initial : State R)
    (rounds : Nat) (fallback : Seed) (incident : Fin n → Slot → Prop) (test : List Slot) (limit : Nat)
    (roots : List (Fin n)) (allIncident : ∀ i slot, slot ∈ test → incident i slot → i ∈ roots) :
    DependsOn (badCoverage rules initial rounds fallback incident test limit)
      (fun j => ∃ i ∈ roots, R.Within (2 * rounds) i j) := by
  intro sa sb same
  unfold badCoverage
  congr 1
  apply congrArg (fun count : Nat => limit < count)
  apply uncovered_count_eq
  intro i slot atTest atSlot
  have hi := allIncident i slot atTest atSlot
  apply LocalRule.runLocal_agrees
  · intro j _
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro t ht j near
    simp only [timeSeeds, dif_pos ht]
    exact congrFun (same j ⟨i, hi, near⟩) ⟨t, ht⟩

/-- Conditional final step of Lemma 13.1. Once the probability of each bad
coverage test is small enough, the matching iteration has one outcome that
meets all tests simultaneously. The returned state includes the conflict-free
matching proof. -/
theorem exists_matching_meeting_tests [DecidableEq Test]
    (initial : State R) (rules : Nat → LocalRule R Seed) (rounds : Nat) (fallback : Seed)
    (trial : Fin n → FiniteProbability (Fin rounds → Seed)) (incident : Fin n → Slot → Prop)
    (indices : List Test) (nodup : indices.Nodup) (slots : Test → List Slot) (limit : Test → Nat)
    (neighbors : Fin n → List (Fin n)) (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (roots : Test → List (Fin n)) (testsAt : Fin n → List Test)
    (lookup : ∀ t i, i ∈ roots t → t ∈ testsAt i)
    (allIncident : ∀ t ∈ indices, ∀ i slot, slot ∈ slots t → incident i slot → i ∈ roots t)
    (cap rootBound multiplicity : Nat) (p : Rat) (degree : ∀ i, (neighbors i).length ≤ cap)
    (size : ∀ t ∈ indices, (roots t).length ≤ rootBound) (times : ∀ i, (testsAt i).length ≤ multiplicity)
    (massBound : ∀ t ∈ indices, (independentTrials trial).mass
      (badCoverage rules initial rounds fallback incident (slots t) (limit t)) ≤ p)
    (small : 4 * p * ((rootBound * (cap ^ (2 * rounds + 2 * rounds) * multiplicity) : Nat) + 1 : Rat) ≤ 1) :
    ∃ final : State R, ∀ t ∈ indices, final.uncoveredCount incident (slots t) ≤ limit t := by
  obtain ⟨stream, all⟩ := exists_avoiding_neighborhood_tests trial R neighbors adjacent indices nodup
    roots testsAt lookup (2 * rounds) cap rootBound multiplicity p degree size times
    (fun t => badCoverage rules initial rounds fallback incident (slots t) (limit t))
    (fun t ht => badCoverage_local rules initial rounds fallback incident (slots t) (limit t)
      (roots t) (allIncident t ht)) massBound small
  refine ⟨LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds, ?_⟩
  intro t ht
  exact Nat.le_of_not_gt (of_decide_eq_false (all t ht))

end Nibble
end WeakTotalColoring
