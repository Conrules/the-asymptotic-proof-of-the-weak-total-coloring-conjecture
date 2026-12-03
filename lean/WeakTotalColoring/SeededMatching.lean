import WeakTotalColoring.MatchingTests

namespace WeakTotalColoring
namespace Nibble

open FiniteProbability

universe u

/-- A proposal probability and one trial probability per possible live conflict degree. -/
structure RoundRates (cap : Nat) where
  proposal : Rat
  keep : Fin (cap + 1) → Rat
  proposal_nonneg : 0 ≤ proposal
  proposal_le_one : proposal ≤ 1
  keep_nonneg : ∀ degree, 0 ≤ keep degree
  keep_le_one : ∀ degree, keep degree ≤ 1

abbrev RoundSeed (cap : Nat) := Bool × (Fin (cap + 1) → Bool)

namespace RoundRates

variable {cap : Nat} (rates : RoundRates cap)

def proposalLaw : FiniteProbability Bool :=
  bernoulli rates.proposal rates.proposal_nonneg rates.proposal_le_one

def trialLaw (degree : Fin (cap + 1)) : FiniteProbability Bool :=
  bernoulli (rates.keep degree) (rates.keep_nonneg degree) (rates.keep_le_one degree)

/-- Fresh coins for proposal and for all possible keep thresholds. Looking up
the coin using a degree determined by the preceding rounds realizes the stated
conditional probability on a finite sample space. -/
def law : FiniteProbability (RoundSeed cap) :=
  rates.proposalLaw.product (independentTrials rates.trialLaw)

theorem proposal_mass : rates.law.mass Prod.fst = rates.proposal := by
  unfold law
  rw [FiniteProbability.mass_product]
  have projection : (fun proposed : Bool => (independentTrials rates.trialLaw).mass (fun _ => proposed)) =
      (fun proposed => if proposed then (1 : Rat) else 0) :=
    funext fun b => (independentTrials rates.trialLaw).mass_const b
  rw [projection, FiniteProbability.expectation_indicator]
  exact mass_bernoulli_true _ _ _

theorem trial_mass (degree : Fin (cap + 1)) :
    rates.law.mass (fun seed => seed.2 degree) = rates.keep degree := by
  unfold law
  rw [FiniteProbability.mass_product]
  have marginal := mass_coordinate (domain := fun _ => Bool) rates.trialLaw degree id
  change rates.proposalLaw.expectation (fun _ => (independentTrials rates.trialLaw).mass
    (fun trial => id (trial degree))) = _
  rw [marginal, FiniteProbability.expectation_const]
  exact mass_bernoulli_true _ _ _

end RoundRates

variable {I : Type u} {R : Relations I} {cap : Nat}

/-- The live degree at an item in its conflict graph, clipped only by the
verified cap on the supplied exhaustive neighbor list. -/
noncomputable def conflictDegreeIndex (neighbors : I → List I)
    (bounded : ∀ i, (neighbors i).length ≤ cap) (state : State R) (i : I) : Fin (cap + 1) := by
  classical
  exact ⟨((neighbors i).filter (fun j => decide (state.live j))).length,
    Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (bounded i))⟩

theorem conflictDegreeIndex_congr (neighbors : I → List I)
    (bounded : ∀ i, (neighbors i).length ≤ cap) {a b : State R} (i : I)
    (same : ∀ j ∈ neighbors i, a.live j ↔ b.live j) :
    conflictDegreeIndex neighbors bounded a i = conflictDegreeIndex neighbors bounded b i := by
  classical
  apply Fin.ext
  change ((neighbors i).filter (fun j => decide (a.live j))).length =
    ((neighbors i).filter (fun j => decide (b.live j))).length
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  change decide (a.live j) = decide (b.live j)
  rw [propext (same j hj)]

/-- Instance of the local rule for the manuscript's live-degree-dependent trials. -/
noncomputable def seededRule (neighbors : I → List I)
    (areConflicts : ∀ i j, j ∈ neighbors i → R.conflicts i j)
    (bounded : ∀ i, (neighbors i).length ≤ cap) : LocalRule R (RoundSeed cap) where
  propose := fun _ seed => seed.1 = true
  trial := fun state seed i => (seed i).2 (conflictDegreeIndex neighbors bounded state i) = true
  trial_local := by
    intro a b sa sb i states seeds
    have eq := conflictDegreeIndex_congr neighbors bounded i
      (fun j hj => states j (.inr (areConflicts i j hj)))
    rw [seeds, eq]

end Nibble
end WeakTotalColoring
