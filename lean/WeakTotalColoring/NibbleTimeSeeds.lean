import WeakTotalColoring.SeededMatching
import WeakTotalColoring.Concentration

namespace WeakTotalColoring
namespace Nibble

open FiniteProbability

universe u v

private theorem weighted_expectation_comm {A : Type u} {B : Type v}
    (Q : FiniteProbability B) (rows : List (A × Rat)) (f : A → B → Rat) :
    weightedSum (fun a => Q.expectation (f a)) rows =
      Q.expectation (fun b => weightedSum (fun a => f a b) rows) := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨a, w⟩
    simp only [weightedSum, Q.expectation_add, Q.expectation_mul_left, ih]

/-- Interchange two finite independent expectations. -/
theorem expectation_comm {A : Type u} {B : Type v}
    (P : FiniteProbability A) (Q : FiniteProbability B) (f : A → B → Rat) :
    P.expectation (fun a => Q.expectation (f a)) =
      Q.expectation (fun b => P.expectation (fun a => f a b)) :=
  weighted_expectation_comm Q P.support f

/-- Splitting an array of independent pairs into its two arrays
preserves product expectations. -/
theorem expectation_independent_pairs {n : Nat} {A : Type u} {B : Type v}
    (P : Fin n → FiniteProbability A) (Q : Fin n → FiniteProbability B)
    (f : (Fin n → A) → (Fin n → B) → Rat) :
    (independentTrials (fun i => (P i).product (Q i))).expectation
      (fun pairs => f (fun i => (pairs i).1) (fun i => (pairs i).2)) =
      (independentTrials P).expectation
        (fun left => (independentTrials Q).expectation (f left)) := by
  induction n with
  | zero =>
    simp only [independentTrials, expectation_point]
    congr 1 <;> funext j <;> exact j.elim0
  | succ n ih =>
    simp only [expectation_independentTrials_succ, expectation_product]
    apply congrArg (P 0).expectation
    funext a
    let PT := independentTrials (fun (i : Fin n) => P i.succ)
    let QT := independentTrials (fun (i : Fin n) => Q i.succ)
    let withHead (b : B) (pairs : Fin n → A × B) : Fin (n+1) → A × B := Fin.cases (a,b) pairs
    have h (b : B) :
        (independentTrials (fun (i : Fin n) => (P i.succ).product (Q i.succ))).expectation
          (fun pairs => f (fun i => (withHead b pairs i).1) (fun i => (withHead b pairs i).2)) =
          PT.expectation (fun left => QT.expectation
            (fun right => f (Fin.cases a left) (Fin.cases b right))) := by
      have split : (fun pairs : Fin n → A × B =>
          f (fun i => (withHead b pairs i).1) (fun i => (withHead b pairs i).2)) =
          (fun pairs => f (Fin.cases a (fun i => (pairs i).1))
            (Fin.cases b (fun i => (pairs i).2))) := by
        funext pairs
        congr 1 <;> funext i <;> cases i using Fin.cases <;> rfl
      rw [split]
      exact ih (fun i => P i.succ) (fun i => Q i.succ)
        (fun left right => f (Fin.cases a left) (Fin.cases b right))
    calc
      _ = (Q 0).expectation (fun b => PT.expectation (fun left => QT.expectation
          (fun right => f (Fin.cases a left) (Fin.cases b right)))) :=
        congrArg (Q 0).expectation (funext h)
      _ = _ := expectation_comm (Q 0) PT
        (fun b left => QT.expectation (fun right => f (Fin.cases a left) (Fin.cases b right)))

variable {n : Nat} {Seed : Type u}

/-- Independent time coordinates for a single item, in chronological order. -/
def independentTimeSeeds (draw : Nat → Fin n → FiniteProbability Seed) :
    (rounds : Nat) → Fin n → FiniteProbability (Fin rounds → Seed)
  | 0, _ => point (fun t => t.elim0)
  | rounds+1, i => ((independentTimeSeeds draw rounds i).product (draw rounds i)).map
      (fun pair => Fin.lastCases pair.2 pair.1)

/-- Running an update on the time array or its last-coordinate
decomposition is definitionally the same operation. -/
def runSeedArray {Ω : Type v} (update : Nat → Ω → (Fin n → Seed) → Ω) (initial : Ω) :
    (rounds : Nat) → (Fin n → Fin rounds → Seed) → Ω
  | 0, _ => initial
  | rounds+1, seed => update rounds
      (runSeedArray update initial rounds (fun i t => seed i t.castSucc))
      (fun i => seed i (Fin.last rounds))

/-- The Markov transition associated with the independent seed law of one round. -/
def seedTransition {Ω : Type v}
    (draw : Nat → Fin n → FiniteProbability Seed)
    (update : Nat → Ω → (Fin n → Seed) → Ω) (t : Nat) (state : Ω) : FiniteProbability Ω :=
  (independentTrials (draw t)).map (update t state)

/-- Independent item-wise time seeds give the same expectation as
successive independent Markov transitions. -/
theorem expectation_evolve_eq_timeSeeds {Ω : Type v}
    (draw : Nat → Fin n → FiniteProbability Seed)
    (update : Nat → Ω → (Fin n → Seed) → Ω) (initial : Ω) (rounds : Nat)
    (f : Ω → Rat) :
    ((point initial).evolve (seedTransition draw update) rounds).expectation f =
      (independentTrials (independentTimeSeeds draw rounds)).expectation
        (fun stream => f (runSeedArray update initial rounds stream)) := by
  induction rounds generalizing f with
  | zero => simp [runSeedArray]
  | succ t ih =>
    rw [expectation_evolve_succ, ih]
    let g (past : Fin n → Fin t → Seed) (fresh : Fin n → Seed) : Rat :=
      f (update t (runSeedArray update initial t past) fresh)
    have he : (fun stream : Fin n → Fin (t+1) → Seed =>
        f (runSeedArray update initial (t+1) stream)) ∘
          (fun pairs : Fin n → (Fin t → Seed) × Seed => fun i => Fin.lastCases (pairs i).2 (pairs i).1) =
        (fun pairs => g (fun i => (pairs i).1) (fun i => (pairs i).2)) := by
      funext pairs
      simp [runSeedArray, g]
    rw [show independentTimeSeeds draw (t+1) =
        (fun i => ((independentTimeSeeds draw t i).product (draw t i)).map
          (fun pair => Fin.lastCases pair.2 pair.1)) from rfl,
      ← expectation_independentTrials_map]
    rw [show (fun ω : Fin n → (Fin t → Seed) × Seed => f
        (runSeedArray update initial (t+1) (fun i => Fin.lastCases (ω i).2 (ω i).1))) =
        (fun pairs => g (fun i => (pairs i).1) (fun i => (pairs i).2)) from he]
    rw [expectation_independent_pairs]
    simp [seedTransition, g]

theorem mass_evolve_eq_timeSeeds {Ω : Type v}
    (draw : Nat → Fin n → FiniteProbability Seed)
    (update : Nat → Ω → (Fin n → Seed) → Ω) (initial : Ω) (rounds : Nat)
    (event : Ω → Bool) :
    ((point initial).evolve (seedTransition draw update) rounds).mass event =
      (independentTrials (independentTimeSeeds draw rounds)).mass
        (fun stream => event (runSeedArray update initial rounds stream)) :=
  expectation_evolve_eq_timeSeeds draw update initial rounds (fun x => if event x then 1 else 0)

variable {R : Relations (Fin n)}

private theorem runLocal_seed_congr (rules : Nat → LocalRule R Seed) (initial : State R)
    (a b : Nat → Fin n → Seed) (rounds : Nat) (agree : ∀ t < rounds, a t = b t) :
    LocalRule.runLocal rules a initial rounds = LocalRule.runLocal rules b initial rounds := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    rw [LocalRule.runLocal, LocalRule.runLocal, ih (fun s hs => agree s (by omega)), agree t (by omega)]

/-- The time-array recursion is the matching recursion with the
time-seed convention used by the final local tests. -/
theorem runSeedArray_eq_runLocal (rules : Nat → LocalRule R Seed) (initial : State R)
    (rounds : Nat) (fallback : Seed) (stream : Fin n → Fin rounds → Seed) :
    runSeedArray (fun t => (rules t).applyRound) initial rounds stream =
      LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    rw [runSeedArray, LocalRule.runLocal, ih]
    have prefix_agrees : ∀ s < t,
        timeSeeds t fallback (fun i j => stream i j.castSucc) s =
          timeSeeds (t+1) fallback stream s := by
      intro s hs
      funext i
      simp only [timeSeeds, dif_pos hs, dif_pos (show s < t+1 by omega)]
      rfl
    rw [runLocal_seed_congr rules initial _ _ t prefix_agrees]
    have last_eq : timeSeeds (t+1) fallback stream t = fun i => stream i (Fin.last t) := by
      funext i
      simp only [timeSeeds, dif_pos (show t < t+1 by omega)]
      rfl
    rw [last_eq]

end Nibble
end WeakTotalColoring
