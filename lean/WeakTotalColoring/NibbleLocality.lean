import WeakTotalColoring.Nibble

namespace WeakTotalColoring
namespace Nibble

universe u v

variable {I : Type u}

def Relations.Neighbor (R : Relations I) (x y : I) : Prop := R.intersects x y ∨ R.conflicts x y

theorem Relations.neighbor_refl (R : Relations I) (x : I) : R.Neighbor x x := .inl (R.intersects_refl x)

/-- The item neighborhood of radius `r`, allowing self steps for padding. -/
def Relations.Within (R : Relations I) : Nat → I → I → Prop
  | 0, x, y => x = y
  | r + 1, x, z => ∃ y, R.Neighbor x y ∧ R.Within r y z

theorem Relations.within_two (R : Relations I) {x y z : I} (first : R.Neighbor x y)
    (second : R.Neighbor y z) : R.Within 2 x z := ⟨y, first, z, second, rfl⟩

theorem Relations.within_self (R : Relations I) (r : Nat) (i : I) : R.Within r i i := by
  induction r with
  | zero => rfl
  | succ r ih => exact ⟨i, R.neighbor_refl i, ih⟩

theorem Relations.within_join (R : Relations I) {left right : Nat} {x y z : I}
    (first : R.Within left x y) (second : R.Within right y z) : R.Within (left + right) x z := by
  induction left generalizing x with
  | zero =>
    change x = y at first
    subst x
    simpa using second
  | succ r ih =>
    obtain ⟨next, near, remaining⟩ := first
    rw [Nat.succ_add]
    exact ⟨next, near, ih remaining⟩

theorem Relations.within_symm (R : Relations I) {r : Nat} {x y : I} (reach : R.Within r x y) :
    R.Within r y x := by
  induction r generalizing x y with
  | zero => exact Eq.symm reach
  | succ r ih =>
    obtain ⟨next, near, rest⟩ := reach
    have back : R.Neighbor next x := near.elim (fun h => .inl (R.intersects_symm h))
      (fun h => .inr (R.conflicts_symm h))
    exact R.within_join (ih rest) (show R.Within 1 next x from ⟨x, back, rfl⟩)

theorem flatMap_length_le {A : Type u} {B : Type v} (rows : List A) (f : A → List B) (cap : Nat)
    (bounded : ∀ a ∈ rows, (f a).length ≤ cap) : (rows.flatMap f).length ≤ rows.length * cap := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add (bounded a List.mem_cons_self)
      (ih (fun b hb => bounded b (List.mem_cons_of_mem _ hb)))) (by omega)

/-- Enumerate the endpoints of walks of length `r`; duplicate endpoints are allowed. -/
def ballList (neighbors : I → List I) : Nat → I → List I
  | 0, i => [i]
  | r + 1, i => (neighbors i).flatMap (ballList neighbors r)

theorem mem_ballList_iff (R : Relations I) (neighbors : I → List I)
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j) (r : Nat) (i j : I) :
    j ∈ ballList neighbors r i ↔ R.Within r i j := by
  induction r generalizing i with
  | zero => simpa only [ballList, List.mem_singleton, Relations.Within] using eq_comm (a := j) (b := i)
  | succ r ih =>
    rw [ballList, List.mem_flatMap]
    change (∃ k, k ∈ neighbors i ∧ j ∈ ballList neighbors r k) ↔ (∃ k, R.Neighbor i k ∧ R.Within r k j)
    simp only [adjacent, ih]

theorem ballList_length_le (neighbors : I → List I) (cap : Nat)
    (bounded : ∀ i, (neighbors i).length ≤ cap) (r : Nat) (i : I) :
    (ballList neighbors r i).length ≤ cap ^ r := by
  induction r generalizing i with
  | zero => simp [ballList]
  | succ r ih =>
    rw [ballList, Nat.pow_succ]
    apply Nat.le_trans (flatMap_length_le (neighbors i) (ballList neighbors r) (cap ^ r) (fun k _ => ih k))
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (cap ^ r) (bounded i)

/-- Two-step walks only need degree bounds at the root and its neighbors. -/
theorem ballList_two_length_le (neighbors : I → List I) (cap : Nat) (root : I)
    (rootBound : (neighbors root).length ≤ cap)
    (nearBound : ∀ j ∈ neighbors root, (neighbors j).length ≤ cap) :
    (ballList neighbors 2 root).length ≤ cap ^ 2 := by
  have one (j : I) : ballList neighbors 1 j = neighbors j := by
    simp [ballList]
  rw [ballList, Nat.pow_two]
  apply Nat.le_trans (flatMap_length_le (neighbors root) (ballList neighbors 1) cap ?_)
  · exact Nat.mul_le_mul_right _ rootBound
  · intro j mem
    rw [one]
    exact nearBound j mem

/-- All tests potentially sharing a random coordinate with the given test.
The radius doubles because both tests read their own neighborhoods. -/
def possibleDependentTests {Test : Type v} (neighbors : I → List I) (testsAt : I → List Test)
    (r : Nat) (roots : List I) : List Test :=
  roots.flatMap (fun i => (ballList neighbors (r + r) i).flatMap testsAt)

theorem dependent_test_mem {Test : Type v} (R : Relations I) (neighbors : I → List I)
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j) (roots : Test → List I)
    (testsAt : I → List Test) (lookup : ∀ t i, i ∈ roots t → t ∈ testsAt i) {r : Nat}
    {t t' : Test} {i j z : I} (first : i ∈ roots t) (second : j ∈ roots t')
    (reachFirst : R.Within r i z) (reachSecond : R.Within r j z) :
    t' ∈ possibleDependentTests neighbors testsAt r (roots t) := by
  have close := R.within_join reachFirst (R.within_symm reachSecond)
  have row : j ∈ ballList neighbors (r + r) i := (mem_ballList_iff R neighbors adjacent _ _ _).mpr close
  exact List.mem_flatMap.mpr ⟨i, first, List.mem_flatMap.mpr ⟨j, row, lookup t' j second⟩⟩

theorem dependent_tests_length_le {Test : Type v} (neighbors : I → List I) (testsAt : I → List Test)
    (cap multiplicity : Nat) (bounded : ∀ i, (neighbors i).length ≤ cap)
    (testBound : ∀ i, (testsAt i).length ≤ multiplicity) (r : Nat) (roots : List I) :
    (possibleDependentTests neighbors testsAt r roots).length ≤ roots.length * (cap ^ (r + r) * multiplicity) := by
  apply flatMap_length_le
  intro i _
  apply Nat.le_trans (flatMap_length_le (ballList neighbors (r + r) i) testsAt multiplicity (fun k _ => testBound k))
  exact Nat.mul_le_mul_right multiplicity (ballList_length_le neighbors cap bounded _ _)

def State.AgreesAt {R : Relations I} (a b : State R) (i : I) : Prop :=
  (a.selected i ↔ b.selected i) ∧ (a.live i ↔ b.live i)

/-- The fresh seed at a live item determines its proposal. The trial threshold
may depend on the current live neighbors, as the conflict degree does. -/
structure LocalRule (R : Relations I) (Seed : Type v) where
  propose : I → Seed → Prop
  trial : State R → (I → Seed) → I → Prop
  trial_local : ∀ {a b : State R} {seedsA seedsB : I → Seed} {i : I},
    (∀ j, R.Neighbor i j → (a.live j ↔ b.live j)) → seedsA i = seedsB i →
      (trial a seedsA i ↔ trial b seedsB i)

namespace LocalRule

variable {R : Relations I} {Seed : Type v} (rule : LocalRule R Seed)

def applyRound (state : State R) (seeds : I → Seed) : State R :=
  state.round (fun i => rule.propose i (seeds i)) (rule.trial state seeds)

private theorem outside_agrees {a b : State R} {sa sb : I → Seed} {i : I}
    (live : ∀ j, R.Neighbor i j → (a.live j ↔ b.live j))
    (seeds : ∀ j, R.Neighbor i j → sa j = sb j) :
    a.OutsideF (fun j => rule.propose j (sa j)) (rule.trial a sa) i ↔
    b.OutsideF (fun j => rule.propose j (sb j)) (rule.trial b sb) i := by
  apply and_congr (rule.trial_local live (seeds i (R.neighbor_refl i)))
  have proposed : ∀ j, R.conflicts i j →
      (a.Proposed (fun j => rule.propose j (sa j)) j ↔ b.Proposed (fun j => rule.propose j (sb j)) j) := by
    intro j conflict
    exact and_congr (live j (.inr conflict)) (Iff.of_eq (congrArg (rule.propose j) (seeds j (.inr conflict))))
  constructor
  · intro clear j conflict prov
    exact clear j conflict ((proposed j conflict).mpr prov)
  · intro clear j conflict prov
    exact clear j conflict ((proposed j conflict).mp prov)

private theorem accepted_agrees {a b : State R} {sa sb : I → Seed} {i : I}
    (live : ∀ j, R.Neighbor i j → (a.live j ↔ b.live j))
    (seeds : ∀ j, R.Neighbor i j → sa j = sb j) :
    a.Accepted (fun j => rule.propose j (sa j)) (rule.trial a sa) i ↔
    b.Accepted (fun j => rule.propose j (sb j)) (rule.trial b sb) i := by
  have proposed : ∀ j, R.Neighbor i j →
      (a.Proposed (fun j => rule.propose j (sa j)) j ↔ b.Proposed (fun j => rule.propose j (sb j)) j) := by
    intro j near
    exact and_congr (live j near) (Iff.of_eq (congrArg (rule.propose j) (seeds j near)))
  apply and_congr (proposed i (R.neighbor_refl i))
  apply and_congr (rule.outside_agrees live seeds)
  constructor
  · intro isolated j ne overlap prov
    exact isolated j ne overlap ((proposed j (.inl overlap)).mpr prov)
  · intro isolated j ne overlap prov
    exact isolated j ne overlap ((proposed j (.inl overlap)).mp prov)

/-- A round can only read the previous state and the fresh seeds within
distance two in the graph of item intersections and conflicts. -/
theorem round_agrees {a b : State R} {sa sb : I → Seed} {i : I}
    (old : ∀ j, R.Within 2 i j → a.AgreesAt b j) (seeds : ∀ j, R.Within 2 i j → sa j = sb j) :
    (rule.applyRound a sa).AgreesAt (rule.applyRound b sb) i := by
  have self : R.Neighbor i i := R.neighbor_refl i
  have atRoot := old i (R.within_two self self)
  have liveNear : ∀ j, R.Neighbor i j → (a.live j ↔ b.live j) :=
    fun j near => (old j (R.within_two self near)).2
  have seedNear : ∀ j, R.Neighbor i j → sa j = sb j :=
    fun j near => seeds j (R.within_two self near)
  have atNeighbor : ∀ j, R.Neighbor i j →
      (a.Accepted (fun k => rule.propose k (sa k)) (rule.trial a sa) j ↔
        b.Accepted (fun k => rule.propose k (sb k)) (rule.trial b sb) j) := by
    intro j near
    exact rule.accepted_agrees (fun k near' => (old k (R.within_two near near')).2)
      (fun k near' => seeds k (R.within_two near near'))
  refine ⟨or_congr atRoot.1 (atNeighbor i self), ?_⟩
  change a.Survives (fun j => rule.propose j (sa j)) (rule.trial a sa) i ↔
    b.Survives (fun j => rule.propose j (sb j)) (rule.trial b sb) i
  apply and_congr atRoot.2
  apply and_congr (rule.outside_agrees liveNear seedNear)
  constructor
  · intro survives j accepted overlap
    exact survives j ((atNeighbor j (.inl (R.intersects_symm overlap))).mpr accepted) overlap
  · intro survives j accepted overlap
    exact survives j ((atNeighbor j (.inl (R.intersects_symm overlap))).mp accepted) overlap

def runLocal (rules : Nat → LocalRule R Seed) (seeds : Nat → I → Seed) (start : State R) : Nat → State R
  | 0 => start
  | n + 1 => (rules n).applyRound (runLocal rules seeds start n) (seeds n)

/-- Iterating the matching rounds increases the required radius by at most
two per round, even when later trial thresholds depend on earlier outcomes. -/
theorem runLocal_agrees (rules : Nat → LocalRule R Seed) (sa sb : Nat → I → Seed)
    (a b : State R) (rounds : Nat) (i : I)
    (initial : ∀ j, R.Within (2 * rounds) i j → a.AgreesAt b j)
    (random : ∀ t, t < rounds → ∀ j, R.Within (2 * rounds) i j → sa t j = sb t j) :
    (runLocal rules sa a rounds).AgreesAt (runLocal rules sb b rounds) i := by
  induction rounds generalizing i with
  | zero => exact initial i rfl
  | succ n ih =>
    apply (rules n).round_agrees
    · intro j near
      have extend : ∀ k, R.Within (2 * n) j k → R.Within (2 * (n + 1)) i k := by
        intro k current
        have joined := R.within_join near current
        rwa [show 2 + 2 * n = 2 * (n + 1) by omega] at joined
      exact ih j (fun k h => initial k (extend k h))
        (fun t ht k h => random t (by omega) k (extend k h))
    · intro j near
      have joined := R.within_join near (R.within_self (2 * n) j)
      exact random n (by omega) j (by rwa [show 2 + 2 * n = 2 * (n + 1) by omega] at joined)

end LocalRule
end Nibble
end WeakTotalColoring
