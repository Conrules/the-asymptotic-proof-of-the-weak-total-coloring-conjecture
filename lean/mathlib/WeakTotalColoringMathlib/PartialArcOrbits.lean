import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

namespace WeakTotalColoring.StarSegmentation

universe u
variable {X : Type u}

/-- Follow a partial successor. Once an orbit leaves the finite vertex
set, all later positions are empty. -/
def follow (next : X → Option X) (start : X) : Nat → Option X
  | 0 => some start
  | i+1 => (follow next start i).bind next

theorem follow_succ_some {next : X → Option X} {x y : X} {i : Nat}
    (last : follow next x (i+1) = some y) : ∃ pre, follow next x i = some pre ∧ next pre = some y := by
  cases h : follow next x i with
  | none => simp [follow, h] at last
  | some pre => exact ⟨pre, rfl, by simpa [follow, h] using last⟩

theorem follow_some_of_earlier {next : X → Option X} {x y : X} {i j : Nat}
    (order : i ≤ j) (last : follow next x j = some y) :
    ∃ vertex, follow next x i = some vertex := by
  induction j generalizing y with
  | zero =>
    have eq : i = 0 := by omega
    exact ⟨y, eq ▸ last⟩
  | succ j ih =>
    by_cases eq : i = j+1
    · exact ⟨y, eq ▸ last⟩
    · obtain ⟨pre, before, _⟩ := follow_succ_some last
      exact ih (by omega) before

theorem follow_add (next : X → Option X) (x : X) (i j : Nat) :
    follow next x (i+j) = (follow next x i).bind (fun y => follow next y j) := by
  induction j with
  | zero => simp [follow]
  | succ j ih =>
    rw [Nat.add_succ, follow, ih]
    cases follow next x i <;> simp [follow]

theorem follow_repeat_returns {next : X → Option X}
    (injective : ∀ {a b y}, next a = some y → next b = some y → a = b)
    {x y : X} {i j : Nat} (order : i < j)
    (a : follow next x i = some y) (b : follow next x j = some y) :
    follow next x (j-i) = some x := by
  induction i generalizing j y with
  | zero =>
    have h : x = y := Option.some.inj a
    simpa [h] using b
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨u, hu, ha⟩ := follow_succ_some a
      obtain ⟨v, hv, hb⟩ := follow_succ_some b
      have h := injective ha hb
      subst v
      simpa only [Nat.succ_sub_succ_eq_sub] using ih (by omega) hu hv

theorem exists_follow_none_of_no_return [Fintype X] {next : X → Option X}
    (injective : ∀ {a b y}, next a = some y → next b = some y → a = b)
    (x : X) (noReturn : ∀ i, 0 < i → follow next x i ≠ some x) :
    ∃ i, follow next x i = none := by
  by_contra noExit
  have nonempty (i : Nat) : follow next x i ≠ none := fun exits => noExit ⟨i, exits⟩
  have hasVertex (i : Nat) : ∃ z, follow next x i = some z := by
    cases h : follow next x i with
    | none => exact (nonempty i h).elim
    | some v => exact ⟨v, rfl⟩
  let F := fun i : Fin (Fintype.card X+1) => (hasVertex i.val).choose
  have exactF (i : Fin (Fintype.card X+1)) : follow next x i.val = some (F i) :=
    (hasVertex i.val).choose_spec
  have inj : Function.Injective F := by
    intro a b eq
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with less | same | more
    · exact (noReturn (b.val-a.val) (by omega)
        (follow_repeat_returns @injective less ((exactF a).trans (congrArg some eq)) (exactF b))).elim
    · exact same
    · exact (noReturn (a.val-b.val) (by omega)
        (follow_repeat_returns @injective more (exactF b) ((exactF a).trans (congrArg some eq)))).elim
  have card := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fin] at card
  omega

noncomputable def predecessor (next : X → Option X) (x : X) : Option X := by
  classical
  exact if h : ∃ y, next y = some x then some h.choose else none

theorem predecessor_eq_some_iff {next : X → Option X}
    (injective : ∀ {a b y}, next a = some y → next b = some y → a = b)
    {x y : X} : predecessor next x = some y ↔ next y = some x := by
  classical
  unfold predecessor
  split
  · rename_i h
    constructor
    · intro heq
      exact (Option.some.inj heq) ▸ h.choose_spec
    · intro ha
      exact congrArg some (injective h.choose_spec ha)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hit => h ⟨_, hit⟩

theorem predecessor_injective {next : X → Option X}
    (injective : ∀ {a b y}, next a = some y → next b = some y → a = b)
    {a b z : X} (afterA : predecessor next a = some z) (afterB : predecessor next b = some z) : a = b :=
  Option.some.inj (((predecessor_eq_some_iff @injective).mp afterA).symm.trans
    ((predecessor_eq_some_iff @injective).mp afterB))

theorem follow_predecessor_reverse {next : X → Option X}
    (injective : ∀ {a b y}, next a = some y → next b = some y → a = b)
    {x y : X} {i : Nat} (backward : follow (predecessor next) x i = some y) :
    follow next y i = some x := by
  induction i generalizing y with
  | zero =>
    have eq : x = y := Option.some.inj backward
    simp [follow, eq]
  | succ i ih =>
    obtain ⟨z, ran, back⟩ := follow_succ_some backward
    have head := (predecessor_eq_some_iff @injective).mp back
    rw [show i+1 = 1+i by omega, follow_add]
    simp only [follow, Option.bind_some, head]
    exact ih ran

end WeakTotalColoring.StarSegmentation
