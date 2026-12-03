import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import WeakTotalColoring.RainbowTypicality

namespace WeakTotalColoring.Rainbow

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w}

/-- A cell records its row, column, and rainbow label. -/
abbrev Entry (Row : Type u) (Color : Type v) (Head : Type w) := Row × Color × Head

namespace Entry

abbrev row (e : Entry Row Color Head) := e.1
abbrev column (e : Entry Row Color Head) := e.2.1
abbrev head (e : Entry Row Color Head) := e.2.2

end Entry

/-- A partial matching has no repeated row, column, or head. -/
structure PartialMatching (M : Matrix Row Color Head) where
  entries : Finset (Entry Row Color Head)
  cell : ∀ e ∈ entries, M.Cell e.row e.column e.head
  row_inj : Set.InjOn Entry.row (entries : Set (Entry Row Color Head))
  column_inj : Set.InjOn Entry.column (entries : Set (Entry Row Color Head))
  head_inj : Set.InjOn Entry.head (entries : Set (Entry Row Color Head))

namespace PartialMatching

variable {M : Matrix Row Color Head} (matching : PartialMatching M)

def freeRow (r : Row) : Prop := ∀ e ∈ matching.entries, e.row ≠ r
def freeColumn (c : Color) : Prop := ∀ e ∈ matching.entries, e.column ≠ c
def freeHead (h : Head) : Prop := ∀ e ∈ matching.entries, e.head ≠ h

/-- The two old entries are replaced by three fresh entries along
an alternating path from an unmatched row to an unmatched column. -/
structure Path (reserve : Matrix Row Color Head) where
  source : Row
  terminal : Color
  firstMatched : Entry Row Color Head
  secondMatched : Entry Row Color Head
  firstMem : firstMatched ∈ matching.entries
  secondMem : secondMatched ∈ matching.entries
  different : firstMatched ≠ secondMatched
  sourceFree : matching.freeRow source
  terminalFree : matching.freeColumn terminal
  firstHead : Head
  middleHead : Head
  lastHead : Head
  firstCell : reserve.Cell source firstMatched.column firstHead
  middleCell : reserve.Cell firstMatched.row secondMatched.column middleHead
  lastCell : reserve.Cell secondMatched.row terminal lastHead
  headsDistinct : firstHead ≠ middleHead ∧ firstHead ≠ lastHead ∧ middleHead ≠ lastHead
  firstFresh : matching.freeHead firstHead
  middleFresh : matching.freeHead middleHead
  lastFresh : matching.freeHead lastHead

namespace Path

variable {matching} {reserve : Matrix Row Color Head} (path : matching.Path reserve)

def new (i : Fin 3) : Entry Row Color Head :=
  ![(path.source, path.firstMatched.column, path.firstHead),
    (path.firstMatched.row, path.secondMatched.column, path.middleHead),
    (path.secondMatched.row, path.terminal, path.lastHead)] i

theorem new_row_inj : Function.Injective (fun i => (path.new i).row) := by
  have h₁ : path.firstMatched.row ≠ path.source := path.sourceFree _ path.firstMem
  have h₂ : path.secondMatched.row ≠ path.source := path.sourceFree _ path.secondMem
  have h₃ : path.firstMatched.row ≠ path.secondMatched.row :=
    fun eq => path.different (matching.row_inj path.firstMem path.secondMem eq)
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [new, Entry.row, eq_comm]

theorem new_column_inj : Function.Injective (fun i => (path.new i).column) := by
  have h₁ : path.firstMatched.column ≠ path.terminal := path.terminalFree _ path.firstMem
  have h₂ : path.secondMatched.column ≠ path.terminal := path.terminalFree _ path.secondMem
  have h₃ : path.firstMatched.column ≠ path.secondMatched.column :=
    fun eq => path.different (matching.column_inj path.firstMem path.secondMem eq)
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [new, Entry.column, eq_comm]

theorem new_head_inj : Function.Injective (fun i => (path.new i).head) := by
  obtain ⟨h₁, h₂, h₃⟩ := path.headsDistinct
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [new, Entry.head, eq_comm]

theorem new_cell (i : Fin 3) : reserve.Cell (path.new i).row (path.new i).column (path.new i).head := by
  fin_cases i
  · exact path.firstCell
  · exact path.middleCell
  · exact path.lastCell

theorem new_head_fresh (i : Fin 3) : matching.freeHead (path.new i).head := by
  fin_cases i
  · exact path.firstFresh
  · exact path.middleFresh
  · exact path.lastFresh

variable [DecidableEq Row] [DecidableEq Color] [DecidableEq Head]

def removed : Finset (Entry Row Color Head) := {path.firstMatched, path.secondMatched}

def retained : Finset (Entry Row Color Head) := matching.entries \ path.removed

def added : Finset (Entry Row Color Head) := Finset.univ.image path.new

private theorem removed_subset : path.removed ⊆ matching.entries := by
  intro e present
  simp only [removed, Finset.mem_insert, Finset.mem_singleton] at present
  rcases present with rfl | rfl
  · exact path.firstMem
  · exact path.secondMem

private theorem retained_avoids_row (i : Fin 3) (e : Entry Row Color Head) (he : e ∈ path.retained) :
    e.row ≠ (path.new i).row := by
  have original := (Finset.mem_sdiff.mp he).1
  have avoids := (Finset.mem_sdiff.mp he).2
  fin_cases i
  · exact path.sourceFree _ original
  · intro eq
    have same := matching.row_inj original path.firstMem eq
    exact avoids (by simp [removed, same])
  · intro eq
    have same := matching.row_inj original path.secondMem eq
    exact avoids (by simp [removed, same])

private theorem retained_avoids_column (i : Fin 3) (e : Entry Row Color Head) (he : e ∈ path.retained) :
    e.column ≠ (path.new i).column := by
  have original := (Finset.mem_sdiff.mp he).1
  have avoids := (Finset.mem_sdiff.mp he).2
  fin_cases i
  · intro eq
    have same := matching.column_inj original path.firstMem eq
    exact avoids (by simp [removed, same])
  · intro eq
    have same := matching.column_inj original path.secondMem eq
    exact avoids (by simp [removed, same])
  · exact path.terminalFree _ original

private theorem injOn_union {A : Type u} {B : Type v} [DecidableEq A]
    {l r : Finset A} {f : A → B} (hinjL : Set.InjOn f (l : Set A)) (hinjR : Set.InjOn f (r : Set A))
    (apart : ∀ a ∈ l, ∀ b ∈ r, f a ≠ f b) :
    Set.InjOn f ((l ∪ r : Finset A) : Set A) := by
  intro a ha b hb eq
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hinjL ha hb eq
  · exact (apart _ ha _ hb eq).elim
  · exact (apart _ hb _ ha eq.symm).elim
  · exact hinjR ha hb eq

private theorem augment_inj {A : Type a} {f : Entry Row Color Head → A}
    (oldInj : Set.InjOn f (matching.entries : Set (Entry Row Color Head)))
    (newInj : Function.Injective (fun i => f (path.new i)))
    (apart : ∀ i e, e ∈ path.retained → f e ≠ f (path.new i)) :
    Set.InjOn f ((path.retained ∪ path.added : Finset (Entry Row Color Head)) : Set _) := by
  apply injOn_union (fun _ ha _ hb eq => oldInj (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 eq)
  · intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg path.new (newInj eq)
  · intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact apart i a ha eq

/-- Replacing the two matched cells by the three reserve cells
preserves all three matching constraints. -/
def augment (reserveIn : reserve.Restricts M) : PartialMatching M where
  entries := path.retained ∪ path.added
  cell := by
    intro e he
    rcases Finset.mem_union.mp he with kept | added
    · exact matching.cell e (Finset.mem_sdiff.mp kept).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp added
      exact reserveIn _ _ _ (path.new_cell i)
  row_inj := path.augment_inj matching.row_inj path.new_row_inj path.retained_avoids_row
  column_inj := path.augment_inj matching.column_inj path.new_column_inj path.retained_avoids_column
  head_inj := path.augment_inj matching.head_inj path.new_head_inj
    (fun i e he => path.new_head_fresh i e (Finset.mem_sdiff.mp he).1)

theorem augment_card (reserveIn : reserve.Restricts M) :
    (path.augment reserveIn).entries.card = matching.entries.card + 1 := by
  have disjoint : Disjoint path.retained path.added := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact path.retained_avoids_row i _ ha rfl
  have trimmed : path.retained.card = matching.entries.card - 2 := by
    unfold retained
    rw [Finset.card_sdiff_of_subset path.removed_subset, removed, Finset.card_pair path.different]
  have enough : 2 ≤ matching.entries.card := by
    have h := Finset.card_le_card path.removed_subset
    rwa [removed, Finset.card_pair path.different] at h
  have inserted : path.added.card = 3 := by
    unfold added
    rw [Finset.card_image_of_injective _ (fun i j he => path.new_row_inj (congrArg Entry.row he))]
    simp
  change (path.retained ∪ path.added).card = _
  rw [Finset.card_union_of_disjoint disjoint, trimmed, inserted]
  omega

end Path
end PartialMatching
end WeakTotalColoring.Rainbow
