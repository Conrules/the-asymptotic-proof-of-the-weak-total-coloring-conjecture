import WeakTotalColoring.Hypergraph
import WeakTotalColoringMathlib.RainbowPaletteProfiles
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace WeakTotalColoring.Rainbow.Layered

open scoped Classical
noncomputable section

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable (M : Matrix Row Color Head)

abbrev CellSite := {p : Row × Color // (M p.1 p.2).isSome = true}

namespace CellSite

abbrev row (e : CellSite M) := e.val.1
abbrev column (e : CellSite M) := e.val.2
def head (e : CellSite M) : Head := (M (row M e) (column M e)).get e.property

theorem cell (e : CellSite M) : M.Cell (row M e) (column M e) (head M e) := Option.eq_some_of_isSome e.property

theorem eq_of_row_column {e f : CellSite M} (r : row M e = row M f) (c : column M e = column M f) : e = f :=
  Subtype.ext (Prod.ext r c)

theorem eq_of_row_head (proper : M.Proper) {e f : CellSite M} (r : row M e = row M f)
    (h : head M e = head M f) : e = f :=
  eq_of_row_column M r (proper.1 _ _ _ _ (cell M e) (by rw [r, h]; exact cell M f))

theorem eq_of_column_head (proper : M.Proper) {e f : CellSite M} (c : column M e = column M f)
    (h : head M e = head M f) : e = f :=
  eq_of_row_column M (proper.2 _ _ _ _ (cell M e) (by rw [c, h]; exact cell M f)) c

end CellSite

/-- Each layer has its own row, column, and head slots. A fourth
slot is shared across layers for each underlying matrix cell. -/
inductive Slot (Q : Nat)
  | row (i : Fin Q) (r : Row)
  | column (i : Fin Q) (c : Color)
  | head (i : Fin Q) (h : Head)
  | site (e : CellSite M)

abbrev Item (Q : Nat) := Fin Q × CellSite M

private def slotEquiv (Q : Nat) :
    Slot M Q ≃ (Fin Q × Row) ⊕ ((Fin Q × Color) ⊕ ((Fin Q × Head) ⊕ CellSite M)) where
  toFun
    | .row i r => .inl (i, r)
    | .column i c => .inr (.inl (i, c))
    | .head i h => .inr (.inr (.inl (i, h)))
    | .site e => .inr (.inr (.inr e))
  invFun
    | .inl (i, r) => .row i r
    | .inr (.inl (i, c)) => .column i c
    | .inr (.inr (.inl (i, h))) => .head i h
    | .inr (.inr (.inr e)) => .site e
  left_inv := by intro s; cases s <;> rfl
  right_inv := by
    intro s
    rcases s with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ | e <;> rfl

variable [Fintype Row] [Fintype Color] [Fintype Head]

instance slotFintype (Q : Nat) : Fintype (Slot M Q) :=
  Fintype.ofEquiv _ (slotEquiv M Q).symm

variable {M} {Q : Nat}

def Hits (item : Item M Q) : Slot M Q → Prop
  | .row i r => item.1 = i ∧ CellSite.row M item.2 = r
  | .column i c => item.1 = i ∧ CellSite.column M item.2 = c
  | .head i h => item.1 = i ∧ CellSite.head M item.2 = h
  | .site e => item.2 = e

def contains (item : Item M Q) (slot : Slot M Q) : Bool := decide (Hits item slot)

omit [Fintype Row] [Fintype Color] [Fintype Head] in
@[simp] theorem contains_true {item : Item M Q} {slot : Slot M Q} :
    contains item slot = true ↔ Hits item slot := decide_eq_true_iff

variable (M Q)

def host : MultiHypergraph (Slot M Q) (Item M Q) where
  slots := Finset.univ.toList
  items := Finset.univ.toList
  slots_nodup := Finset.nodup_toList _
  items_nodup := Finset.nodup_toList _
  mem_slots := by intro s; simp
  mem_items := by intro i; simp
  contains := contains
  nonempty_item i := ⟨.site i.2, contains_true.mpr rfl⟩

variable {M Q}

theorem length_filter_toList {A : Type a} (s : Finset A) (p : A → Bool) :
    (s.toList.filter p).length = (s.filter (fun a => p a = true)).card := by
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList s).filter p),
    List.toFinset_filter, Finset.toList_toFinset]

theorem degree_eq_card (s : Slot M Q) :
    (host M Q).degree s = (Finset.univ.filter (fun i : Item M Q => Hits i s)).card := by
  change (Finset.univ.toList.filter (fun i : Item M Q => contains i s)).length = _
  rw [length_filter_toList]
  congr 1
  ext i
  simp [contains]

theorem uniform : (host M Q).IsUniform 4 := by
  intro i
  change (Finset.univ.toList.filter (contains i)).length = 4
  rw [length_filter_toList]
  let r : Slot M Q := .row i.1 (CellSite.row M i.2)
  let c : Slot M Q := .column i.1 (CellSite.column M i.2)
  let h : Slot M Q := .head i.1 (CellSite.head M i.2)
  let e : Slot M Q := .site i.2
  have exactSlots : Finset.univ.filter (fun s => contains i s = true) = {r, c, h, e} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, contains_true]
    cases s <;> simp [r, c, h, e, Hits, eq_comm]
  rw [exactSlots]
  simp [r, c, h, e]

omit [Fintype Row] [Fintype Color] [Fintype Head] in
theorem eq_of_hits_two (proper : M.Proper) {s t : Slot M Q} (distinct : s ≠ t)
    {i j : Item M Q} (is : Hits i s) (it : Hits i t) (js : Hits j s) (jt : Hits j t) : i = j := by
  cases s <;> cases t <;> simp only [Hits] at is it js jt
  all_goals try solve
    | simp_all
    | exact Prod.ext (is.1.trans js.1.symm) (it.trans jt.symm)
    | exact Prod.ext (it.1.trans jt.1.symm) (is.trans js.symm)
    | exact Prod.ext (is.1.trans js.1.symm)
        (CellSite.eq_of_row_column M (is.2.trans js.2.symm) (it.2.trans jt.2.symm))
    | exact Prod.ext (is.1.trans js.1.symm)
        (CellSite.eq_of_row_column M (it.2.trans jt.2.symm) (is.2.trans js.2.symm))
    | exact Prod.ext (is.1.trans js.1.symm)
        (CellSite.eq_of_row_head M proper (is.2.trans js.2.symm) (it.2.trans jt.2.symm))
    | exact Prod.ext (is.1.trans js.1.symm)
        (CellSite.eq_of_row_head M proper (it.2.trans jt.2.symm) (is.2.trans js.2.symm))
    | exact Prod.ext (is.1.trans js.1.symm)
        (CellSite.eq_of_column_head M proper (is.2.trans js.2.symm) (it.2.trans jt.2.symm))
    | exact Prod.ext (is.1.trans js.1.symm)
        (CellSite.eq_of_column_head M proper (it.2.trans jt.2.symm) (is.2.trans js.2.symm))

theorem codegree_le_one (proper : M.Proper) {s t : Slot M Q} (distinct : s ≠ t) :
    (host M Q).codegree s t ≤ 1 := by
  unfold MultiHypergraph.codegree MultiHypergraph.incident
  rw [List.filter_filter]
  change (Finset.univ.toList.filter (fun i : Item M Q => contains i t && contains i s)).length ≤ 1
  rw [length_filter_toList]
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨it, is⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hi).2
  obtain ⟨jt, js⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hj).2
  exact eq_of_hits_two proper distinct (contains_true.mp is) (contains_true.mp it) (contains_true.mp js) (contains_true.mp jt)

end
end WeakTotalColoring.Rainbow.Layered
