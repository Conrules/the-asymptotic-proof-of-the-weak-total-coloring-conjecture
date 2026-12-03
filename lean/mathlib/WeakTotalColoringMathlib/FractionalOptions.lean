import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import WeakTotalColoring.Rainbow
import Mathlib.Data.Rat.Cast.Order

namespace WeakTotalColoring

variable {n q : Nat} {G : Graph (Fin n)}

/-- Each row lists a subset of old-color options available at its source. -/
structure OptionTable (old : EdgeColoring G (Fin q)) where
  row : Fin n → List (Fin q × Fin n)
  distinct : ∀ x, (row x).Nodup
  oldCell : ∀ x c y, (c,y) ∈ row x → old.HeadCell x c y

namespace OptionTable

open scoped Classical BigOperators
noncomputable section

variable {old : EdgeColoring G (Fin q)} (A : OptionTable old)

abbrev Id := Σ x : Fin n, Fin (A.row x).length

abbrev source (e : A.Id) : Fin n := e.1

def data (e : A.Id) : Fin q × Fin n := (A.row e.1).get e.2

def color (e : A.Id) : Fin q := (A.data e).1

def head (e : A.Id) : Fin n := (A.data e).2

theorem headCell (e : A.Id) : old.HeadCell (A.source e) (A.color e) (A.head e) := by
  apply A.oldCell
  exact List.mem_iff_get.mpr ⟨e.2, rfl⟩

theorem eq_of_source_color {e f : A.Id} (source : A.source e = A.source f) (color : A.color e = A.color f) :
    e = f := by
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := f
  change x = y at source
  subst y
  have hc := A.headCell ⟨x,i⟩
  have hf := A.headCell ⟨x,j⟩
  rw [color] at hc
  have he := old.headCell_unique_head hc hf
  have entry : (A.row x)[i.val] = (A.row x)[j.val] := Prod.ext color he
  apply congrArg (Sigma.mk x)
  exact Fin.ext (((A.distinct x).getElem_inj_iff).mp entry)

theorem eq_of_source_head {e f : A.Id} (source : A.source e = A.source f) (head : A.head e = A.head f) :
    e = f := by
  have a := A.headCell e
  rw [source, head] at a
  exact A.eq_of_source_color source (old.headCell_unique_color a (A.headCell f))

theorem eq_of_head_color {e f : A.Id} (head : A.head e = A.head f) (color : A.color e = A.color f) :
    e = f := by
  have a := A.headCell e
  rw [head, color] at a
  exact A.eq_of_source_color (old.headCell_unique_row a (A.headCell f)) color

/-- The paper puts equal mass on each option in one nonempty row. -/
def weight (e : A.Id) : ℚ := 1 / ((A.row (A.source e)).length : ℚ)

def sourceOptions (x : Fin n) : Finset A.Id := Finset.univ.filter fun e => A.source e = x

def headOptions (y : Fin n) : Finset A.Id := Finset.univ.filter fun e => A.head e = y

def colorOptions (c : Fin q) : Finset A.Id := Finset.univ.filter fun e => A.color e = c

def colorNeighbors (J : Graph (Fin n)) (v : Fin n) (c : Fin q) : Finset A.Id :=
  Finset.univ.filter fun e => J.Adj v (A.source e) ∧ A.color e = c

def headLoad (y : Fin n) : ℚ := ∑ e ∈ A.headOptions y, A.weight e

def conflictLoad (J : Graph (Fin n)) (x : Fin n) (c : Fin q) : ℚ :=
  ∑ e ∈ A.colorNeighbors J x c, A.weight e

@[simp] theorem mem_sourceOptions {e : A.Id} {x : Fin n} :
    e ∈ A.sourceOptions x ↔ A.source e = x := by simp [sourceOptions]

@[simp] theorem mem_headOptions {e : A.Id} {y : Fin n} :
    e ∈ A.headOptions y ↔ A.head e = y := by simp [headOptions]

@[simp] theorem mem_colorOptions {e : A.Id} {c : Fin q} :
    e ∈ A.colorOptions c ↔ A.color e = c := by simp [colorOptions]

@[simp] theorem mem_colorNeighbors {J : Graph (Fin n)} {e : A.Id} {v : Fin n} {c : Fin q} :
    e ∈ A.colorNeighbors J v c ↔ J.Adj v (A.source e) ∧ A.color e = c := by simp [colorNeighbors]

/-- Only options at other sources can block isolation. -/
def Competes (J : Graph (Fin n)) (e f : A.Id) : Prop :=
  A.source e ≠ A.source f ∧
    (A.head e = A.head f ∨ (J.Adj (A.source e) (A.source f) ∧ A.color e = A.color f))

theorem competes_symm (J : Graph (Fin n)) {e f : A.Id} (h : A.Competes J e f) :
    A.Competes J f e := by
  refine ⟨Ne.symm h.1, ?_⟩
  rcases h.2 with sameHead | ⟨adj, sameColor⟩
  · exact .inl sameHead.symm
  · exact .inr ⟨J.adj_symm adj, sameColor.symm⟩

theorem source_head_card_le_one (x y : Fin n) :
    ((A.sourceOptions x) ∩ (A.headOptions y)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  rw [Finset.mem_inter, A.mem_sourceOptions, A.mem_headOptions] at he hf
  exact A.eq_of_source_head (he.1.trans hf.1.symm) (he.2.trans hf.2.symm)

private theorem source_color_card_le_one (x : Fin n) (c : Fin q) :
    ((A.sourceOptions x) ∩ (A.colorOptions c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  rw [Finset.mem_inter, A.mem_sourceOptions, A.mem_colorOptions] at he hf
  exact A.eq_of_source_color (he.1.trans hf.1.symm) (he.2.trans hf.2.symm)

theorem head_color_card_le_one (y : Fin n) (c : Fin q) :
    ((A.headOptions y) ∩ (A.colorOptions c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  rw [Finset.mem_inter, A.mem_headOptions, A.mem_colorOptions] at he hf
  exact A.eq_of_head_color (he.1.trans hf.1.symm) (he.2.trans hf.2.symm)

/-- Any row has at most one head competitor and at most one color
competitor of a specified proposal. -/
theorem competitor_row_card_le_two (J : Graph (Fin n)) (e : A.Id) (x : Fin n) :
    ((A.sourceOptions x).filter (A.Competes J e)).card ≤ 2 := by
  have subset : (A.sourceOptions x).filter (A.Competes J e) ⊆
      ((A.sourceOptions x) ∩ (A.headOptions (A.head e))) ∪ ((A.sourceOptions x) ∩ (A.colorOptions (A.color e))) := by
    intro f h
    obtain ⟨atRow, _, sameHead | ⟨_, sameColor⟩⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨atRow, A.mem_headOptions.mpr sameHead.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨atRow, A.mem_colorOptions.mpr sameColor.symm⟩)
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (A.source_head_card_le_one x _) (A.source_color_card_le_one x _)))

/-- Two options with distinct heads and colors have at most two common
competitors, since each possible crossing of their head and color names
determines a unique old edge and source. -/
theorem common_competitor_card_le_two (J : Graph (Fin n)) {e g : A.Id}
    (headDifferent : A.head e ≠ A.head g) (colorDifferent : A.color e ≠ A.color g) :
    (Finset.univ.filter (fun f => A.Competes J e f ∧ A.Competes J g f)).card ≤ 2 := by
  have subset : (Finset.univ.filter fun f => A.Competes J e f ∧ A.Competes J g f) ⊆
      ((A.headOptions (A.head e)) ∩ (A.colorOptions (A.color g))) ∪
      ((A.headOptions (A.head g)) ∩ (A.colorOptions (A.color e))) := by
    intro f h
    obtain ⟨_, a, b⟩ := Finset.mem_filter.mp h
    rcases a.2 with hd | ⟨_,cl⟩ <;> rcases b.2 with hd' | ⟨_,cl'⟩
    · exact False.elim (headDifferent (hd.trans hd'.symm))
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨A.mem_headOptions.mpr hd.symm, A.mem_colorOptions.mpr cl'.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨A.mem_headOptions.mpr hd'.symm, A.mem_colorOptions.mpr cl.symm⟩)
    · exact False.elim (colorDifferent (cl.trans cl'.symm))
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (A.head_color_card_le_one _ _) (A.head_color_card_le_one _ _)))

/-- The test classes used in the conditional comparison have at most
four options sharing a source, a head, or a color with the forced option. -/
theorem exceptional_options_card_le_four (J : Graph (Fin n)) (e : A.Id)
    (testedHead v : Fin n) (testedColor : Fin q)
    (differentHead : testedHead ≠ A.head e) (differentColor : testedColor ≠ A.color e) :
    (((A.headOptions testedHead) ∪ (A.colorNeighbors J v testedColor)).filter (fun f =>
      A.source f = A.source e ∨ A.head f = A.head e ∨ A.color f = A.color e)).card ≤ 4 := by
  let sH := (A.sourceOptions (A.source e)) ∩ (A.headOptions testedHead)
  let sC := (A.sourceOptions (A.source e)) ∩ (A.colorOptions testedColor)
  let hC := (A.headOptions (A.head e)) ∩ (A.colorOptions testedColor)
  let cH := (A.headOptions testedHead) ∩ (A.colorOptions (A.color e))
  have subset : (((A.headOptions testedHead) ∪ (A.colorNeighbors J v testedColor)).filter
      (fun f => A.source f = A.source e ∨ A.head f = A.head e ∨ A.color f = A.color e)) ⊆
      ((sH ∪ sC) ∪ (hC ∪ cH)) := by
    intro f h
    obtain ⟨family, same⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_union.mp family with atHead | atColor
    · have hd := A.mem_headOptions.mp atHead
      rcases same with atSource | atForcedHead | atForcedColor
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨A.mem_sourceOptions.mpr atSource, atHead⟩))
      · exact False.elim (differentHead (hd.symm.trans atForcedHead))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨atHead, A.mem_colorOptions.mpr atForcedColor⟩))
    · have cl := (A.mem_colorNeighbors.mp atColor).2
      rcases same with atSource | atForcedHead | atForcedColor
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨A.mem_sourceOptions.mpr atSource, A.mem_colorOptions.mpr cl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨A.mem_headOptions.mpr atForcedHead, A.mem_colorOptions.mpr cl⟩))
      · exact False.elim (differentColor (cl.symm.trans atForcedColor))
  have one := Nat.add_le_add (A.source_head_card_le_one (A.source e) testedHead)
    (A.source_color_card_le_one (A.source e) testedColor)
  have two := Nat.add_le_add (A.head_color_card_le_one (A.head e) testedColor)
    (A.head_color_card_le_one testedHead (A.color e))
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans one) ((Finset.card_union_le _ _).trans two)))

end

end OptionTable

end WeakTotalColoring

