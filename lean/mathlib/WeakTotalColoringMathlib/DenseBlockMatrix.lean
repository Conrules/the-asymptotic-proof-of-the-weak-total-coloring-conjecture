import WeakTotalColoring.RainbowCut
import WeakTotalColoringMathlib.NeutralResidual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

namespace WeakTotalColoring.NeutralSelection.BlockData

open Rainbow
open scoped Classical BigOperators
noncomputable section

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : Graph V} (old : EdgeColoring G C) (data : BlockData V C)

abbrev Row := ↥data.rows
abbrev Column := ↥data.colors

def matrix : Matrix data.Row data.Column V := fun r c =>
  if h : data.allowed r c ∧ ∃ z ∈ data.heads, old.HeadCell r c z then some h.2.choose else none

omit [DecidableEq V] [DecidableEq C] in
theorem matrix_cell_iff (r : data.Row) (c : data.Column) (z : V) :
    (data.matrix old).Cell r c z ↔
      data.allowed r c ∧ z ∈ data.heads ∧ old.HeadCell r c z := by
  unfold Matrix.Cell matrix
  split
  · next allowed =>
    constructor
    · intro eq
      have same := Option.some.inj eq
      exact ⟨allowed.1,same ▸ allowed.2.choose_spec⟩
    · intro needed
      exact congrArg some (old.headCell_unique_head allowed.2.choose_spec.2 needed.2.2)
  · next absent =>
    constructor
    · intro eq
      cases eq
    · intro present
      exact False.elim (absent ⟨present.1,z,present.2⟩)

def presentation : HeadPresentation old (data.matrix old) where
  vertex := Subtype.val
  oldColor := Subtype.val
  vertex_injective := Subtype.val_injective
  oldColor_injective := Subtype.val_injective
  cell r c z h := ((data.matrix_cell_iff old r c z).mp h).2.2

def shape : Shape data.Row data.Column where
  rows := Finset.univ.toList
  colors := Finset.univ.toList
  rows_nodup := Finset.nodup_toList _
  colors_nodup := Finset.nodup_toList _
  mem_rows _ := by simp
  mem_colors _ := by simp

omit [DecidableEq V] [DecidableEq C] in
theorem shape_rows : data.shape.rows.length = data.rows.card := by
  simp [shape]

omit [DecidableEq V] [DecidableEq C] in
theorem shape_colors : data.shape.colors.length = data.colors.card := by
  simp [shape]

omit [DecidableEq V] [DecidableEq C] in
theorem shape_balanced : data.shape.rows.length = data.shape.colors.length := by
  rw [shape_rows,shape_colors,data.balanced]

private theorem countP_univ {X : Type*} [Fintype X] [DecidableEq X] (p : X → Bool) :
    Finset.univ.toList.countP p = ((Finset.univ : Finset X).filter (fun a => p a)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter p),
    List.toFinset_filter, Finset.toList_toFinset]

/-- The matrix count is the finite count of its actual cells, with
each row and column represented by its membership subtype. -/
theorem matrix_head_count (z : V) :
    Matrix.headMultiplicity data.shape (data.matrix old) z =
      ((Finset.univ : Finset (data.Row × data.Column)).filter
        (fun e => (data.matrix old).Cell e.1 e.2 z)).card := by
  unfold Matrix.headMultiplicity shape
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  simp_rw [countP_univ, decide_eq_true_eq]
  let weight (e : data.Row × data.Column) : Nat := if (data.matrix old).Cell e.1 e.2 z then 1 else 0
  calc
    _ = ∑ r : data.Row, ∑ c : data.Column, weight (r,c) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (Finset.sum_boole (R := Nat) (fun c => (data.matrix old).Cell r c z) Finset.univ).symm
    _ = ∑ e : data.Row × data.Column, weight e := by
      rw [← Finset.univ_product_univ,Finset.sum_product]
    _ = _ := Finset.sum_boole (R := Nat)
      (fun e : data.Row × data.Column => (data.matrix old).Cell e.1 e.2 z) Finset.univ

/-- The multiplicity used by the rainbow-cut module is bounded by
the same physical head count used in the neutral information. -/
theorem matrix_head_count_le (z : V) :
    Matrix.headMultiplicity data.shape (data.matrix old) z ≤
      (headMatching G old data.rows data.colors z data.allowed).cells.card := by
  rw [matrix_head_count]
  let src := (Finset.univ : Finset (data.Row × data.Column)).filter
    (fun e => (data.matrix old).Cell e.1 e.2 z)
  let val : data.Row × data.Column → V × C := fun e => (e.1.val,e.2.val)
  have injective : Function.Injective val := by
    intro a b same
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same))
  change src.card ≤ _
  rw [← Finset.card_image_of_injective src injective]
  apply Finset.card_le_card
  apply Finset.image_subset_iff.mpr
  intro e present
  have label := (data.matrix_cell_iff old e.1 e.2 z).mp (Finset.mem_filter.mp present).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e.1.property,e.2.property⟩,label.1,label.2.2⟩

theorem matrix_head_count_of_outside (z : V) (outside : z ∉ data.heads) :
    Matrix.headMultiplicity data.shape (data.matrix old) z = 0 := by
  rw [matrix_head_count, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e present
  exact outside ((data.matrix_cell_iff old e.1 e.2 z).mp (Finset.mem_filter.mp present).2).2.1

/-- A supported position records a unique old edge at an allowed head. -/
def supported (x : V) (c : C) : Prop :=
  data.allowed x c ∧ ∃ z ∈ data.heads, old.HeadCell x c z

omit [DecidableEq V] [DecidableEq C] in
theorem matrix_isSome_iff (r : data.Row) (c : data.Column) :
    (data.matrix old r c).isSome = true ↔ data.supported old r c := by
  unfold supported matrix
  by_cases yes : data.allowed r c ∧ ∃ z ∈ data.heads, old.HeadCell r c z <;> simp [yes]

private theorem card_subtype_filter {X : Type*} [DecidableEq X] (s : Finset X) (p : X → Prop) :
    ((Finset.univ : Finset ↥s).filter (fun x => p x.val)).card =
      (s.filter (fun x => p x)).card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  constructor
  · intro found
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp found
    exact Finset.mem_filter.mpr ⟨a.property,(Finset.mem_filter.mp ha).2⟩
  · intro found
    obtain ⟨member,h⟩ := Finset.mem_filter.mp found
    exact Finset.mem_image.mpr ⟨⟨x,member⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

omit [DecidableEq V] in
theorem matrix_rowDegree (r : data.Row) :
    Matrix.rowDegree data.shape (data.matrix old) r = (data.colors.filter (data.supported old r)).card := by
  unfold Matrix.rowDegree shape
  rw [countP_univ]
  have eq : ((Finset.univ : Finset data.Column).filter (fun c => (data.matrix old r c).isSome)) =
      (Finset.univ : Finset data.Column).filter (fun c : data.Column => data.supported old r c.val) := by
    ext c
    simp [matrix_isSome_iff]
  rw [eq]
  exact card_subtype_filter data.colors _

omit [DecidableEq C] in
theorem matrix_columnDegree (c : data.Column) :
    Matrix.columnDegree data.shape (data.matrix old) c = (data.rows.filter (fun x => data.supported old x c)).card := by
  unfold Matrix.columnDegree shape
  rw [countP_univ]
  have eq : ((Finset.univ : Finset data.Row).filter (fun r => (data.matrix old r c).isSome)) =
      (Finset.univ : Finset data.Row).filter (fun r : data.Row => data.supported old r.val c) := by
    ext r
    simp [matrix_isSome_iff]
  rw [eq]
  exact card_subtype_filter data.rows (fun x : V => data.supported old x c.val)

omit [DecidableEq V] in
theorem matrix_row_loss (r : data.Row) :
    Matrix.rowDegree data.shape (data.matrix old) r +
      (data.colors.filter (fun c => ¬ data.supported old r c)).card = data.shape.colors.length := by
  rw [matrix_rowDegree,shape_colors]
  exact Finset.card_filter_add_card_filter_not _

omit [DecidableEq C] in
theorem matrix_column_loss (c : data.Column) :
    Matrix.columnDegree data.shape (data.matrix old) c +
      (data.rows.filter (fun x => ¬ data.supported old x c)).card = data.shape.rows.length := by
  rw [matrix_columnDegree,shape_rows]
  exact Finset.card_filter_add_card_filter_not _

end
end WeakTotalColoring.NeutralSelection.BlockData
