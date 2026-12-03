import WeakTotalColoringMathlib.NarrowAssignments

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [Fintype B]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

def CrossProper (choice : L.Assignment) : Prop :=
  ∀ j k : L.Slot, j.1 ≠ k.1 → G.Adj (choice j).1 (choice k).1 → (choice j).2 ≠ (choice k).2

/-- The complete narrow-cell outcome, including fixed endpoints for
the pair and column stages in the dense blocks. -/
structure Result where
  choice : L.Assignment
  local_valid : L.LocallyValid old early choice
  cross_proper : L.CrossProper (G := G) choice
  early_outside : ∀ x, early.Domain x → ∀ b, x ∉ L.block b

namespace Result

variable {old L early} (result : L.Result old early)

omit [DecidableEq C] in
theorem eligible (j : L.Slot) : result.choice j ∈ L.eligible old early j.1 :=
  L.locallyValid_cell old early result.local_valid j

omit [DecidableEq C] in
theorem endpoints_in (j : L.Slot) : endpoints old (result.choice j) ⊆ L.block j.1 :=
  L.eligible_endpoints old (result.eligible j)

omit [DecidableEq C] in
theorem endpoints_disjoint {j k : L.Slot} (different : j ≠ k) :
    Disjoint (endpoints old (result.choice j)) (endpoints old (result.choice k)) := by
  by_cases same : j.1 = k.1
  · exact (L.locallyValid_compatible old early result.local_valid different same).2
  · exact (L.blocks_disjoint same).mono (result.endpoints_in j) (result.endpoints_in k)

theorem row_injective : Function.Injective (fun j => (result.choice j).1) := by
  intro j k same
  change (result.choice j).1 = (result.choice k).1 at same
  by_contra different
  exact Finset.disjoint_left.mp (result.endpoints_disjoint different)
    (row_mem_endpoints old (result.choice j)) (by rw [same]; exact row_mem_endpoints old _)

private def chosenColor (x : V) : Option C :=
  if h : ∃ j : L.Slot, (result.choice j).1 = x then some (result.choice (Classical.choose h)).2 else none

private def chosenHead (x : V) : Option V :=
  if h : ∃ j : L.Slot, (result.choice j).1 = x then head old (result.choice (Classical.choose h)) else none

private theorem chosenColor_eq_some (x : V) (c : C) :
    result.chosenColor x = some c ↔ ∃ j : L.Slot, (result.choice j).1 = x ∧ (result.choice j).2 = c := by
  unfold chosenColor
  split
  · rename_i present
    constructor
    · intro h
      exact ⟨Classical.choose present,Classical.choose_spec present,Option.some.inj h⟩
    · rintro ⟨j,hx,hc⟩
      have same := result.row_injective ((Classical.choose_spec present).trans hx.symm)
      rw [same,hc]
  · rename_i absent
    constructor
    · intro bad
      cases bad
    · rintro ⟨j,hx,_⟩
      exact (absent ⟨j,hx⟩).elim

private theorem chosenHead_eq_some (x y : V) :
    result.chosenHead x = some y ↔ ∃ j : L.Slot, (result.choice j).1 = x ∧ head old (result.choice j) = some y := by
  unfold chosenHead
  split
  · rename_i present
    constructor
    · intro h
      exact ⟨Classical.choose present,Classical.choose_spec present,h⟩
    · rintro ⟨j,hx,hy⟩
      have same := result.row_injective ((Classical.choose_spec present).trans hx.symm)
      rw [same]
      exact hy
  · rename_i absent
    constructor
    · intro bad
      cases bad
    · rintro ⟨j,hx,_⟩
      exact (absent ⟨j,hx⟩).elim

def selection : Selection old where
  colors := {
    color := result.chosenColor
    proper := by
      intro x y c edge hx hy
      obtain ⟨j,hj,hjc⟩ := (result.chosenColor_eq_some x c).mp hx
      obtain ⟨k,hk,hkc⟩ := (result.chosenColor_eq_some y c).mp hy
      have adjacent : G.Adj (result.choice j).1 (result.choice k).1 := hj.symm ▸ hk.symm ▸ edge
      have different : j ≠ k := by
        intro eq
        rw [eq] at adjacent
        simp [Graph.Adj,G.loopless] at adjacent
      by_cases same : j.1 = k.1
      · exact (L.locallyValid_compatible old early result.local_valid different same).1 (hjc.trans hkc.symm)
      · exact result.cross_proper j k same adjacent (hjc.trans hkc.symm) }
  head := result.chosenHead
  head_colored := by
    intro x y h
    obtain ⟨j,hj,_⟩ := (result.chosenHead_eq_some x y).mp h
    exact ⟨(result.choice j).2,(result.chosenColor_eq_some x _).mpr ⟨j,hj,rfl⟩⟩
  head_spec := by
    intro x y c hc
    obtain ⟨j,hj,hjc⟩ := (result.chosenColor_eq_some x c).mp hc
    constructor
    · intro hy
      obtain ⟨k,hk,hky⟩ := (result.chosenHead_eq_some x y).mp hy
      have eq := result.row_injective (hj.trans hk.symm)
      subst k
      exact hj ▸ hjc ▸ (head_eq_some old (result.choice j) y).mp hky
    · intro hCell
      exact (result.chosenHead_eq_some x y).mpr ⟨j,hj,(head_eq_some old (result.choice j) y).mpr
        (hj.symm ▸ hjc.symm ▸ hCell)⟩
  incoming_unique := by
    intro x y h first second
    obtain ⟨j,hjx,hjh⟩ := (result.chosenHead_eq_some x h).mp first
    obtain ⟨k,hky,hkh⟩ := (result.chosenHead_eq_some y h).mp second
    have eq : j = k := by
      by_contra different
      exact Finset.disjoint_left.mp (result.endpoints_disjoint different)
        ((mem_endpoints old (result.choice j) h).mpr (.inr hjh))
        ((mem_endpoints old (result.choice k) h).mpr (.inr hkh))
    exact hjx.symm.trans (eq ▸ hky)

theorem selection_color (x : V) (c : C) :
    result.selection.colors.color x = some c ↔
      ∃ j : L.Slot, (result.choice j).1 = x ∧ (result.choice j).2 = c :=
  result.chosenColor_eq_some x c

theorem selection_head (x y : V) :
    result.selection.HasArc x y ↔ ∃ j : L.Slot, (result.choice j).1 = x ∧ head old (result.choice j) = some y :=
  result.chosenHead_eq_some x y

theorem compatible_early : early.Compatibility result.selection := by
  constructor
  · rintro x before ⟨c,hc⟩
    obtain ⟨j,hj,_⟩ := (result.selection_color x c).mp hc
    exact result.early_outside x before j.1 (hj ▸ result.endpoints_in j (row_mem_endpoints old _))
  · intro x y c edge before after
    obtain ⟨j,hj,hjc⟩ := (result.selection_color y c).mp after
    have policy := (L.mem_eligible old early j.1 _).mp (result.eligible j)
    exact policy.2.1 x (hj.symm ▸ edge) (hjc.symm ▸ before)
  · intro x y h before after
    obtain ⟨j,_,hHead⟩ := (result.selection_head y h).mp after
    have policy := (L.mem_eligible old early j.1 _).mp (result.eligible j)
    exact policy.2.2 x h hHead before

def chosenColors (b : B) : Finset C :=
  Finset.univ.image (fun i : Fin (L.need b) => (result.choice ⟨b,i⟩).2)

def chosenRows (b : B) : Finset V :=
  Finset.univ.image (fun i : Fin (L.need b) => (result.choice ⟨b,i⟩).1)

def usedVertices (b : B) : Finset V :=
  Finset.univ.biUnion (fun i : Fin (L.need b) => endpoints old (result.choice ⟨b,i⟩))

theorem chosenColors_subset (b : B) : result.chosenColors b ⊆ L.narrowColors b := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact L.eligible_color_mem old early (result.eligible ⟨b,i⟩)

theorem chosenColors_card (b : B) : (result.chosenColors b).card = L.need b := by
  unfold chosenColors
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro x y eq
  by_contra different
  have hNe : (⟨b,x⟩ : L.Slot) ≠ ⟨b,y⟩ := fun h =>
    different (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact (L.locallyValid_compatible old early result.local_valid hNe rfl).1 eq

theorem chosenRows_card (b : B) : (result.chosenRows b).card = L.need b := by
  unfold chosenRows
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro x y equal
  have h := result.row_injective (show (result.choice (⟨b,x⟩ : L.Slot)).1 = (result.choice ⟨b,y⟩).1 from equal)
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

omit [DecidableEq C] in
theorem selectedRow_mem_goodRows (b : B) : result.chosenRows b ⊆ L.goodRows b := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  have h := ((L.mem_eligible old early b _).mp (result.eligible ⟨b,i⟩)).1
  exact ((L.mem_raw old b _).mp h).1

omit [DecidableEq C] in
theorem usedVertices_subset (b : B) : result.usedVertices b ⊆ L.block b := by
  intro v hv
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
  exact result.endpoints_in ⟨b,i⟩ hi

def omittedNarrow (b : B) : Finset C := L.narrowColors b \ result.chosenColors b

theorem omittedNarrow_card (b : B) :
    (result.omittedNarrow b).card = min (L.narrowColors b).card (L.omissionCount b) := by
  unfold omittedNarrow
  rw [Finset.card_sdiff_of_subset (result.chosenColors_subset b),result.chosenColors_card]
  unfold need
  omega

/-- Omit every unselected narrow color, then choose the additional
omissions outside the narrow palette when necessary. -/
theorem exists_omittedColors [Fintype C] (b : B) (room : L.omissionCount b ≤ Fintype.card C) :
    ∃ omitted : Finset C, omitted.card = L.omissionCount b ∧
      omitted ∩ L.narrowColors b = result.omittedNarrow b ∧ Disjoint omitted (result.chosenColors b) := by
  let other := (Finset.univ : Finset C) \ L.narrowColors b
  have otherCard : other.card = Fintype.card C - (L.narrowColors b).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have enough : L.omissionCount b - (result.omittedNarrow b).card ≤ other.card := by
    rw [result.omittedNarrow_card,otherCard]
    omega
  obtain ⟨extras,hExtras,count⟩ := Finset.exists_subset_card_eq enough
  have hOther (c : C) (hc : c ∈ extras) : c ∉ L.narrowColors b := (Finset.mem_sdiff.mp (hExtras hc)).2
  have hOmitted : result.omittedNarrow b ⊆ L.narrowColors b := Finset.sdiff_subset
  have hDisj : Disjoint (result.omittedNarrow b) extras := Finset.disjoint_left.mpr (fun c hc he => hOther c he (hOmitted hc))
  refine ⟨result.omittedNarrow b ∪ extras,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hDisj,count,result.omittedNarrow_card]
    omega
  · ext c
    constructor
    · intro hc
      obtain ⟨listed,narrow⟩ := Finset.mem_inter.mp hc
      exact (Finset.mem_union.mp listed).elim id (fun h => (hOther c h narrow).elim)
    · intro h
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h,hOmitted h⟩
  · apply Finset.disjoint_left.mpr
    intro c hc kept
    rcases Finset.mem_union.mp hc with h | h
    · exact (Finset.mem_sdiff.mp h).2 kept
    · exact hOther c h (result.chosenColors_subset b kept)

end Result
end
end WeakTotalColoring.NarrowCells.Layout
