import WeakTotalColoringMathlib.OptionTerminalSelection
import WeakTotalColoring.PointChoices

namespace WeakTotalColoring.OptionTable

noncomputable section
open scoped Classical
open PointChoices

variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

private def selectedColor (choice : A.Outcome) (x : Fin n) : Option (Fin q) :=
  (choice x).map (fun i => A.color ⟨x,i⟩)

private def selectedHead (choice : A.Outcome) (x : Fin n) : Option (Fin n) :=
  (choice x).map (fun i => A.head ⟨x,i⟩)

private theorem selectedColor_eq_some (choice : A.Outcome) (x : Fin n) (c : Fin q) :
    A.selectedColor choice x = some c ↔
      ∃ i : Fin (A.row x).length, A.Selects choice ⟨x,i⟩ ∧ A.color ⟨x,i⟩ = c :=
  Option.map_eq_some_iff

private theorem selectedHead_eq_some (choice : A.Outcome) (x h : Fin n) :
    A.selectedHead choice x = some h ↔
      ∃ i : Fin (A.row x).length, A.Selects choice ⟨x,i⟩ ∧ A.head ⟨x,i⟩ = h :=
  Option.map_eq_some_iff

variable {J : Graph (Fin n)} {choice : A.Outcome}

/-- A compatible option choice is a proper partial vertex coloring
whose erased heads are exactly the heads stored in its chosen options. -/
def toPointChoices (valid : A.CompatibleSelection J choice)
    (containsAdjacency : ∀ e f : A.Id, G.Adj (A.source e) (A.source f) →
      J.Adj (A.source e) (A.source f)) : Selection old where
  colors := {
    color := A.selectedColor choice
    proper := by
      intro x y c adjacent hx hy
      obtain ⟨i,hi,hCi⟩ := (A.selectedColor_eq_some choice x c).mp hx
      obtain ⟨j,hj,hCj⟩ := (A.selectedColor_eq_some choice y c).mp hy
      exact valid.color_compatible A hi hj (containsAdjacency ⟨x,i⟩ ⟨y,j⟩ adjacent) (hCi.trans hCj.symm) }
  head := A.selectedHead choice
  head_colored := by
    intro x y hy
    obtain ⟨i,hi,_⟩ := (A.selectedHead_eq_some choice x y).mp hy
    exact ⟨A.color ⟨x,i⟩, (A.selectedColor_eq_some choice x _).mpr ⟨i,hi,rfl⟩⟩
  head_spec := by
    intro x y c hc
    obtain ⟨i,hi,hCi⟩ := (A.selectedColor_eq_some choice x c).mp hc
    have canonical : old.HeadCell x c (A.head ⟨x,i⟩) := hCi ▸ A.headCell ⟨x,i⟩
    constructor
    · intro hy
      obtain ⟨j,hj,hHj⟩ := (A.selectedHead_eq_some choice x y).mp hy
      have hSame : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      exact hHj ▸ canonical
    · intro hCell
      exact (A.selectedHead_eq_some choice x y).mpr ⟨i,hi,old.headCell_unique_head canonical hCell⟩
  incoming_unique := by
    intro x y h hx hy
    obtain ⟨i,hi,hHi⟩ := (A.selectedHead_eq_some choice x h).mp hx
    obtain ⟨j,hj,hHj⟩ := (A.selectedHead_eq_some choice y h).mp hy
    exact valid.head_unique A hi hj (hHi.trans hHj.symm)

variable (valid : A.CompatibleSelection J choice)
    (containsAdjacency : ∀ e f : A.Id, G.Adj (A.source e) (A.source f) →
      J.Adj (A.source e) (A.source f))

theorem toPointChoices_domain (x : Fin n) :
    (A.toPointChoices valid containsAdjacency).Domain x ↔ 0 < (A.row x).length := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨i,_,_⟩ := (A.selectedColor_eq_some choice x c).mp hc
    exact Nat.zero_lt_of_lt i.isLt
  · intro positive
    obtain ⟨i,hi⟩ := valid.complete x positive
    exact ⟨A.color ⟨x,i⟩, (A.selectedColor_eq_some choice x _).mpr ⟨i,hi,rfl⟩⟩

theorem toPointChoices_color (x : Fin n) (c : Fin q) :
    (A.toPointChoices valid containsAdjacency).colors.color x = some c ↔
      ∃ i : Fin (A.row x).length, A.Selects choice ⟨x,i⟩ ∧ A.color ⟨x,i⟩ = c :=
  A.selectedColor_eq_some choice x c

theorem toPointChoices_head (x h : Fin n) :
    (A.toPointChoices valid containsAdjacency).HasArc x h ↔
      ∃ i : Fin (A.row x).length, A.Selects choice ⟨x,i⟩ ∧ A.head ⟨x,i⟩ = h :=
  A.selectedHead_eq_some choice x h

/-- Each surviving sparse option crosses the global cut, avoids earlier
colors in the source conflict graph, avoids narrow colors on original
neighbors, and points to a head unused by both earlier stages. -/
structure SparseOptionAllowed (early narrow : Selection old) (bit : Fin n → Bool) (e : A.Id) : Prop where
  crosses : bit (A.source e) ≠ bit (A.head e)
  early_color : ∀ x, J.Adj x (A.source e) → early.colors.color x ≠ some (A.color e)
  narrow_color : ∀ x, G.Adj x (A.source e) → narrow.colors.color x ≠ some (A.color e)
  early_head : ∀ x, early.head x ≠ some (A.head e)
  narrow_head : ∀ x, narrow.head x ≠ some (A.head e)

/-- Completed sparse colors, ready to use while completing dense blocks. -/
structure SparseCompletion (sparse : Finset (Fin n)) (early narrow : Selection old) (bit : Fin n → Bool) where
  selection : Selection old
  domain : ∀ x, selection.Domain x ↔ x ∈ sparse
  crosses : selection.Crosses bit
  compatible_narrow : selection.Compatibility narrow
  retains_earlier : ∀ x c, early.colors.color x = some c → selection.colors.color x = some c

include valid containsAdjacency in
/-- Merge the rounded lists with the sparse choices already made, and
verify head uniqueness, properness, the shared cut, and compatibility
with all fixed narrow assignments. -/
def completeSparse (sparse : Finset (Fin n)) (early narrow : Selection old) (bit : Fin n → Bool)
    (list_domain : ∀ x, 0 < (A.row x).length ↔ x ∈ sparse ∧ ¬ early.Domain x)
    (early_domain : ∀ x, early.Domain x → x ∈ sparse)
    (narrow_domain : ∀ x, narrow.Domain x → x ∉ sparse)
    (early_cut : early.Crosses bit) (early_narrow : early.Compatibility narrow)
    (adjacentEarly : ∀ x (e : A.Id), early.Domain x → G.Adj x (A.source e) → J.Adj x (A.source e))
    (allowed : ∀ e : A.Id, A.SparseOptionAllowed (J := J) early narrow bit e) :
    SparseCompletion sparse early narrow bit := by
  let finish := A.toPointChoices valid containsAdjacency
  have hFinish (x : Fin n) : finish.Domain x ↔ x ∈ sparse ∧ ¬ early.Domain x :=
    (A.toPointChoices_domain valid containsAdjacency x).trans (list_domain x)
  have earlyOK : early.Compatibility finish := by
    constructor
    · intro x hx hy
      exact ((hFinish x).mp hy).2 hx
    · intro x y c edge cx cy
      obtain ⟨i,_,hC⟩ := (A.toPointChoices_color valid containsAdjacency y c).mp cy
      exact (allowed ⟨y,i⟩).early_color x (adjacentEarly x ⟨y,i⟩ ⟨c,cx⟩ edge) (hC.symm ▸ cx)
    · intro x y h hx hy
      obtain ⟨i,_,hH⟩ := (A.toPointChoices_head valid containsAdjacency y h).mp hy
      exact (allowed ⟨y,i⟩).early_head x (hH.symm ▸ hx)
  have finishCut : finish.Crosses bit := by
    intro x h hh
    obtain ⟨i,_,hH⟩ := (A.toPointChoices_head valid containsAdjacency x h).mp hh
    exact hH ▸ (allowed ⟨x,i⟩).crosses
  let merged := early.merge finish earlyOK
  have hDomain (x : Fin n) : merged.Domain x ↔ x ∈ sparse := by
    rw [Selection.merge_domain, hFinish]
    exact ⟨fun he => he.elim (early_domain x) And.left, fun hx => by
      by_cases h : early.Domain x
      · exact .inl h
      · exact .inr ⟨hx,h⟩⟩
  refine ⟨merged,hDomain,Selection.merge_crosses earlyOK bit early_cut finishCut,?_,?_⟩
  · constructor
    · intro x hx hy
      exact narrow_domain x hy ((hDomain x).mp hx)
    · intro x y c edge cx cy
      change (early.colors.color x).or (finish.colors.color x) = some c at cx
      rcases Option.or_eq_some_iff.mp cx with h | ⟨_,h⟩
      · exact early_narrow.adjacent edge h cy
      · obtain ⟨i,_,hC⟩ := (A.toPointChoices_color valid containsAdjacency x c).mp h
        exact (allowed ⟨x,i⟩).narrow_color y (G.adj_symm edge) (hC.symm ▸ cy)
    · intro x y h hx hy
      rcases (Selection.merge_hasArc earlyOK x h).mp hx with first | last
      · exact early_narrow.heads first hy
      · obtain ⟨i,_,hH⟩ := (A.toPointChoices_head valid containsAdjacency x h).mp last
        exact (allowed ⟨x,i⟩).narrow_head y (hH.symm ▸ hy)
  · intro x c h
    exact Selection.merge_preserves_earlier_color earlyOK h

end
end WeakTotalColoring.OptionTable
