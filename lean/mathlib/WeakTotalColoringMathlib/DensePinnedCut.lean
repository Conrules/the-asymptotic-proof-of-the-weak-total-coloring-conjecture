import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Image

namespace WeakTotalColoring.DenseAssignments

open scoped Classical
noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

def IsEnd (e : V × V) (x : V) : Prop := x = e.1 ∨ x = e.2

def DisjointEnds (edges : Finset (V × V)) : Prop :=
  ∀ e ∈ edges, ∀ f ∈ edges, ∀ v, IsEnd e v → IsEnd f v → e = f

/-- Fix the pair and narrow-edge cut constraints simultaneously. A narrow
edge ending at a pair source places its own source on the other side. -/
theorem exists_pair_narrow_cut (pairSources pairHeads : Finset V) (narrow : Finset (V × V))
    (apart : Disjoint pairSources pairHeads)
    (narrowSources : ∀ e ∈ narrow, e.1 ∉ pairSources)
    (narrowHeads : ∀ e ∈ narrow, ∀ x, IsEnd e x → x ∉ pairHeads)
    (loopless : ∀ e ∈ narrow, e.1 ≠ e.2) (separate : DisjointEnds narrow) :
    ∃ bit : V → Bool, (∀ x ∈ pairSources, bit x = false) ∧
      (∀ x ∈ pairHeads, bit x = true) ∧ ∀ e ∈ narrow, bit e.1 ≠ bit e.2 := by
  let mark (e : V × V) := if e.2 ∈ pairSources then e.1 else e.2
  let one := pairHeads ∪ narrow.image mark
  have ownEnd (e : V × V) : IsEnd e (mark e) := by
    by_cases h : e.2 ∈ pairSources <;> simp [IsEnd,mark,h]
  have markerClear (e : V × V) (present : e ∈ narrow) : mark e ∉ pairSources := by
    by_cases h : e.2 ∈ pairSources
    · simpa only [mark, if_pos h] using narrowSources e present
    · simpa only [mark, if_neg h] using h
  have oneOfEnds (e : V × V) (present : e ∈ narrow) (x : V) (endpoint : IsEnd e x) :
      x ∈ one ↔ x = mark e := by
    constructor
    · intro xOne
      rcases Finset.mem_union.mp xOne with pair | selected
      · exact False.elim (narrowHeads e present x endpoint pair)
      · obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp selected
        have here : IsEnd f x := eq ▸ ownEnd f
        rw [separate f hf e present x here endpoint] at eq
        exact eq.symm
    · rintro rfl
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ present)
  refine ⟨fun x => decide (x ∈ one), ?_, ?_, ?_⟩
  · intro x pair
    apply decide_eq_false
    intro xOne
    rcases Finset.mem_union.mp xOne with head | marked
    · exact Finset.disjoint_left.mp apart pair head
    · obtain ⟨e, included, eq⟩ := Finset.mem_image.mp marked
      exact markerClear e included (eq.symm ▸ pair)
  · intro x inHeads
    exact decide_eq_true (Finset.mem_union_left _ inHeads)
  · intro e present
    have left := oneOfEnds e present e.1 (.inl rfl)
    have right := oneOfEnds e present e.2 (.inr rfl)
    by_cases hit : e.2 ∈ pairSources
    · have first : e.1 ∈ one := left.mpr (by simp [mark,hit])
      have second : e.2 ∉ one := fun yes => (loopless e present).symm (by simpa [mark,hit] using right.mp yes)
      simp [first,second]
    · have first : e.1 ∉ one := fun yes => loopless e present (by simpa [mark,hit] using left.mp yes)
      have second : e.2 ∈ one := right.mpr (by simp [mark,hit])
      simp [first,second]

/-- Fixing additional disjoint moderate-column edges preserves all
previously pinned bits when their endpoints avoid the already pinned set. -/
theorem exists_column_cut_extension (fixed : Finset V) (initial : V → Bool) (edges : Finset (V × V))
    (fresh : ∀ e ∈ edges, ∀ x, IsEnd e x → x ∉ fixed)
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2) (separate : DisjointEnds edges) :
    ∃ bit : V → Bool, (∀ x ∈ fixed, bit x = initial x) ∧ ∀ e ∈ edges, bit e.1 ≠ bit e.2 := by
  let sources := edges.image Prod.fst
  let heads := edges.image Prod.snd
  let bit : V → Bool := fun x => if x ∈ heads then true else if x ∈ sources then false else initial x
  have disjoint : Disjoint sources heads := by
    apply Finset.disjoint_left.mpr
    intro x hs hh
    obtain ⟨e, he, eq⟩ := Finset.mem_image.mp hs
    obtain ⟨f, hf, other⟩ := Finset.mem_image.mp hh
    have exactE := separate e he f hf x (.inl eq.symm) (.inr other.symm)
    subst f
    exact loopless e he (eq.trans other.symm)
  refine ⟨bit, ?_, ?_⟩
  · intro x fixedX
    have noSource : x ∉ sources := by
      intro h
      obtain ⟨e,he,same⟩ := Finset.mem_image.mp h
      exact fresh e he x (.inl same.symm) fixedX
    have noHead : x ∉ heads := by
      intro h
      obtain ⟨e,he,same⟩ := Finset.mem_image.mp h
      exact fresh e he x (.inr same.symm) fixedX
    simp [bit,noHead,noSource]
  · intro e present
    have source : e.1 ∈ sources := Finset.mem_image_of_mem _ present
    have head : e.2 ∈ heads := Finset.mem_image_of_mem _ present
    have noHead : e.1 ∉ heads := Finset.disjoint_left.mp disjoint source
    simp [bit,source,head,noHead]

end
end WeakTotalColoring.DenseAssignments
