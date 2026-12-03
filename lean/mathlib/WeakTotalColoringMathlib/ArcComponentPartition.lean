import WeakTotalColoringMathlib.ArcComponents

namespace WeakTotalColoring.StarSegmentation

universe u
variable {X : Type u} {next : X → Option X}

noncomputable section
open scoped Classical

namespace ArcComponent
variable (comp : ArcComponent next)

def vertexSet : Finset X := Finset.univ.image comp.leaf

theorem mem_vertexSet (x : X) : x ∈ comp.vertexSet ↔ ∃ i, comp.leaf i = x := by
  rw [vertexSet, Finset.mem_image]
  simp

theorem successor_in_set {x y : X} (mem : x ∈ comp.vertexSet) (arc : next x = some y) :
    y ∈ comp.vertexSet := by
  obtain ⟨i, rfl⟩ := (comp.mem_vertexSet x).mp mem
  rw [comp.outgoing] at arc
  cases h : componentSuccessor comp.cyclic i with
  | none => simp [h] at arc
  | some j => exact (comp.mem_vertexSet y).mpr ⟨j, by simpa [h] using arc⟩

theorem predecessor_in_set {x y : X} (mem : y ∈ comp.vertexSet) (arc : next x = some y) :
    x ∈ comp.vertexSet := by
  obtain ⟨i, rfl⟩ := (comp.mem_vertexSet y).mp mem
  exact (comp.mem_vertexSet x).mpr (comp.incoming i x arc)

theorem follow_stays_in_set {x y : X} {i : Nat} (mem : x ∈ comp.vertexSet)
    (path : follow next x i = some y) : y ∈ comp.vertexSet := by
  induction i generalizing y with
  | zero => have eq : x = y := Option.some.inj path; exact eq ▸ mem
  | succ i ih =>
    obtain ⟨z, first, last⟩ := follow_succ_some path
    exact comp.successor_in_set (ih first) last

theorem follow_enters_only_from_set {x y : X} {i : Nat} (mem : y ∈ comp.vertexSet)
    (path : follow next x i = some y) : x ∈ comp.vertexSet := by
  induction i generalizing y with
  | zero => have eq : x = y := Option.some.inj path; exact eq.symm ▸ mem
  | succ i ih =>
    obtain ⟨z, first, last⟩ := follow_succ_some path
    exact ih (comp.predecessor_in_set mem last) first

theorem leaf_arc (i : Fin comp.length) (advance : i.val+1 < comp.length) :
    next (comp.leaf i) = some (comp.leaf ⟨i.val+1, advance⟩) := by
  rw [comp.outgoing]
  cases comp.cyclic <;> simp [componentSuccessor, OrderedLeaves.pathSuccessor, cycleNext, advance]

theorem leaves_connected (i j : Fin comp.length) (order : i.val ≤ j.val) :
    follow next (comp.leaf i) (j.val-i.val) = some (comp.leaf j) := by
  have reach (l : Nat) (inside : i.val+l < comp.length) :
      follow next (comp.leaf i) l = some (comp.leaf ⟨i.val+l, inside⟩) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have before : i.val+l < comp.length := by omega
      have one : i.val+l+1 < comp.length := inside
      rw [follow, ih before, Option.bind_some, comp.leaf_arc ⟨i.val+l, before⟩ one]
      exact congrArg (some ∘ comp.leaf) (Fin.ext (Nat.add_assoc i.val l 1))
  have eq : i.val+(j.val-i.val) = j.val := by omega
  have h := reach (j.val-i.val) (by rw [eq]; exact j.isLt)
  have valEq : (⟨i.val+(j.val-i.val), by rw [eq]; exact j.isLt⟩ : Fin comp.length) = j := Fin.ext eq
  rwa [valEq] at h

theorem vertexSet_eq_of_common (other : ArcComponent next) {x : X}
    (one : x ∈ comp.vertexSet) (two : x ∈ other.vertexSet) : comp.vertexSet = other.vertexSet := by
  have included (A B : ArcComponent next) (a : x ∈ A.vertexSet) (b : x ∈ B.vertexSet) :
      A.vertexSet ⊆ B.vertexSet := by
    intro y hy
    obtain ⟨i, e⟩ := (A.mem_vertexSet x).mp a
    obtain ⟨j, f⟩ := (A.mem_vertexSet y).mp hy
    rcases Nat.le_total i.val j.val with forward | reverse
    · have reaches := A.leaves_connected i j forward
      rw [e, f] at reaches
      exact B.follow_stays_in_set b reaches
    · have reaches := A.leaves_connected j i reverse
      rw [e, f] at reaches
      exact B.follow_enters_only_from_set b reaches
  exact Finset.Subset.antisymm (included comp other one two) (included other comp two one)

end ArcComponent

variable [Fintype X]

private def componentAt (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b) (x : X) : ArcComponent next :=
  (exists_arc_component next @injective x).choose

private theorem mem_componentAt (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b) (x : X) :
    x ∈ (componentAt next @injective x).vertexSet :=
  ((componentAt next @injective x).mem_vertexSet x).mpr (exists_arc_component next @injective x).choose_spec

def arcComponentSets (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b) : Finset (Finset X) :=
  Finset.univ.image (fun x => (componentAt next @injective x).vertexSet)

theorem arcComponentSets_has_shape (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    {s : Finset X} (mem : s ∈ arcComponentSets next @injective) :
    ∃ comp : ArcComponent next, comp.vertexSet = s := by
  obtain ⟨x, _, same⟩ := Finset.mem_image.mp mem
  exact ⟨componentAt next @injective x, same⟩

theorem arcComponentSets_one (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b) (x : X) :
    ∃! s, s ∈ arcComponentSets next @injective ∧ x ∈ s := by
  let comp := componentAt next @injective x
  have atComp := mem_componentAt next @injective x
  refine ⟨comp.vertexSet, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, atComp⟩, ?_⟩
  intro other witness
  obtain ⟨shape, rfl⟩ := arcComponentSets_has_shape next @injective witness.1
  exact shape.vertexSet_eq_of_common comp witness.2 atComp

end
end WeakTotalColoring.StarSegmentation
