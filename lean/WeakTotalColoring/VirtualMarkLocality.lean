import WeakTotalColoring.VirtualAuxiliary

namespace WeakTotalColoring.VirtualAuxiliary

universe u

variable {V : Type u} (G : Graph V)

/-- In two mark configurations, a changed mark affects the test only at
a neighboring site, or through a neighbor marked in at least one configuration. -/
def markDisagreement (a b : V → Prop) (root : V) : Prop :=
  ∃ z, ¬ (a z ↔ b z) ∧
    (G.Adj root z ∨ ∃ y, G.Adj root y ∧ G.Adj y z ∧ (a y ∨ b y))

/-- A simultaneous mark comparison can use the union of both marked fields
as its influence witness. Times and approval coins are shared. -/
theorem noRetainedNeighbor_agrees_outside_markDisagreement (a b approved : V → Prop)
    (earlier : V → V → Prop) (root : V) (stable : ¬ markDisagreement G a b root) :
    noRetainedNeighbor G (fun _ => True) a approved earlier root ↔
      noRetainedNeighbor G (fun _ => True) b approved earlier root := by
  classical
  have sameNear (y : V) (edge : G.Adj root y) : a y ↔ b y := by
    exact Classical.byContradiction (fun no => stable ⟨y, no, Or.inl edge⟩)
  have sameNext (y z : V) (edge : G.Adj root y) (next : G.Adj y z)
      (needed : a y ∨ b y) : a z ↔ b z := by
    exact Classical.byContradiction (fun no => stable ⟨z, no, Or.inr ⟨y, edge, next, needed⟩⟩)
  constructor
  · intro clean y edge retainedB
    have markedB := retainedB.2.1
    apply clean y edge
    refine ⟨trivial, (sameNear y edge).mpr markedB, retainedB.2.2.1, ?_⟩
    rintro z next ⟨_, markedA, before⟩
    exact retainedB.2.2.2 z next ⟨trivial, (sameNext y z edge next (.inr markedB)).mp markedA, before⟩
  · intro clean y edge retainedA
    have markedA := retainedA.2.1
    apply clean y edge
    refine ⟨trivial, (sameNear y edge).mp markedA, retainedA.2.2.1, ?_⟩
    rintro z next ⟨_, markedB, before⟩
    exact retainedA.2.2.2 z next ⟨trivial, (sameNext y z edge next (.inl markedA)).mpr markedB, before⟩

end WeakTotalColoring.VirtualAuxiliary

