import WeakTotalColoring.Rainbow

namespace WeakTotalColoring

universe u v

structure PartialVertexColoring {V : Type u} (G : Graph V) (C : Type v) where
  color : V → Option C
  proper : ∀ {x y c}, G.Adj x y → color x = some c → color y = some c → False

namespace VirtualColoring

variable {V : Type u} {C : Type v} {G : Graph V} (old : EdgeColoring G C)

/-- Raw eligible proposals in Section 5. Each head is the other endpoint of
the proposed color's old edge, and that edge crosses the fixed cut. -/
structure Proposals (old : EdgeColoring G C) (bit : V → Bool) where
  color : V → C
  head : V → V
  cell : ∀ x, old.HeadCell x (color x) (head x)
  crosses : ∀ x, bit x ≠ bit (head x)

namespace Proposals

variable {old} {bit : V → Bool} (proposal : Proposals old bit)
variable (earlier : V → V → Prop)

def Interferes (x y : V) : Prop :=
  (G.Adj x y ∧ proposal.color x = proposal.color y) ∨ (x ≠ y ∧ proposal.head x = proposal.head y)

def Retained (x : V) : Prop :=
  ∀ y, proposal.Interferes x y → ¬ earlier y x

private theorem interferes_symm {x y : V} (h : proposal.Interferes x y) : proposal.Interferes y x := by
  rcases h with ⟨adj, same⟩ | ⟨ne, same⟩
  · exact .inl ⟨G.adj_symm adj, same.symm⟩
  · exact .inr ⟨ne.symm, same.symm⟩

private theorem interferes_ne {x y : V} (h : proposal.Interferes x y) : x ≠ y := by
  rcases h with ⟨adj, _⟩ | ⟨ne, _⟩
  · exact G.adj_ne adj
  · exact ne

/-- Distinct conflicting proposals have comparable times. This captures the
tie-free outcomes of the experiment and also permits a fixed tie-breaking order. -/
def NoConflictingTie : Prop :=
  ∀ {x y}, proposal.Interferes x y → earlier x y ∨ earlier y x

theorem noConflictingTie_of_distinct_times (time : V → Nat)
    (distinct : ∀ {x y}, time x = time y → x = y) :
    proposal.NoConflictingTie (fun x y => time x < time y) := by
  intro x y conflict
  have ne : time x ≠ time y := fun eq => proposal.interferes_ne conflict (distinct eq)
  omega

theorem no_interference_of_retained (noTie : proposal.NoConflictingTie earlier)
    {x y : V} (hx : proposal.Retained earlier x) (hy : proposal.Retained earlier y) :
    ¬ proposal.Interferes x y := by
  intro inter
  rcases noTie inter with earlierX | earlierY
  · exact hy x (proposal.interferes_symm inter) earlierX
  · exact hx y inter earlierY

theorem retains_distinct_heads (noTie : proposal.NoConflictingTie earlier)
    {x y : V} (hx : proposal.Retained earlier x) (hy : proposal.Retained earlier y)
    (same : proposal.head x = proposal.head y) : x = y := by
  classical
  by_cases eq : x = y
  · exact eq
  · exact False.elim (proposal.no_interference_of_retained earlier noTie hx hy (.inr ⟨eq, same⟩))

/-- The virtual partial coloring, optionally discarding assignments inside dense blocks. -/
noncomputable def partialColoring (noTie : proposal.NoConflictingTie earlier) (keep : V → Prop) :
    PartialVertexColoring G C := by
  classical
  refine {
    color := fun x => if keep x ∧ proposal.Retained earlier x then some (proposal.color x) else none
    proper := ?_
  }
  intro x y c adj cx cy
  split at cx
  next hx =>
    split at cy
    next hy =>
      exact proposal.no_interference_of_retained earlier noTie hx.2 hy.2
        (.inl ⟨adj, (Option.some.inj cx).trans (Option.some.inj cy).symm⟩)
    next => contradiction
  next => contradiction

/-- The old edge of each retained proposal really is the only old edge of its
color incident to its source. -/
theorem eligible_head_unique {x y : V} (candidate : old.HeadCell x (proposal.color x) y) :
    y = proposal.head x :=
  old.headCell_unique_head candidate (proposal.cell x)

end Proposals
end VirtualColoring
end WeakTotalColoring
