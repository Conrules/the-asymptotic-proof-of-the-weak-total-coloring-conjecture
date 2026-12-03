import WeakTotalColoring.MissingColor
import Formalization.VizingsTheorem

namespace WeakTotalColoring

universe u

variable {V : Type u} (G : Graph V)

private def mathlibGraph : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.adj_ne h rfl⟩

@[instance_reducible] private def graphFintype : Fintype V :=
  ⟨⟨↑G.vertices, G.vertices_nodup⟩, G.mem_vertices⟩

private instance : DecidableRel (mathlibGraph G).Adj := fun x y => inferInstanceAs (Decidable (G.Adj x y))

private theorem mathlibDegree_eq [DecidableEq V] (x : V) :
    letI : Fintype V := graphFintype G
    (mathlibGraph G).degree x = G.degree x := by
  let _ : Fintype V := graphFintype G
  let ns : Finset V := ⟨↑(G.vertices.filter (G.adj x)), G.vertices_nodup.filter _⟩
  have eq : (mathlibGraph G).neighborFinset x = ns := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj x y ↔ y ∈ G.vertices.filter (G.adj x)
    exact ⟨fun h => List.mem_filter.mpr ⟨G.mem_vertices y, h⟩, fun h => (List.mem_filter.mp h).2⟩
  change ((mathlibGraph G).neighborFinset x).card = G.degree x
  rw [eq]
  rfl

/-- Vizing's theorem transported from Mathlib's finite simple graphs. -/
theorem exists_edgeColoring_succ (D : Nat) (bound : ∀ x, G.degree x ≤ D) :
    Nonempty (EdgeColoring G (Fin (D + 1))) := by
  classical
  let _ : Fintype V := graphFintype G
  let H := mathlibGraph G
  have maxLe : H.maxDegree ≤ D := H.maxDegree_le_of_forall_degree_le _ (fun x => by
    rw [mathlibDegree_eq G x]
    exact bound x)
  obtain ⟨c⟩ := H.edgeColorable_of_maxDegree_succ
  let widen : Fin (H.maxDegree + 1) → Fin (D + 1) := Fin.castLE (by omega)
  have widenInjective : ∀ {a b}, widen a = widen b → a = b := by
    intro a b eq
    exact Fin.ext (congrArg (fun c : Fin (D + 1) => c.val) eq)
  refine ⟨⟨fun x y h => widen (c.color ⟨s(x, y), h⟩), ?_, ?_⟩⟩
  · intro x y h
    exact congrArg (widen ∘ c.color) (H.mk_edge_symm h)
  · intro x y z hy hz ne eq
    exact c.proper (H.mk_edge_ne_neighbor hy hz ne)
      ⟨x, Sym2.mem_iff.mpr (.inl rfl), Sym2.mem_iff.mpr (.inl rfl)⟩ (widenInjective eq)

/-- The initial old edge palette and the unique missing color at each vertex. -/
theorem exists_old_coloring_with_missing (D : Nat) (regular : G.Regular D) :
    ∃ (old : EdgeColoring G (Fin (D + 1))) (missing : V → Fin (D + 1)),
      ∀ v, old.IsMissing v (missing v) ∧ ∀ c, old.IsMissing v c → c = missing v := by
  classical
  obtain ⟨old⟩ := exists_edgeColoring_succ G D (fun v => Nat.le_of_eq (regular v))
  let witness := fun v => old.unique_missing_color regular v
  exact ⟨old, fun v => Classical.choose (witness v), fun v => Classical.choose_spec (witness v)⟩

end WeakTotalColoring
