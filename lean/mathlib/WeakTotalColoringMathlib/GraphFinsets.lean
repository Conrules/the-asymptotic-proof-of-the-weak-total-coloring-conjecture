import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import WeakTotalColoring.Basic

namespace WeakTotalColoring.GraphFinsets

universe u
variable {V : Type u} [DecidableEq V]

/-- The neighbor set, obtained from the duplicate-free vertex list. -/
def neighbors (G : Graph V) (v : V) : Finset V := (G.vertices.filter (G.adj v)).toFinset

theorem mem_neighbors (G : Graph V) (x y : V) : y ∈ neighbors G x ↔ G.Adj x y := by
  simp [neighbors, List.mem_toFinset, G.mem_vertices, Graph.Adj]

theorem neighbors_card (G : Graph V) (x : V) : (neighbors G x).card = G.degree x :=
  List.toFinset_card_of_nodup (G.vertices_nodup.filter _)

theorem common_neighbors_card (G : Graph V) (x y : V) :
    (neighbors G x ∩ neighbors G y).card = G.codegree x y := by
  let common := G.vertices.filter (fun w => G.adj x w && G.adj y w)
  have hEq : neighbors G x ∩ neighbors G y = common.toFinset := by
    ext w
    simp [neighbors, common, List.mem_toFinset, G.mem_vertices]
  rw [hEq]
  exact List.toFinset_card_of_nodup (G.vertices_nodup.filter _)

end WeakTotalColoring.GraphFinsets
