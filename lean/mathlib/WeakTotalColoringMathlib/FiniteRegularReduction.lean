import WeakTotalColoring.MainReductions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List

namespace WeakTotalColoring

universe u v

namespace Graph

variable {V : Type u} {W : Type v} (G : Graph V) (indices : V ≃ W)

/-- Change the names of the vertices while preserving the graph and
its duplicate-free enumeration. -/
def reindex : Graph W where
  adj x y := G.adj (indices.symm x) (indices.symm y)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _
  vertices := G.vertices.map indices
  vertices_nodup := G.vertices_nodup.map indices.injective
  mem_vertices y := List.mem_map.mpr ⟨indices.symm y,G.mem_vertices _,indices.apply_symm_apply y⟩

def reindexEmbedding : G.InducedEmbedding (G.reindex indices) where
  toFun := indices
  injective h := indices.injective h
  adj_iff x y := by simp [Adj,reindex]

theorem reindex_degree (x : V) : (G.reindex indices).degree (indices x) = G.degree x := by
  unfold degree reindex
  rw [List.filter_map]
  simp [Function.comp_def]

theorem reindex_regular {D : Nat} (regular : G.Regular D) : (G.reindex indices).Regular D := by
  intro y
  rw [← indices.apply_symm_apply y, G.reindex_degree indices, regular]

end Graph

/-- It suffices to construct the coloring on regular graphs whose
vertex names are indices in the finite probability spaces. -/
theorem theorem_1_8_of_fin_regular_case (D₀ : Nat) (positive : 0 < D₀)
    (construct : ∀ {n : Nat} (G : Graph (Fin n)) (D : Nat),
      D₀ ≤ D → G.Regular D → TotalColorable G (D+3)) : Theorem18.{u} := by
  classical
  refine ⟨D₀,positive,?_⟩
  intro V G large
  obtain ⟨W,H,⟨embed⟩,regular,_⟩ := G.exists_regular_extension G.maxDegree G.maxCodegree
    G.degree_le_maxDegree (fun _ _ ne => G.codegree_le_maxCodegree ne)
  letI : Fintype W := Fintype.ofList H.vertices H.mem_vertices
  let index := Fintype.equivFin W
  obtain ⟨coloring⟩ := construct (H.reindex index) G.maxDegree large (H.reindex_regular index regular)
  exact ⟨(coloring.restrict (H.reindexEmbedding index)).restrict embed⟩

end WeakTotalColoring
