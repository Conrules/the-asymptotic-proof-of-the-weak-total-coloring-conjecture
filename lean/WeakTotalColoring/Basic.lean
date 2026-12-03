import Std

namespace WeakTotalColoring

universe u v w

/-- A finite simple graph, with a duplicate-free enumeration of its vertices. -/
structure Graph (V : Type u) where
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false
  vertices : List V
  vertices_nodup : vertices.Nodup
  mem_vertices : ∀ x, x ∈ vertices

namespace Graph

variable {V : Type u} (G : Graph V)

def Adj (x y : V) : Prop := G.adj x y = true

instance (x y : V) : Decidable (G.Adj x y) :=
  inferInstanceAs (Decidable (G.adj x y = true))

theorem adj_symm {x y : V} (h : G.Adj x y) : G.Adj y x := by
  unfold Adj at h ⊢
  simpa only [G.symm y x] using h

theorem adj_ne {x y : V} (h : G.Adj x y) : x ≠ y := by
  rintro rfl
  simp [Adj, G.loopless] at h

def degree (x : V) : Nat := (G.vertices.filter (G.adj x)).length

def codegree (x y : V) : Nat :=
  (G.vertices.filter (fun z => G.adj x z && G.adj y z)).length

def maxDegree : Nat := (G.vertices.map G.degree).foldl max 0

def maxCodegree [DecidableEq V] : Nat :=
  (G.vertices.flatMap fun x =>
    (G.vertices.filter fun y => !decide (x = y)).map (G.codegree x)).foldl max 0

def Regular (D : Nat) : Prop := ∀ x, G.degree x = D

/-- An induced copy of `G` in `H`. -/
structure InducedEmbedding {W : Type w} (H : Graph W) where
  toFun : V → W
  injective : ∀ {x y}, toFun x = toFun y → x = y
  adj_iff : ∀ x y, H.Adj (toFun x) (toFun y) ↔ G.Adj x y

end Graph

variable {V : Type u}

structure VertexColoring (G : Graph V) (C : Type v) where
  color : V → C
  proper : ∀ x y, G.Adj x y → color x ≠ color y

/-- Colors are specified only on edges. Symmetry identifies the two endpoint orders. -/
structure EdgeColoring (G : Graph V) (C : Type v) where
  color : ∀ x y, G.Adj x y → C
  symm : ∀ x y (h : G.Adj x y), color x y h = color y x (G.adj_symm h)
  proper : ∀ v x y (hx : G.Adj v x) (hy : G.Adj v y),
    x ≠ y → color v x hx ≠ color v y hy

structure TotalColoring (G : Graph V) (C : Type v) where
  vertex : VertexColoring G C
  edge : EdgeColoring G C
  incident : ∀ x y (h : G.Adj x y), edge.color x y h ≠ vertex.color x

def TotalColorable (G : Graph V) (k : Nat) : Prop := Nonempty (TotalColoring G (Fin k))

namespace TotalColoring

variable {G : Graph V} {C : Type v} {C' : Type w}

def map (coloring : TotalColoring G C) (f : C → C')
    (injective : ∀ {a b}, f a = f b → a = b) : TotalColoring G C' where
  vertex := ⟨f ∘ coloring.vertex.color, fun x y h eq => coloring.vertex.proper x y h (injective eq)⟩
  edge := {
    color := fun x y h => f (coloring.edge.color x y h)
    symm := fun x y h => congrArg f (coloring.edge.symm x y h)
    proper := fun v x y hx hy ne eq => coloring.edge.proper v x y hx hy ne (injective eq)
  }
  incident := fun x y h eq => coloring.incident x y h (injective eq)

def restrict {W : Type w} {H : Graph W} (coloring : TotalColoring H C)
    (embed : G.InducedEmbedding H) : TotalColoring G C where
  vertex := {
    color := coloring.vertex.color ∘ embed.toFun
    proper := fun x y h => coloring.vertex.proper _ _ ((embed.adj_iff x y).mpr h)
  }
  edge := {
    color := fun x y h => coloring.edge.color _ _ ((embed.adj_iff x y).mpr h)
    symm := fun x y h => coloring.edge.symm _ _ ((embed.adj_iff x y).mpr h)
    proper := fun v x y hx hy ne =>
      coloring.edge.proper _ _ _ ((embed.adj_iff v x).mpr hx) ((embed.adj_iff v y).mpr hy)
        (fun eq => ne (embed.injective eq))
  }
  incident := fun x y h => coloring.incident _ _ ((embed.adj_iff x y).mpr h)

end TotalColoring
end WeakTotalColoring
