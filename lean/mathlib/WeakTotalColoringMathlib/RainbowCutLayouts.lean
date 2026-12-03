import WeakTotalColoringMathlib.RainbowCutWindows
import WeakTotalColoringMathlib.StarTrialLayout

namespace WeakTotalColoring.Rainbow.CutSampling

universe u v w
variable {Row : Type w} {Color : Type v} {V : Type u}

noncomputable section
open scoped Classical

namespace Layout

private def colorIndex (shape : Shape Row Color) : Color ≃ Fin shape.colors.length := by
  letI : Fintype Color := ⟨shape.colors.toFinset, fun c => List.mem_toFinset.mpr (shape.mem_colors c)⟩
  have card : Fintype.card Color = shape.colors.length := List.toFinset_card_of_nodup shape.colors_nodup
  exact (Fintype.equivFin Color).trans (finCongr card)

private def graphEquiv (G : Graph V) (shape : Shape Row Color) :
    V ⊕ Color ≃ Fin (G.vertices.length + shape.colors.length) :=
  (Equiv.sumCongr G.vertexIndex (colorIndex shape)).trans finSumFinEquiv

/-- Index the vertex bits and a block's remaining color bits in the
same finite independent product. -/
def fromShape (G : Graph V) (shape : Shape Row Color) :
    Layout V Color (G.vertices.length + shape.colors.length) :=
  ⟨graphEquiv G shape, (graphEquiv G shape).injective⟩

def prescribe (G : Graph V) (shape : Shape Row Color) (fixed : V → Option Bool) :
    Fin (G.vertices.length + shape.colors.length) → Option Bool :=
  fun i => Sum.elim fixed (fun _ => none) ((graphEquiv G shape).symm i)

@[simp] theorem prescribe_vertex (G : Graph V) (shape : Shape Row Color) (fixed : V → Option Bool) (v : V) :
    prescribe G shape fixed ((fromShape G shape).vertex v) = fixed v := by
  simp [prescribe, fromShape, Layout.vertex]

@[simp] theorem prescribe_color (G : Graph V) (shape : Shape Row Color) (fixed : V → Option Bool) (c : Color) :
    prescribe G shape fixed ((fromShape G shape).color c) = none := by
  simp [prescribe, fromShape, Layout.color]

theorem pinnedCount_eq_vertices (G : Graph V) (shape : Shape Row Color) (fixed : V → Option Bool) :
    pinnedCount (prescribe G shape fixed) = G.vertices.countP (fun v => (fixed v).isSome) := by
  let emb : V ↪ Fin (G.vertices.length + shape.colors.length) :=
    ⟨(fromShape G shape).vertex, (fromShape G shape).vertex_injective⟩
  let pinned := G.vertices.filter (fun v => (fixed v).isSome)
  have allPins : (Finset.univ.filter (fun i => (prescribe G shape fixed i).isSome = true)) =
      pinned.toFinset.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, List.mem_toFinset]
    constructor
    · intro h
      cases hi : (graphEquiv G shape).symm i with
      | inl v =>
        have index : (fromShape G shape).vertex v = i := (graphEquiv G shape).eq_symm_apply.mp hi.symm
        have fixedHere : (fixed v).isSome = true := by simpa [← index] using h
        exact ⟨v, List.mem_filter.mpr ⟨G.mem_vertices v, fixedHere⟩, index⟩
      | inr c =>
        have index : (fromShape G shape).color c = i := (graphEquiv G shape).eq_symm_apply.mp hi.symm
        simp [← index] at h
    · rintro ⟨v, hv, index⟩
      change (fromShape G shape).vertex v = i at index
      rw [← index, prescribe_vertex]
      exact (List.mem_filter.mp hv).2
  rw [pinnedCount, allPins, Finset.card_map, List.toFinset_card_of_nodup (G.vertices_nodup.filter _)]
  exact List.countP_eq_length_filter.symm

end Layout

end
end WeakTotalColoring.Rainbow.CutSampling
