import WeakTotalColoring.Walk

namespace WeakTotalColoring

universe u v

namespace Completion

variable {V : Type u} {G : Graph V} {C : Type v}
variable (edges : EdgeColoring G C) (vertices : VertexColoring G C)

/-- A conflict edge is directed away from the endpoint sharing its old color. -/
def Arc (x y : V) : Prop := ∃ h : G.Adj x y, edges.color x y h = vertices.color x

/-- The undirected graph of edges erased by the conflict rule. -/
def Linked (x y : V) : Prop := Arc edges vertices x y ∨ Arc edges vertices y x

/-- At most one conflict arc enters a vertex. -/
def InDegreeAtMostOne : Prop :=
  ∀ {v x y : V}, Arc edges vertices x v → Arc edges vertices y v → x = y

def NoOddCycle : Prop :=
  ∀ (x : V) (n : Nat) (w : Walk (Linked edges vertices) x x n), w.IsCycle → n % 2 = 0

variable {edges vertices} {x y vtx : V}

private theorem arc_not_reverse (h : Arc edges vertices x y) : ¬ Arc edges vertices y x := by
  rintro ⟨hy, cy⟩
  obtain ⟨hx, cx⟩ := h
  exact vertices.proper x y hx (cx.symm.trans ((edges.symm x y hx).trans cy))

theorem arc_out_unique (hx : Arc edges vertices vtx x) (hy : Arc edges vertices vtx y) :
    x = y := by
  classical
  by_cases h : x = y
  · exact h
  · obtain ⟨ax, cx⟩ := hx
    obtain ⟨ay, cy⟩ := hy
    exact False.elim (edges.proper vtx x y ax ay h (cx.trans cy.symm))

private theorem edge_cases (x y : V) :
    Arc edges vertices x y ∨ Arc edges vertices y x ∨
      (¬ Arc edges vertices x y ∧ ¬ Arc edges vertices y x) := by
  classical
  by_cases hxy : Arc edges vertices x y
  · exact .inl hxy
  · by_cases hyx : Arc edges vertices y x
    · exact .inr (.inl hyx)
    · exact .inr (.inr ⟨hxy, hyx⟩)

private noncomputable def newColor (bit : V → Bool) (x y : V) (h : G.Adj x y) : C ⊕ Bool := by
  classical
  exact if Arc edges vertices x y then .inr (bit x)
    else if Arc edges vertices y x then .inr (bit y)
    else .inl (edges.color x y h)

private theorem newColor_out {bit : V → Bool} (h : G.Adj x y) (arc : Arc edges vertices x y) :
    newColor (edges := edges) (vertices := vertices) bit x y h = .inr (bit x) := by
  classical
  simp [newColor, arc]

private theorem newColor_in {bit : V → Bool} (h : G.Adj x y) (arc : Arc edges vertices y x) :
    newColor (edges := edges) (vertices := vertices) bit x y h = .inr (bit y) := by
  classical
  simp [newColor, arc, arc_not_reverse arc]

private theorem newColor_kept {bit : V → Bool} (h : G.Adj x y)
    (forward : ¬ Arc edges vertices x y) (backward : ¬ Arc edges vertices y x) :
    newColor (edges := edges) (vertices := vertices) bit x y h = .inl (edges.color x y h) := by
  classical
  simp [newColor, forward, backward]

/-- Complete the coloring when a cut of the conflict edges is supplied. The new
color on a conflict edge is the cut side of its tail. -/
noncomputable def completeOfCut (inDegree : InDegreeAtMostOne edges vertices)
    (bit : V → Bool) (crosses : ∀ x y, Linked edges vertices x y → bit x ≠ bit y) :
    TotalColoring G (C ⊕ Bool) where
  vertex := ⟨fun x => .inl (vertices.color x), fun x y h e => vertices.proper x y h (Sum.inl.inj e)⟩
  edge := {
    color := newColor (edges := edges) (vertices := vertices) bit
    symm := by
      intro x y h
      rcases edge_cases (edges := edges) (vertices := vertices) x y with f | b | ⟨nf, nb⟩
      · rw [newColor_out h f, newColor_in (G.adj_symm h) f]
      · rw [newColor_in h b, newColor_out (G.adj_symm h) b]
      · rw [newColor_kept h nf nb, newColor_kept (G.adj_symm h) nb nf, edges.symm]
    proper := by
      intro v x y hx hy ne
      rcases edge_cases (edges := edges) (vertices := vertices) v x with ox | ix | ⟨nox, nix⟩ <;>
        rcases edge_cases (edges := edges) (vertices := vertices) v y with oy | iy | ⟨noy, niy⟩
      · exact False.elim (ne (arc_out_unique ox oy))
      · rw [newColor_out hx ox, newColor_in hy iy]
        exact fun eq => crosses v y (.inr iy) (Sum.inr.inj eq)
      · rw [newColor_out hx ox, newColor_kept hy noy niy]
        simp
      · rw [newColor_in hx ix, newColor_out hy oy]
        exact fun eq => crosses v x (.inr ix) (Sum.inr.inj eq).symm
      · exact False.elim (ne (inDegree ix iy))
      · rw [newColor_in hx ix, newColor_kept hy noy niy]
        simp
      · rw [newColor_kept hx nox nix, newColor_out hy oy]
        simp
      · rw [newColor_kept hx nox nix, newColor_in hy iy]
        simp
      · rw [newColor_kept hx nox nix, newColor_kept hy noy niy]
        exact fun eq => edges.proper v x y hx hy ne (Sum.inl.inj eq)
  }
  incident := by
    intro x y h
    change newColor (edges := edges) (vertices := vertices) bit x y h ≠ .inl (vertices.color x)
    rcases edge_cases (edges := edges) (vertices := vertices) x y with f | b | ⟨nf, nb⟩
    · rw [newColor_out h f]
      simp
    · rw [newColor_in h b]
      simp
    · rw [newColor_kept h nf nb]
      exact fun eq => nf ⟨h, Sum.inl.inj eq⟩

private def palette (q : Nat) : Fin q ⊕ Bool → Fin (q + 2)
  | .inl c => ⟨c.val, by omega⟩
  | .inr false => ⟨q, by omega⟩
  | .inr true => ⟨q + 1, by omega⟩

private theorem palette_injective (q : Nat) : ∀ {a b}, palette q a = palette q b → a = b := by
  intro a b eq
  have sameVal := congrArg Fin.val eq
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Fin.ext sameVal)
    | inr b => cases b <;> simp [palette] at sameVal <;> omega
  | inr a =>
    cases b with
    | inl b => cases a <;> simp [palette] at sameVal <;> omega
    | inr b => cases a <;> cases b <;> simp [palette] at sameVal ⊢

/-- The cut formulation of the completion criterion. -/
theorem colorable_of_cut {q : Nat} (edges : EdgeColoring G (Fin q)) (vertices : VertexColoring G (Fin q))
    (inDegree : InDegreeAtMostOne edges vertices) (bit : V → Bool)
    (crosses : ∀ x y, Linked edges vertices x y → bit x ≠ bit y) : TotalColorable G (q + 2) :=
  ⟨(completeOfCut inDegree bit crosses).map (palette q) (palette_injective q)⟩

/-- Lemma 3.2. Two extra edge colors complete the given old colorings if each
vertex receives at most one conflict arc and the erased edges have no odd cycle. -/
theorem lemma_3_2 {q : Nat} (edges : EdgeColoring G (Fin q)) (vertices : VertexColoring G (Fin q))
    (inDegree : InDegreeAtMostOne edges vertices) (noOdd : NoOddCycle edges vertices) :
    TotalColorable G (q + 2) := by
  have symm : ∀ x y, Linked edges vertices x y → Linked edges vertices y x :=
    fun _ _ h => h.symm
  have irr : ∀ x, ¬ Linked edges vertices x x := by
    intro x h
    rcases h with ⟨adj, _⟩ | ⟨adj, _⟩ <;> exact G.adj_ne adj rfl
  obtain ⟨bit, crosses⟩ := Walk.exists_bit_coloring_of_no_odd_cycle
    (Linked edges vertices) G.vertices G.mem_vertices symm irr noOdd
  exact colorable_of_cut edges vertices inDegree bit crosses

end Completion
end WeakTotalColoring
