import WeakTotalColoringMathlib.StarFillWeights

namespace WeakTotalColoring.StarSegmentation.StarArcSystem

universe u
variable {V : Type u} {G : Graph V} [Fintype V] {D : Nat}

noncomputable section
open scoped Classical

def neighborSet (G : Graph V) (v : V) : Finset V := Finset.univ.filter (G.Adj v)

@[simp] theorem mem_neighborSet (G : Graph V) (v x : V) :
    x ∈ neighborSet G v ↔ G.Adj v x := by simp [neighborSet]

theorem neighborSet_card (G : Graph V) (v : V) :
    (neighborSet G v).card = G.degree v := by
  let listed := G.vertices.filter (G.adj v)
  have same : neighborSet G v = listed.toFinset := by
    ext x
    simp [listed, G.mem_vertices, Graph.Adj]
  rw [same, List.toFinset_card_of_nodup (G.vertices_nodup.filter _)]
  rfl

omit [Fintype V] in
theorem ordinaryPosition_symm {C : Type _} (old : EdgeColoring G C) (ordinary : C → Prop) (a b : V) :
    OrdinaryPosition old ordinary a b ↔ OrdinaryPosition old ordinary b a := by
  constructor
  · rintro ⟨adjacent, ok⟩
    exact ⟨G.adj_symm adjacent, (old.symm _ _ _).symm ▸ ok⟩
  · rintro ⟨adjacent, ok⟩
    exact ⟨G.adj_symm adjacent, (old.symm _ _ _).symm ▸ ok⟩

def ordinaryNeighbors (old : EdgeColoring G (Fin (D+1))) (reserve : Finset (Fin (D+1))) (v : V) :
    Finset V :=
  (neighborSet G v).filter (OrdinaryPosition old (· ∉ reserve) v)

def reserveNeighbors (old : EdgeColoring G (Fin (D+1))) (reserve : Finset (Fin (D+1))) (v : V) :
    Finset V :=
  (neighborSet G v).filter (fun x => ¬ OrdinaryPosition old (· ∉ reserve) v x)

theorem ordinaryNeighbors_count_bounds (old : EdgeColoring G (Fin (D+1)))
    (reserve : Finset (Fin (D+1))) (regular : G.Regular D) (v : V) :
    D-reserve.card ≤ (ordinaryNeighbors old reserve v).card ∧
      (ordinaryNeighbors old reserve v).card ≤ D+1-reserve.card ∧
      (reserveNeighbors old reserve v).card ≤ reserve.card := by
  let f := fun x => if h : G.Adj v x then old.color v x h else (0 : Fin (D+1))
  have inj : Set.InjOn f (neighborSet G v) := by
    intro x hx y hy same
    have h₁ : G.Adj v x := (mem_neighborSet G v x).mp hx
    have h₂ : G.Adj v y := (mem_neighborSet G v y).mp hy
    by_contra different
    exact old.proper v x y h₁ h₂ different (by simpa [f,h₁,h₂] using same)
  have count (A : Finset V) (B : Finset (Fin (D+1))) (inside : A ⊆ neighborSet G v)
      (colorSet : ∀ x ∈ A, f x ∈ B) : A.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn (inj.mono inside)]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact colorSet x hx
  have others : (ordinaryNeighbors old reserve v).card ≤ (Finset.univ \ reserve).card := by
    apply count _ _ (Finset.filter_subset _ _)
    intro x hx
    obtain ⟨_, adjacent, ok⟩ := Finset.mem_filter.mp hx
    simp [f, adjacent, ok]
  have reservations : (reserveNeighbors old reserve v).card ≤ reserve.card := by
    apply count _ _ (Finset.filter_subset _ _)
    intro x hx
    obtain ⟨edge, forbidden⟩ := Finset.mem_filter.mp hx
    have adj := (mem_neighborSet G v x).mp edge
    have ok : old.color v x adj ∈ reserve := by
      by_contra missing
      exact forbidden ⟨adj,missing⟩
    simp [f, adj, ok]
  have partition := Finset.card_filter_add_card_filter_not (s := neighborSet G v)
    (OrdinaryPosition old (· ∉ reserve) v)
  rw [neighborSet_card, regular] at partition
  change (ordinaryNeighbors old reserve v).card + (reserveNeighbors old reserve v).card = D at partition
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at others
  exact ⟨by omega, others, reservations⟩

end
end WeakTotalColoring.StarSegmentation.StarArcSystem
