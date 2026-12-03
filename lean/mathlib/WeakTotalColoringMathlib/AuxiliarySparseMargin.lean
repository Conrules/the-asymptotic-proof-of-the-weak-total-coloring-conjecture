import WeakTotalColoring.DenseBlocks
import WeakTotalColoringMathlib.VirtualAuxiliaryPairs

namespace WeakTotalColoring.VirtualAuxiliary

open scoped Classical BigOperators
noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}

private def orderedNonedges (G : Graph (Fin n)) (root : Fin n) : Finset (Fin n × Fin n) :=
  ((neighborhood G root).product (neighborhood G root)).filter
    fun pair => pair.1 ≠ pair.2 ∧ ¬ G.Adj pair.1 pair.2

private theorem orderedNonedges_card (root : Fin n) :
    (orderedNonedges G root).card = G.openNonedgeCount root := by
  let xs := G.vertices.filter (G.adj root)
  let row := fun x => xs.countP (fun y => decide (x ≠ y) && !G.adj x y)
  have nd : xs.Nodup := G.vertices_nodup.filter _
  have form (x : Fin n) : ((neighborhood G root).filter (fun y => x ≠ y ∧ ¬ G.Adj x y)).card = row x := by
    let accepted := xs.filter (fun y => decide (x ≠ y) && !G.adj x y)
    have ndRow : accepted.Nodup := nd.filter _
    have size : accepted.toFinset.card = row x := by
      rw [List.toFinset_card_of_nodup ndRow]
      exact List.countP_eq_length_filter.symm
    have filtered : accepted.toFinset = (neighborhood G root).filter (fun y => x ≠ y ∧ ¬ G.Adj x y) := by
      ext y
      simp [accepted, neighborhood, xs, Graph.Adj]
      tauto
    rw [← filtered, size]
  rw [G.openNonedgeCount_eq_rows]
  change (orderedNonedges G root).card = (xs.map row).sum
  rw [← List.sum_toFinset row nd]
  change (orderedNonedges G root).card = ∑ x ∈ neighborhood G root, row x
  unfold orderedNonedges
  rw [Finset.card_filter]
  let f := fun p : Fin n × Fin n => if p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 then (1 : Nat) else 0
  change (∑ p ∈ (neighborhood G root).product (neighborhood G root), f p) = _
  calc
    _ = ∑ x ∈ neighborhood G root, ∑ y ∈ neighborhood G root, f (x,y) :=
      Finset.sum_product (neighborhood G root) (neighborhood G root) f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← form x, Finset.card_filter]

/-- The unordered nonedges in the auxiliary construction are exactly
the missing pairs in the dense-block decomposition. -/
theorem neighborhoodNonedges_card_eq_openMissingPairs (root : Fin n) :
    (neighborhoodNonedges G root).card = G.openMissingPairs root := by
  let A := neighborhoodNonedges G root
  let swap : (Fin n × Fin n) ↪ (Fin n × Fin n) := ⟨Prod.swap, fun _ _ eq =>
    Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)⟩
  let B := A.map swap
  have inA (x y : Fin n) :
      (x,y) ∈ A ↔ G.Adj root x ∧ G.Adj root y ∧ x < y ∧ ¬ G.Adj x y := by
    simp [A, neighborhoodNonedges, and_assoc]
  have inB (x y : Fin n) : (x,y) ∈ B ↔ (y,x) ∈ A := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩, mem, eq⟩ := Finset.mem_map.mp h
      have ab : (b,a) = (x,y) := eq
      have ax : a = y := congrArg Prod.snd ab
      have bx : b = x := congrArg Prod.fst ab
      simpa [ax, bx] using mem
    · intro h
      exact Finset.mem_map.mpr ⟨(y,x),h,rfl⟩
  have disjoint : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ first second
    exact (not_lt_of_ge ((inA x y).mp first).2.2.1.le)
      ((inA y x).mp ((inB x y).mp second)).2.2.1
  have eq : orderedNonedges G root = A ∪ B := by
    ext pair
    rcases pair with ⟨x,y⟩
    rw [Finset.mem_union, inB, inA, inA]
    have order : (x,y) ∈ orderedNonedges G root ↔ G.Adj root x ∧ G.Adj root y ∧ x ≠ y ∧ ¬ G.Adj x y := by
      simp [orderedNonedges, and_assoc]
    rw [order]
    constructor
    · rintro ⟨hx,hy,different,absence⟩
      rcases lt_or_gt_of_ne different with h | h
      · exact .inl ⟨hx,hy,h,absence⟩
      · exact .inr ⟨hy,hx,h,fun adj => absence (G.adj_symm adj)⟩
    · rintro (⟨hx,hy,smaller,absence⟩ | ⟨hy,hx,smaller,absence⟩)
      · exact ⟨hx,hy,ne_of_lt smaller,absence⟩
      · exact ⟨hx,hy,Ne.symm (ne_of_lt smaller),fun adj => absence (G.adj_symm adj)⟩
  have count := orderedNonedges_card (G := G) root
  rw [eq, Finset.card_union_of_disjoint disjoint, show B.card = A.card from Finset.card_map swap,
    G.openNonedgeCount_eq_twice] at count
  change A.card = G.openMissingPairs root
  omega

/-- A lower density bound for missing pairs in a neighborhood directly
gives the auxiliary sparse-vertex probability margin. -/
theorem auxiliary_sparse_margin (regular : G.Regular D) (large : 2 ≤ D) (grid : 4 ≤ M)
    (m : 0 < M) (root : Fin n) (p0 : 0 ≤ 1 / (D : ℝ)) (p1 : 1 / (D : ℝ) ≤ 1)
    (sparse : ℝ) (many : sparse * (D : ℝ) ^ 2 ≤ G.openMissingPairs root) :
    let P := auxLaw n (1 / (D : ℝ)) p0 p1 m
    1 - VirtualColoring.retentionLimit + Real.exp (-8) * sparse - 2 / (M : ℝ) ≤
      P.mass (auxiliaryEmpty G root) := by
  have bound := auxiliary_empty_margin regular large grid m root p0 p1
  rw [neighborhoodNonedges_card_eq_openMissingPairs] at bound
  have d : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have density : sparse ≤ (G.openMissingPairs root : ℝ) / (D : ℝ) ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr many
  have h := mul_le_mul_of_nonneg_left density (Real.exp_pos (-8)).le
  rw [← mul_div_assoc] at h
  dsimp only at bound ⊢
  linarith only [h, bound]

end

end WeakTotalColoring.VirtualAuxiliary

