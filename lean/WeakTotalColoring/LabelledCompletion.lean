import WeakTotalColoring.CompletedConflictHost
import WeakTotalColoring.ConflictCounts

namespace WeakTotalColoring

universe u v w z

namespace Graph

open DegreeCompletion

variable {V : Type u} {W : Type v} (G : Graph V)
variable (copies : List W) (distinct : copies.Nodup) (listed : ∀ i, i ∈ copies)

/-- Replicate a graph on a finite set of copy labels. -/
noncomputable def disjointCopies : Graph (V × W) where
  adj x y := open Classical in G.adj x.1 y.1 && decide (x.2 = y.2)
  symm x y := by rw [G.symm x.1 y.1, decide_eq_decide.mpr eq_comm]
  loopless x := by simp [G.loopless]
  vertices := cartesian G.vertices copies
  vertices_nodup := cartesian_nodup G.vertices_nodup distinct
  mem_vertices x := mem_cartesian.mpr ⟨G.mem_vertices x.1, listed x.2⟩

theorem disjointCopies_adj_iff (x y : V × W) :
    (G.disjointCopies copies distinct listed).Adj x y ↔ G.Adj x.1 y.1 ∧ x.2 = y.2 := by
  classical
  unfold Adj disjointCopies
  rw [Bool.and_eq_true_iff, decide_eq_true_iff]

private theorem copy_filter_lengths (pred : V → Bool) (index : W) :
    ((G.disjointCopies copies distinct listed).vertices.filter
      (fun p => open Classical in pred p.1 && decide (index = p.2))).length =
      (G.vertices.filter pred).length := by
  classical
  let H := G.disjointCopies copies distinct listed
  let embed := fun x : V => (x, index)
  have nodup : ((G.vertices.filter pred).map embed).Nodup := by
    apply List.pairwise_map.mpr
    apply (G.vertices_nodup.filter pred).imp
    intro a b ne eq
    exact ne (congrArg Prod.fst eq)
  have perm : (H.vertices.filter (fun p => pred p.1 && decide (index = p.2))).Perm
      ((G.vertices.filter pred).map embed) := by
    apply (List.perm_ext_iff_of_nodup (H.vertices_nodup.filter _) nodup).mpr
    rintro ⟨value, tag⟩
    simp only [List.mem_filter, H.mem_vertices, true_and, Bool.and_eq_true_iff,
      decide_eq_true_iff, List.mem_map, G.mem_vertices, embed, Prod.mk.injEq]
    constructor
    · rintro ⟨yes, rfl⟩
      exact ⟨value, yes, rfl, rfl⟩
    · rintro ⟨x, yes, rfl, rfl⟩
      exact ⟨yes, rfl⟩
  exact perm.length_eq.trans (List.length_map _)

theorem disjointCopies_degree (x : V × W) :
    (G.disjointCopies copies distinct listed).degree x = G.degree x.1 :=
  copy_filter_lengths G copies distinct listed (G.adj x.1) x.2

theorem disjointCopies_codegree_le {B : Nat} (bound : ∀ {x y}, x ≠ y → G.codegree x y ≤ B)
    {x y : V × W} (ne : x ≠ y) :
    (G.disjointCopies copies distinct listed).codegree x y ≤ B := by
  classical
  let H := G.disjointCopies copies distinct listed
  change H.codegree x y ≤ B
  by_cases eq : x.2 = y.2
  · have different : x.1 ≠ y.1 := fun h => ne (Prod.ext h eq)
    have predicate : (fun p => H.adj x p && H.adj y p) =
        (fun p => (G.adj x.1 p.1 && G.adj y.1 p.1) && decide (x.2 = p.2)) := by
      funext p
      change ((G.adj x.1 p.1 && decide (x.2 = p.2)) &&
        (G.adj y.1 p.1 && decide (y.2 = p.2))) = _
      rw [← eq]
      by_cases e : x.2 = p.2 <;> simp [e]
    unfold Graph.codegree
    rw [predicate]
    exact Nat.le_trans (Nat.le_of_eq (copy_filter_lengths G copies distinct listed
      (fun v => G.adj x.1 v && G.adj y.1 v) x.2)) (bound different)
  · unfold Graph.codegree
    have empty : H.vertices.filter (fun p => H.adj x p && H.adj y p) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p _ active
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp active
      have l := (disjointCopies_adj_iff G copies distinct listed x p).mp left
      have r := (disjointCopies_adj_iff G copies distinct listed y p).mp right
      exact eq (l.2.trans r.2.symm)
    rw [empty]
    exact Nat.zero_le _

end Graph

namespace LabelledConflictHost

open DegreeCompletion

variable {V : Type u} {S : Type v} {I : Type w} {C : Type z}
variable {G : Graph V} {H : MultiHypergraph S I}
variable {k J : Nat} {zero : Fin k} {deficit : S → Nat}

/-- Labels are inherited within each copy. Items added to complete
degrees carry no labels and have no conflicts. -/
noncomputable def completedWithLabels (d : LabelledConflictHost G H C) (cap : ∀ s, deficit s ≤ J) :
    LabelledConflictHost
      (G.disjointCopies (words k J) words_nodup mem_words) (DegreeCompletion.completed (zero := zero) cap H) C where
  conflict := completedConflicts d.conflict
  labels i := match i with
    | .inl (a, tag) => (d.labels a).map fun label => ((label.1, tag), label.2)
    | .inr _ => []
  unique_label := by
    intro a b label l r
    cases a with
    | inr extra => exact (List.not_mem_nil l).elim
    | inl first =>
      cases b with
      | inr extra => exact (List.not_mem_nil r).elim
      | inl second =>
        obtain ⟨oldA, tagA⟩ := first
        obtain ⟨oldB, tagB⟩ := second
        obtain ⟨labelA, inA, eqA⟩ := List.mem_map.mp l
        obtain ⟨labelB, inB, eqB⟩ := List.mem_map.mp r
        have same := eqA.trans eqB.symm
        have tags : tagA = tagB :=
          congrArg (fun q : (V × Word k J) × C => q.1.2) same
        have labels : labelA = labelB :=
          congrArg (fun q : (V × Word k J) × C => (q.1.1, q.2)) same
        exact congrArg Sum.inl (Prod.ext (d.unique_label (labels ▸ inA) inB) tags)
  conflict_label := by
    intro a b near
    obtain ⟨i, j, tag, rfl, rfl, conflict⟩ := completedConflicts_adjacent_destruct d.conflict near
    obtain ⟨x, y, c, first, second, edge⟩ := d.conflict_label conflict
    exact ⟨(x, tag), (y, tag), c, List.mem_map.mpr ⟨(x,c), first, rfl⟩,
      List.mem_map.mpr ⟨(y,c), second, rfl⟩,
      (Graph.disjointCopies_adj_iff G _ _ _ _ _).mpr ⟨edge, rfl⟩⟩

theorem completedWithLabels_label_bound (d : LabelledConflictHost G H C) (cap : ∀ s, deficit s ≤ J)
    {B : Nat} (bound : ∀ i, (d.labels i).length ≤ B) (item : CompletedItem I zero J deficit) :
    ((d.completedWithLabels cap).labels item).length ≤ B := by
  cases item with
  | inl old => simpa [completedWithLabels] using bound old.1
  | inr extra => exact Nat.zero_le _

end LabelledConflictHost
end WeakTotalColoring
