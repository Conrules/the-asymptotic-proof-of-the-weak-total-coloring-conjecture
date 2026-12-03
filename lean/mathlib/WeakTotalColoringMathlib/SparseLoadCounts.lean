import WeakTotalColoringMathlib.SparseLoadTails
import WeakTotalColoringMathlib.Theorem18SparseMargins
import WeakTotalColoringMathlib.Theorem18SparseRawCut

namespace WeakTotalColoring

open DenseAssignments ColorCut GraphFinsets SparseStartup VirtualColoring
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)} (partition : DenseDecomposition G D scale 400)

theorem sparse_degree_add_dense (regular : G.Regular D) (root : Fin n) :
    (neighbors G root ∩ partition.sparse).card+prefixDenseNeighbors partition root=D := by
  let relevant (b : partition.Index) := neighbors G root ∩ partition.blocks b
  have union : (Finset.univ.biUnion relevant) = neighbors G root \ partition.sparse := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_univ,true_and,relevant,Finset.mem_inter,partition.mem_sparse]
    push Not
    tauto
  have apart : ((Finset.univ : Finset partition.Index) : Set partition.Index).PairwiseDisjoint relevant := by
    intro b _ c _ different
    exact (partition.blocks_disjoint different).mono Finset.inter_subset_right Finset.inter_subset_right
  have count : (neighbors G root \ partition.sparse).card = prefixDenseNeighbors partition root :=
    union.symm ▸ Finset.card_biUnion apart
  rw [← count]
  exact (add_comm _ _).trans ((Finset.card_sdiff_add_card_inter _ _).trans
    ((neighbors_card G root).trans (regular root)))

variable (old : EdgeColoring G (Fin (D+1))) (J : Nat) (bits : Fin n → Bool)
variable (regular : G.Regular D)

theorem prefix_headSites_cut_bound {K : Nat} {e : Rat}
    (cut : Section5CutGood old regular partition.cutTag K e bits) (root : Fin n) :
    ((headSites old (denseSparseRestrictions partition old J) bits root).card:ℚ) ≤ (D:ℚ)/2+e := by
  have cardBound := headSites_card_le_crossing old (denseSparseRestrictions partition old J) bits root
  have h := (Nat.cast_le (α := ℚ)).mpr cardBound
  change ((headSites old (denseSparseRestrictions partition old J) bits root).card:ℚ) ≤
    (((crossingHeads G bits root).toFinset ∩ partition.sparse).card:ℚ) at h
  rw [crossing_sparse_card_eq_starCount partition bits root] at h
  have test := (abs_lt.mp (cut.1 root (some none))).2
  rw [partition.cutSubset_sparse_length] at test
  have degree : (((neighbors G root ∩ partition.sparse).card:Nat):ℚ)≤D := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
      ((neighbors_card G root).trans (regular root)).le
  linarith only [h,test,degree]

theorem prefix_colorSites_cut_bound {K : Nat} {e : Rat}
    (cut : Section5CutGood old regular partition.cutTag K e bits) (root : Fin n) (c : Fin (D+1)) :
    ((colorSites old (denseSparseRestrictions partition old J) bits root c).card:ℚ) ≤
      ((D:ℚ)-prefixDenseNeighbors partition root)/2+e+(K:ℚ)/2+
        (((denseSparseRestrictions partition old J).artificialNeighbors (G := G) root).card:ℚ) := by
  let R := denseSparseRestrictions partition old J
  let terms := colorSites old R bits root c
  let inside := terms.filter fun t => G.Adj root t.1
  let beyond := terms.filter fun t => ¬G.Adj root t.1
  let crossed := (cutSubset G partition.cutTag root (some none)).filter
    (fun x => decide (ColorCut.Eligible old bits x c))
  have insideBound : inside.card≤crossed.length := by
    rw [← List.toFinset_card_of_nodup ((cutSubset_nodup partition.cutTag root (some none)).filter _)]
    refine Finset.card_le_card_of_injOn Prod.fst ?_
      ((colorSites_source_injective old R bits root c).mono fun _ h => (Finset.mem_filter.mp h).1)
    intro t ht
    obtain ⟨term,adj⟩ := Finset.mem_filter.mp ht
    obtain ⟨sparse,_,cell,cross⟩ := (Finset.mem_filter.mp term).2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(partition.cutSubset_sparse root t.1).mpr
        (Finset.mem_inter.mpr ⟨(mem_neighbors _ _ _).mpr adj,sparse⟩),decide_eq_true ⟨t.2,cell,cross⟩⟩)
  have beyondBound : beyond.card ≤ (R.artificialNeighbors (G := G) root).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_
      ((colorSites_source_injective old R bits root c).mono fun _ h => (Finset.mem_filter.mp h).1)
    intro t ht
    obtain ⟨term,notEdge⟩ := Finset.mem_filter.mp ht
    obtain ⟨sparse,adj,_,_⟩ := (Finset.mem_filter.mp term).2
    have edge := (R.sourceGraph_adj_iff root t.1).mp adj
    exact Finset.mem_filter.mpr ⟨sparse,((R.augmented_adj_iff root t.1).mp edge.2.2).resolve_left notEdge⟩
  have total : terms.card≤crossed.length+(R.artificialNeighbors (G := G) root).card := by
    calc
      _ ≤ (inside ∪ beyond).card := Finset.card_le_card (fun t ht => by
        by_cases adj : G.Adj root t.1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,adj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,adj⟩))
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add insideBound beyondBound)
  have h := (Nat.cast_le (α := ℚ)).mpr total
  have test := (abs_lt.mp (cut.2.1 root (some none) c)).2
  rw [eligibleCount_testedSites_eq,partition.cutSubset_sparse_length] at test
  change ((crossed.length:Nat):ℚ)-_ < _ at test
  have degree : (((neighbors G root ∩ partition.sparse).card:Nat):ℚ)+
      (prefixDenseNeighbors partition root:ℚ)=D := by exact_mod_cast sparse_degree_add_dense partition regular root
  push_cast at h
  linarith only [h,test,degree]

end
end WeakTotalColoring
