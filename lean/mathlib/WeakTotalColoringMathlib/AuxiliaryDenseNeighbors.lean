import WeakTotalColoringMathlib.Theorem18Prefix
import WeakTotalColoringMathlib.VirtualAuxiliaryPairs

namespace WeakTotalColoring.VirtualAuxiliary

open DenseAssignments GraphFinsets
open scoped Classical BigOperators
noncomputable section

variable {n D : Nat} {G : Graph (Fin n)}

private def nonneighbors (N : Finset (Fin n)) (y : Fin n) : Finset (Fin n) :=
  (N \ neighbors G y).erase y

private theorem nonneighbors_card_add (regular : G.Regular D) (x y : Fin n)
    (inside : y ∈ neighbors G x) :
    (nonneighbors (G := G) (neighbors G x) y).card + (neighbors G y ∩ neighbors G x).card+1 = D := by
  have noLoop : y ∉ neighbors G y := by simp [mem_neighbors,Graph.Adj,G.loopless]
  have listed : y ∈ neighbors G x \ neighbors G y := Finset.mem_sdiff.mpr ⟨inside,noLoop⟩
  have counted := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_right : neighbors G y ∩ neighbors G x ⊆ neighbors G x)
  have same : neighbors G x \ (neighbors G y ∩ neighbors G x) = neighbors G x \ neighbors G y := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [same,neighbors_card,regular x] at counted
  have one := Finset.card_erase_add_one listed
  unfold nonneighbors
  omega

private theorem nonneighbors_from_small_attachment (regular : G.Regular D) (large : 16 ≤ D)
    (x y : Fin n) (T : Finset (Fin n)) (adjacent : y ∈ neighbors G x)
    (inside : 3*D ≤ 4*(neighbors G y ∩ T).card) (small : 2*(neighbors G x ∩ T).card ≤ D) :
    D ≤ 16*(nonneighbors (G := G) (neighbors G x) y).card := by
  let S := neighbors G y ∩ T
  have outside := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : S ∩ neighbors G x ⊆ S)
  have mass : (S ∩ neighbors G x).card ≤ (neighbors G x ∩ T).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨b,(Finset.mem_inter.mp a).2⟩
  have inject : (S \ (S ∩ neighbors G x)).card ≤ (neighbors G y \ neighbors G x).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp a).1,fun h => b (Finset.mem_inter.mpr ⟨a,h⟩)⟩
  have diff := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : neighbors G y ∩ neighbors G x ⊆ neighbors G y)
  have same : neighbors G y \ (neighbors G y ∩ neighbors G x) = neighbors G y \ neighbors G x := by
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [same,neighbors_card,regular y] at diff
  have degree := nonneighbors_card_add regular x y adjacent
  change 3*D ≤ 4*S.card at inside
  omega

private theorem nonneighbors_from_light_exterior (regular : G.Regular D) (large : 16 ≤ D)
    (x y : Fin n) (T : Finset (Fin n)) (adjacent : y ∈ neighbors G x)
    (external : 8*(neighbors G y \ T).card ≤ D) (restricted : 4*(neighbors G x ∩ T).card ≤ 3*D) :
    D ≤ 16*(nonneighbors (G := G) (neighbors G x) y).card := by
  have cover : neighbors G y ∩ neighbors G x ⊆ (neighbors G x ∩ T) ∪ (neighbors G y \ T) := by
    intro z hz
    obtain ⟨first,other⟩ := Finset.mem_inter.mp hz
    by_cases here : z ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨other,here⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨first,here⟩)
  have cap := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have degree := nonneighbors_card_add regular x y adjacent
  omega

private theorem highExterior_count_small (T : Finset (Fin n)) (D0 : 0 < D)
    (boundary : 64*(∑ y ∈ T, (neighbors G y \ T).card) ≤ D*D) :
    8*(ComplementMatching.highExterior G T (D/8)).card ≤ D := by
  let high := ComplementMatching.highExterior G T (D/8)
  have h := ComplementMatching.highExterior_card_mul_le G T (D/8)
  have scale : D ≤ 8*(D/8+1) := by omega
  have counted : (8*high.card)*D ≤ D*D := calc
    _ ≤ (8*high.card)*(8*(D/8+1)) := Nat.mul_le_mul_left _ scale
    _ = 64*(high.card*(D/8+1)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans boundary
  exact Nat.le_of_mul_le_mul_right counted D0

private theorem block_nonneighbor_sum (regular : G.Regular D) (large : 16 ≤ D) (x : Fin n)
    (T : Finset (Fin n)) (localDegree : ∀ y ∈ T, 3*D ≤ 4*(neighbors G y ∩ T).card)
    (outerDegree : 4*(neighbors G x ∩ T).card ≤ 3*D)
    (boundary : 64*(∑ y ∈ T, (neighbors G y \ T).card) ≤ D*D) :
    (neighbors G x ∩ T).card*D ≤ 32*(∑ y ∈ neighbors G x ∩ T,
      (nonneighbors (G := G) (neighbors G x) y).card) := by
  let A := neighbors G x ∩ T
  let single (y : Fin n) := (nonneighbors (G := G) (neighbors G x) y).card
  have enough (rows : Finset (Fin n)) (included : rows ⊆ A)
      (count : A.card ≤ 2*rows.card) (good : ∀ y ∈ rows, D ≤ 16*single y) :
      A.card*D ≤ 32*(∑ y ∈ A, single y) := by
    have central : rows.card*D ≤ 16*(∑ y ∈ rows, single y) := by
      calc
        _ = ∑ _ ∈ rows, D := by simp
        _ ≤ ∑ y ∈ rows, 16*single y := Finset.sum_le_sum good
        _ = _ := (Finset.mul_sum _ _ _).symm
    have growth := Nat.mul_le_mul_left 2 (central.trans (Nat.mul_le_mul_left 16
      (Finset.sum_le_sum_of_subset included)))
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at growth
    exact (Nat.mul_le_mul_right _ count).trans growth
  by_cases little : 2*A.card ≤ D
  · apply enough A (Finset.Subset.refl _) (by omega)
    intro y hy
    obtain ⟨near,atT⟩ := Finset.mem_inter.mp hy
    exact nonneighbors_from_small_attachment regular large x y T near (localDegree y atT) little
  · let high := ComplementMatching.highExterior G T (D/8)
    let good := A \ high
    have hcount : 8*high.card ≤ D := highExterior_count_small T (by omega) boundary
    have split := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : A ∩ high ⊆ A)
    have same : A \ (A ∩ high) = good := by
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_inter,good]
      tauto
    rw [same] at split
    have hbad := Finset.card_le_card (Finset.inter_subset_right : A ∩ high ⊆ high)
    apply enough good Finset.sdiff_subset (by omega)
    intro y hy
    obtain ⟨atA,low⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨near,atT⟩ := Finset.mem_inter.mp atA
    have bounded : (neighbors G y \ T).card ≤ D/8 :=
      Nat.le_of_not_gt fun exceeding => low (Finset.mem_filter.mpr ⟨atT,exceeding⟩)
    exact nonneighbors_from_light_exterior regular large x y T near (by omega) outerDegree

private theorem ordered_nonneighbors_count (x : Fin n) :
    (∑ y ∈ neighbors G x, (nonneighbors (G := G) (neighbors G x) y).card) =
      2*(neighborhoodNonedges G x).card := by
  let N := neighbors G x
  let oriented := neighborhoodNonedges G x
  let row (y : Fin n) := (nonneighbors (G := G) N y).image (Prod.mk y)
  have apart : (↑N : Set (Fin n)).PairwiseDisjoint row := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨y,_,same⟩ := Finset.mem_image.mp ha
    obtain ⟨z,_,other⟩ := Finset.mem_image.mp hb
    exact ne (congrArg Prod.fst (same.trans other.symm))
  have cover : N.biUnion row = oriented ∪ oriented.image Prod.swap := by
    ext e
    rcases e with ⟨y,z⟩
    constructor
    · intro h
      obtain ⟨a,near,witness⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,atRow,same⟩ := Finset.mem_image.mp witness
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have ⟨different,inside⟩ := Finset.mem_erase.mp atRow
      have ⟨atZ,noEdge⟩ := Finset.mem_sdiff.mp inside
      have noAdj : ¬ G.Adj a v := fun adj => noEdge ((mem_neighbors _ _ _).mpr adj)
      rcases lt_or_gt_of_ne different with high | low
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(v,a),?_,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨atZ,near⟩,high,fun edge => noAdj (G.adj_symm edge)⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨near,atZ⟩,low,noAdj⟩)
    · rintro h
      rcases Finset.mem_union.mp h with low | high
      · obtain ⟨location,ord,noAdj⟩ := Finset.mem_filter.mp low
        obtain ⟨atY,atZ⟩ := Finset.mem_product.mp location
        exact Finset.mem_biUnion.mpr ⟨y,atY,Finset.mem_image.mpr
          ⟨z,Finset.mem_erase.mpr ⟨ord.ne.symm,Finset.mem_sdiff.mpr
            ⟨atZ,fun edge => noAdj ((mem_neighbors _ _ _).mp edge)⟩⟩,rfl⟩⟩
      · obtain ⟨f,listed,eq⟩ := Finset.mem_image.mp high
        have reversal : f=(z,y) := Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
        subst f
        obtain ⟨location,ord,noAdj⟩ := Finset.mem_filter.mp listed
        obtain ⟨atZ,atY⟩ := Finset.mem_product.mp location
        exact Finset.mem_biUnion.mpr ⟨y,atY,Finset.mem_image.mpr
          ⟨z,Finset.mem_erase.mpr ⟨ord.ne,Finset.mem_sdiff.mpr
            ⟨atZ,fun edge => noAdj (G.adj_symm ((mem_neighbors _ _ _).mp edge))⟩⟩,rfl⟩⟩
  have separating : Disjoint oriented (oriented.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro e first second
    have small := (Finset.mem_filter.mp first).2.1
    obtain ⟨f,listed,rev⟩ := Finset.mem_image.mp second
    have opposite := (Finset.mem_filter.mp listed).2.1
    rw [← rev] at small
    exact lt_asymm opposite small
  calc
    _ = ∑ y ∈ N, (row y).card := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)).symm
    _ = (N.biUnion row).card := (Finset.card_biUnion apart).symm
    _ = _ := by
      rw [cover,Finset.card_union_of_disjoint separating,Finset.card_image_of_injective _ Prod.swap_injective]
      change oriented.card+oriented.card = 2*oriented.card
      omega

theorem neighborhoodNonedges_dense_lower {scale exponent : Nat}
    (partition : DenseDecomposition G D scale exponent) (regular : G.Regular D)
    (large : 16 ≤ D) (x : Fin n) (sparse : x ∈ partition.sparse)
    (boundary : ∀ b, 64*(∑ y ∈ partition.blocks b, (neighbors G y \ partition.blocks b).card) ≤ D*D) :
    (neighbors G x \ partition.sparse).card*D ≤ 64*(neighborhoodNonedges G x).card := by
  let N := neighbors G x
  let sites (b : partition.Index) := N ∩ partition.blocks b
  let nonedges (y : Fin n) := (nonneighbors (G := G) N y).card
  have exactSet : (Finset.univ.biUnion sites) = N \ partition.sparse := by
    ext y
    rw [Finset.mem_biUnion,Finset.mem_sdiff,partition.mem_sparse]
    push Not
    simp only [Finset.mem_univ,true_and,sites,Finset.mem_inter]
    exact ⟨fun ⟨b,hit,atB⟩ => ⟨hit,b,atB⟩,fun ⟨hit,b,atB⟩ => ⟨b,hit,atB⟩⟩
  have apart : (↑(Finset.univ : Finset partition.Index) : Set partition.Index).PairwiseDisjoint sites := by
    intro b _ d _ ne
    exact (partition.blocks_disjoint ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have each (b : partition.Index) : (sites b).card*D ≤ 32*(∑ y ∈ sites b, nonedges y) :=
    block_nonneighbor_sum regular large x (partition.blocks b) (partition.internal_degree b)
      (partition.exterior_degree b x ((partition.mem_sparse x).mp sparse b)) (boundary b)
  have all := Finset.sum_le_sum (s := Finset.univ) fun b _ => each b
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.card_biUnion apart,
    ← Finset.sum_biUnion apart, exactSet] at all
  have mono := Finset.sum_le_sum_of_subset (Finset.sdiff_subset (s := N) (t := partition.sparse)) (f := nonedges)
  exact all.trans ((Nat.mul_le_mul_left 32 mono).trans_eq (by
    change 32*(∑ y ∈ neighbors G x, (nonneighbors (G := G) (neighbors G x) y).card) = _
    rw [ordered_nonneighbors_count]
    omega))

theorem openMissingPairs_eq_neighborhoodNonedges (x : Fin n) :
    G.openMissingPairs x = (neighborhoodNonedges G x).card := by
  have q : G.openNonedgeCount x = ∑ y ∈ neighbors G x, (nonneighbors (G := G) (neighbors G x) y).card := by
    rw [G.openNonedgeCount_eq_rows]
    unfold neighbors at ⊢
    rw [← List.sum_toFinset _ (G.vertices_nodup.filter _)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((G.vertices_nodup.filter _).filter _)]
    apply congrArg Finset.card
    ext z
    simp only [List.toFinset_filter, Finset.mem_filter, nonneighbors, Finset.mem_erase, Finset.mem_sdiff,
      Bool.and_eq_true, Bool.not_eq_true, decide_eq_true_eq, neighbors,List.mem_toFinset,G.mem_vertices,true_and]
    cases adjacent : G.adj y z <;> simp [adjacent,ne_comm,and_comm,and_left_comm]
  rw [ordered_nonneighbors_count,G.openNonedgeCount_eq_twice] at q
  omega

theorem auxiliary_empty_margin_at_sparse_site {scale M : Nat}
    (partition : DenseDecomposition G D scale 400) (regular : G.Regular D) (large : 16 ≤ D)
    (M4 : 4 ≤ M) (m : 0 < M) (x : Fin n) (sparse : x ∈ partition.sparse)
    (boundary : ∀ b, 64*(∑ y ∈ partition.blocks b, (neighbors G y \ partition.blocks b).card) ≤ D*D)
    (p0 : 0 ≤ 1 / (D : ℝ)) (p1 : 1 / (D : ℝ) ≤ 1) :
    let P := auxLaw n (1 / (D : ℝ)) p0 p1 m
    1 - VirtualColoring.retentionLimit + (Real.exp (-8)/128)*
        (1/(dyadicDegreeRoot D scale:ℝ)^400+((neighbors G x \ partition.sparse).card:ℝ)/(D:ℝ))
        - 2/(M:ℝ) ≤ P.mass (auxiliaryEmpty G x) := by
  let r := dyadicDegreeRoot D scale
  let N := (neighbors G x \ partition.sparse).card
  let p := (neighborhoodNonedges G x).card
  have d0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have rs : (0:ℝ) < r := by exact_mod_cast dyadicDegreeRoot_pos D scale
  have dense : (N:ℝ)*(D:ℝ) ≤ 64*(p:ℝ) := by
    exact_mod_cast neighborhoodNonedges_dense_lower partition regular large x sparse boundary
  have dense' : (N:ℝ)/(D:ℝ) ≤ 64*((p:ℝ)/(D:ℝ)^2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0<(D:ℝ)^2)).mpr
    calc
      _ = (N:ℝ)*(D:ℝ) := by field_simp <;> ring
      _ ≤ _ := dense
  have combinatorial : (denseTolerance D scale 400*(D : Rat))*(D : Rat) < (p : Rat) := by
    change _ < ((neighborhoodNonedges G x).card : Rat)
    rw [← openMissingPairs_eq_neighborhoodNonedges]
    exact partition.sparse_missing x sparse
  have sparseBound : (1/(r:ℝ)^400)*(D:ℝ)*(D:ℝ) ≤ p := by
    have h : (((denseTolerance D scale 400*(D:Rat))*(D:Rat):Rat):ℝ) < (p:ℝ) := by
      exact_mod_cast combinatorial
    simpa [denseTolerance,r,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast] using h.le
  have eps : 1/(r:ℝ)^400 ≤ (p:ℝ)/(D:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : 0<(D:ℝ)^2)).mpr
    simpa only [pow_two,mul_assoc] using sparseBound
  have mass : (1/(r:ℝ)^400+(N:ℝ)/(D:ℝ))/128 ≤ (p:ℝ)/(D:ℝ)^2 := by
    have pos : 0 ≤ (p:ℝ)/(D:ℝ)^2 := by positivity
    linarith only [eps,dense',pos]
  have step := mul_le_mul_of_nonneg_left mass (Real.exp_pos (-8)).le
  have base := auxiliary_empty_margin regular (by omega : 2 ≤ D) M4 m x p0 p1
  have form : (Real.exp (-8)/128)*(1/(r:ℝ)^400+(N:ℝ)/(D:ℝ)) ≤
      Real.exp (-8)*(p:ℝ)/(D:ℝ)^2 := by
    calc
      _ = Real.exp (-8)*((1/(r:ℝ)^400+(N:ℝ)/(D:ℝ))/128) := by ring
      _ ≤ Real.exp (-8)*((p:ℝ)/(D:ℝ)^2) := step
      _ = _ := by ring
  exact le_trans (by gcongr) base

/-- A polynomial finite time grid, with resolution below the sparse
occupancy errors. -/
def virtualProposalClock (D : Nat) : Nat := D^4+4

theorem eventually_auxiliary_sparse_occupancy (scale : Nat) (fit : 401 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {n : Nat} {G : Graph (Fin n)} (partition : DenseDecomposition G D scale 400) (regular : G.Regular D)
      (m : 0 < virtualProposalClock D) (p0 : 0 ≤ 1/(D:ℝ)) (p1 : 1/(D:ℝ) ≤ 1),
      ∀ x ∈ partition.sparse,
        let P := auxLaw n (1/(D:ℝ)) p0 p1 m
        1-VirtualColoring.retentionLimit+(Real.exp (-8)/256)*
          (1/(dyadicDegreeRoot D scale:ℝ)^400+((neighbors G x \ partition.sparse).card:ℝ)/(D:ℝ)) ≤
          P.mass (auxiliaryEmpty G x) := by
  have scalePos : 0 < scale := by omega
  have exp0 := Real.exp_pos (-8)
  obtain ⟨C,largeC⟩ := exists_nat_ge (512/Real.exp (-8))
  let gate := max C (64*denseBoundaryConstant scale)
  obtain ⟨root,_,roots⟩ := eventually_dyadicDegreeRoot_ge scale gate scalePos
  refine ⟨max 16 root,(by decide : 0<16).trans_le (Nat.le_max_left _ _),?_⟩
  intro D big n G partition regular m p0 p1 x hx
  let r := dyadicDegreeRoot D scale
  have d16 : 16≤D := (Nat.le_max_left _ _).trans big
  have dpos : 0<D := by omega
  have rpos : 0<r := dyadicDegreeRoot_pos D scale
  have rootGate := roots D ((Nat.le_max_right _ _).trans big)
  have degree := (dyadicDegreeRoot_power_bounds dpos scalePos).1
  have boundary (b : partition.Index) :
      64*(∑ y ∈ partition.blocks b, (neighbors G y \ partition.blocks b).card) ≤ D*D := by
    have rC : 64*denseBoundaryConstant scale ≤ r := (Nat.le_max_right _ _).trans rootGate
    calc
      _ ≤ 64*(denseBoundaryConstant scale*r^(2*scale-400)) :=
        Nat.mul_le_mul_left _ (partition_boundary_scaled partition dpos (by omega) b)
      _ = (64*denseBoundaryConstant scale)*r^(2*scale-400) := (Nat.mul_assoc _ _ _).symm
      _ ≤ r^(scale+scale) := scaled_dyadic_power_le rpos rC (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul degree degree
  have grid : C*r^400 ≤ virtualProposalClock D := by
    have cBound : C≤r := (Nat.le_max_left _ _).trans rootGate
    have dTime : D ≤ D^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right dpos (by decide : 1≤4)
    exact (scaled_dyadic_power_le rpos cBound (by omega : 400<scale)).trans
      (degree.trans (dTime.trans (Nat.le_add_right _ _)))
  have gridR : (C:ℝ)*(r:ℝ)^400 ≤ (virtualProposalClock D:ℝ) := by exact_mod_cast grid
  have scaleR := (div_le_iff₀ exp0).mp largeC
  have timeBound : (512:ℝ)*(r:ℝ)^400 ≤ Real.exp (-8)*(virtualProposalClock D:ℝ) := by
    calc
      _ ≤ ((C:ℝ)*Real.exp (-8))*(r:ℝ)^400 :=
        mul_le_mul_of_nonneg_right scaleR (by positivity)
      _ = Real.exp (-8)*((C:ℝ)*(r:ℝ)^400) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left gridR exp0.le
  have expCorrection : (2:ℝ)/(virtualProposalClock D:ℝ) ≤
      (Real.exp (-8)/256)*(1/(r:ℝ)^400) := by
    have M0 : (0:ℝ)<(virtualProposalClock D:ℝ) := by exact_mod_cast m
    have div0 : 0<(r:ℝ)^400 := by positivity
    apply (div_le_iff₀ M0).mpr
    rw [show (Real.exp (-8)/256)*(1/(r:ℝ)^400)*(virtualProposalClock D:ℝ) =
      (Real.exp (-8)*(virtualProposalClock D:ℝ)/256)/((r:ℝ)^400) by ring]
    apply (le_div_iff₀ div0).mpr
    linarith only [timeBound]
  have old := auxiliary_empty_margin_at_sparse_site partition regular d16
    (by unfold virtualProposalClock; omega) m x hx boundary p0 p1
  let density : ℝ := ((neighbors G x \ partition.sparse).card:ℝ)/(D:ℝ)
  have addDensity : (Real.exp (-8)/256)*(1/(r:ℝ)^400) ≤
      (Real.exp (-8)/256)*(1/(r:ℝ)^400+density) := by
    apply mul_le_mul_of_nonneg_left
    · exact le_add_of_nonneg_right (by positivity)
    · positivity
  change 1-VirtualColoring.retentionLimit+(Real.exp (-8)/128)*(1/(r:ℝ)^400+density)-
    2/(virtualProposalClock D:ℝ) ≤ _ at old
  change 1-VirtualColoring.retentionLimit+(Real.exp (-8)/256)*(1/(r:ℝ)^400+density) ≤ _
  linarith only [old,expCorrection.trans addDensity]

end
end WeakTotalColoring.VirtualAuxiliary
