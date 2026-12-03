import WeakTotalColoringMathlib.Theorem18DenseScores

namespace WeakTotalColoring

open PointChoices DenseAssignments NeutralSelection ColorCut GraphFinsets SparseStartup
open scoped Classical BigOperators
noncomputable section

theorem eventually_pair_moderate_placement (scale J : Nat) (fit : 401 ≤ scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff, ∀ {n : Nat} {G : Graph (Fin n)}
      {partition : DenseDecomposition G D scale 400} {old : EdgeColoring G (Fin (D+1))}
      {regular : G.Regular D} {prepared : NarrowPartition partition old regular}
      {bits : Fin n → Bool}
      (sparse : CompletedSparsePrefix partition old regular prepared bits J),
      (∀ x c, ((neighbors G x).filter (fun y => old.missingColor regular y=c)).card ≤ cutMissingCap 12000016 D) →
      (∀ b c, ((partition.blocks b).filter (fun x => old.missingColor regular x=c)).card ≤ cutMissingCap 12000016 D) →
      ∃ paired : PairedStage sparse.narrow prepared.legal regular (denseHeavyThreshold D scale)
        (denseInitiallyModerateLoss D J) (finalReplayBudget D scale),
        (∀ b, (unusedModerate sparse.narrow prepared.legal paired.omitted (denseHeavyThreshold D scale)
          (denseInitiallyModerateLoss D J) paired.valid b).card ≤ finalReplayBudget D scale) ∧
          Nonempty (ModerateStage sparse.narrow prepared.legal paired) := by
  let C := denseBoundaryConstant scale
  let k := 8*J+3
  have scalePos : 0 < scale := by omega
  obtain ⟨numeric,np,availability⟩ := eventually_availability_scales scale C k fit (by dsimp [k]; omega)
  obtain ⟨heavy,_,chooseHeavy⟩ := eventually_blockRestrictions_bounds.{0} scale 100 20 C k
    (by decide) (by decide) (by decide) (by omega)
  let cutoff := max 2 (max numeric heavy)
  refine ⟨cutoff,(by decide : 0 < 2).trans_le (Nat.le_max_left _ _),?_⟩
  intro D large n G partition old regular prepared bits sparse missingNeighbors missingBlocks
  have rest : max numeric heavy ≤ D := (Nat.le_max_right _ _).trans large
  have Dtwo : 2 ≤ D := (Nat.le_max_left _ _).trans large
  have Dpos : 0 < D := by omega
  have a := availability D ((Nat.le_max_left _ _).trans rest)
  let r := dyadicDegreeRoot D scale
  let L := finalReplayBudget D scale
  let H := denseHeavyThreshold D scale
  let B := denseBoundaryConstant scale*r^(2*scale-400)
  let W := 2*H
  let K := cutMissingCap 12000016 D
  let initialLoss := denseInitiallyModerateLoss D J
  have rpos : 0 < r := dyadicDegreeRoot_pos D scale
  have heavyPos : 0 < H := Nat.pow_pos rpos
  have Wpos : 0 < W := by omega
  have Kheavy : K ≤ H := a.missing
  have HL : H ≤ L := Nat.pow_le_pow_right rpos (by omega)
  have highBelow : densePairThreshold D scale ≤ H := Nat.pow_le_pow_right rpos (by omega)
  have widthLarge : 100*L ≤ denseNarrowWidth D scale :=
    scaled_dyadic_power_le rpos ((by decide : 100 ≤ 1000).trans a.rootLarge) (by omega)
  have boundary := partition_boundary_scaled partition Dpos (by omega)
  have ⟨_,heavyMass,modMass,_,_,_,_⟩ := chooseHeavy D ((Nat.le_max_right _ _).trans rest) old
    partition.blocks partition.sparse regular (fun {b d} ne => partition.blocks_disjoint ne) boundary
  have modCap' (b : partition.Index) : (initiallyModerate old (partition.blocks b) initialLoss).card ≤ C*r^(scale-399) := by
    have h := modMass b
    change (initiallyModerate old (partition.blocks b) initialLoss).card ≤ C*r^(scale-4*100+1) at h
    rwa [show scale-4*100+1=scale-399 by omega] at h
  have heavyCap (b : partition.Index) : (heavyVertices G (partition.blocks b) H).card ≤ C*r^(scale-380) := by
    have h := heavyMass b
    change (heavyVertices G (partition.blocks b) H).card ≤ C*r^(scale-4*100+20) at h
    rwa [show scale-4*100+20=scale-380 by omega] at h
  have pairedCount (b : partition.Index) : (prepared.pairs b).card ≤ L := (prepared.pairCount b).trans a.pairs
  have narrowedCount (b : partition.Index) :
      (narrowFor (old := old) partition.blocks prepared.pairs (denseNarrowWidth D scale) (fun {b d} ne => partition.blocks_disjoint ne)).need b ≤ L :=
    (prepared.narrowCount b).trans a.narrow
  have close (b : partition.Index) : D+1 ≤ (partition.blocks b).card+L :=
    (partition_size_scaled partition b).1.trans (Nat.add_le_add_left a.gap _)
  have interior (b : partition.Index) (x : Fin n) (inside : x ∈ partition.blocks b) :
      4*(neighbors G x \ partition.blocks b).card ≤ D := by
    have cap := partition.inside_exterior_degree_le regular b x inside
    omega
  have someLow (b : partition.Index) (e : Fin n×Fin n) (he : e ∈ prepared.pairs b) :
      (neighbors G e.1 \ partition.blocks b).card ≤ L ∨ (neighbors G e.2 \ partition.blocks b).card ≤ L := by
    have loc := (prepared.legal b).inside e he
    have low (x : Fin n) (inside : x ∈ partition.blocks b)
        (notHigh : x ∉ ComplementMatching.highExterior G (partition.blocks b) (densePairThreshold D scale)) :
        (neighbors G x \ partition.blocks b).card ≤ L :=
      (Nat.le_of_not_gt (fun h => notHigh (Finset.mem_filter.mpr ⟨inside,h⟩))).trans a.exterior
    exact (prepared.lowEnd b e he).imp (low e.1 loc.1) (low e.2 loc.2.1)
  have site (b : partition.Index) (x : Fin n) : exteriorWeight G (partition.blocks b) x ≤ 3*D/4 := by
    by_cases outside : x ∉ partition.blocks b
    · simpa [exteriorWeight,outside] using partition.exterior_degree_le b x outside
    · rw [exteriorWeight,if_neg outside]
      exact Nat.zero_le _
  have withinK (b : partition.Index) (x : Fin n) (c : Fin (D+1)) :
      (insideMissingRow G (old.missingColor regular) (partition.blocks b) x c).card ≤ K := by
    have included : insideMissingRow G (old.missingColor regular) (partition.blocks b) x c ⊆
        (neighbors G x).filter (fun y => old.missingColor regular y=c) := by
      intro y hy
      have raw := (@Finset.mem_filter (Fin n) (fun z => old.missingColor regular z=c)
        (fun _ => Classical.propDecidable _) (neighbors G x ∩ partition.blocks b) y).mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp raw.1).1,raw.2⟩
    exact (Finset.card_le_card included).trans (missingNeighbors x c)
  have missingInBlock (b : partition.Index) (c : Fin (D+1)) :
      ((partition.blocks b).filter (fun x => old.IsMissing x c)).card ≤ K := by
    have subset : (partition.blocks b).filter (fun x => old.IsMissing x c) ⊆
        (partition.blocks b).filter (fun x => old.missingColor regular x=c) := by
      intro x hx
      obtain ⟨atBlock,absent⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨atBlock,(old.eq_missingColor_of_isMissing regular absent).symm⟩
    exact (Finset.card_le_card subset).trans (missingBlocks b c)
  let touched := 2*2^scale*r^20
  have touches : 2*D ≤ touched*(H+1) := by
    have lim := (dyadicDegreeRoot_power_bounds Dpos scalePos).2.le
    have split : r^scale = r^20*H := by
      unfold H denseHeavyThreshold
      change r^scale = r^20*r^(scale-20)
      rw [← pow_add,show 20+(scale-20)=scale by omega]
    calc
      _ ≤ 2*(2^scale*r^scale) := Nat.mul_le_mul_left _ lim
      _ = touched*H := by rw [split]; dsimp [touched]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ H)
  have base := a.replay
  change ∃ R J, 1 ≤ R ∧ 8*R<L ∧ 2*W≤L/(W.log2+1) ∧ 12*B≤R*(L/(W.log2+1)) ∧
    J*(2*W)≤L/(W.log2+1) ∧ 4*D*(D+1)≤2^(J+1) at base
  obtain ⟨R,depth,Rpos,budget,margin,supply,low,records⟩ := base
  obtain ⟨paired⟩ := exists_pair_placement sparse.narrow prepared.legal regular
    Wpos Rpos budget margin supply low records a.belowDegree close pairedCount narrowedCount sparse.sparseHeads
    interior someLow (le_rfl : 2*H ≤ W) (Nat.mul_le_mul_left 2 Kheavy) withinK touched
    (C*r^(scale-399)) (C*r^(scale-380)) touches modCap' heavyCap a.heavyPairBans boundary
  have policy : HeavyColorPolicy sparse.selection partition.blocks H initialLoss :=
    blockRestrictions_heavyColorPolicy partition.blocks partition.sparse H initialLoss sparse.selection
      (fun x => (sparse.domain x).mp) sparse.proper sparse.bans
  have modSmall (b : partition.Index) :
      (initiallyModerate old (partition.blocks b) initialLoss).card+
        (heavyVertices G (partition.blocks b) H).card ≤ L :=
    (Nat.add_le_add (modCap' b) (heavyCap b)).trans a.moderate
  refine ⟨paired,fun b => (moderate_count_le sparse.narrow prepared.legal paired b).trans (modSmall b),?_⟩
  exact exists_moderate_placement sparse.narrow prepared.legal paired Wpos Rpos budget margin supply low records
    a.belowDegree widthLarge a.initialLoss close (fun b => (partition.blocks_size_linear Dtwo b).2)
    pairedCount narrowedCount sparse.sparseHeads modSmall highBelow prepared.covered policy prepared.lowEnd
    site (by omega : 4*(3*D/4) ≤ 3*D) sparse.beforePairs_light (by omega : H≤W) (by omega : K≤W)
    (Kheavy.trans HL) withinK missingInBlock boundary

end
end WeakTotalColoring
