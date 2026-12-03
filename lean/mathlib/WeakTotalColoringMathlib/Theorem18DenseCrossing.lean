import WeakTotalColoringMathlib.DenseBlockCrossingNeighbors
import WeakTotalColoringMathlib.SparseLoadCounts
import WeakTotalColoringMathlib.SparseStartupExtraMeanLower

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets ColorCut DenseAssignments SparseStartup

variable {n D M P scale J : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale 400)
variable {regular : G.Regular D} {timePositive : 0 < M} {ε : Rat} {light : Nat}
variable (setup : BalancedPartitionCut partition regular timePositive ε light)

def denseCrossingHeads (bits : Fin n → Bool) (x : Fin n) : Finset (Fin n) :=
  (crossingHeads G bits x).toFinset.filter (fun y => y ∉ partition.sparse)

theorem denseCrossingHeads_card_lower (x : Fin n) :
    (prefixDenseNeighbors partition x : ℝ)/2-2*(cutError D : ℝ) ≤
      (denseCrossingHeads partition setup.bits x).card := by
  let S := (crossingHeads G setup.bits x).toFinset
  let selected := S.filter (fun y => y ∈ partition.sparse)
  have split : selected.card + (denseCrossingHeads partition setup.bits x).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have total : |(S.card : ℝ)-(D : ℝ)/2| ≤ (cutError D : ℝ) := by
    have test := (setup.cut.1 x none).le
    change |((crossingHeads G setup.bits x).length : Rat) - ((cutNeighbors G x).length : Rat)/2| ≤ _ at test
    have length : (cutNeighbors G x).length = D := regular x
    rw [length] at test
    have cast := (Rat.cast_le (K := ℝ)).mpr test
    push_cast at cast
    simpa only [S,List.toFinset_card_of_nodup (crossingHeads_nodup setup.bits x)] using cast
  have selectedEq : selected.card =
      starCount x (cutSubset G partition.cutTag x (some none)) setup.bits := by
    unfold starCount
    rw [← List.toFinset_card_of_nodup ((cutSubset_nodup partition.cutTag x (some none)).filter _)]
    congr 1
    ext y
    simp only [selected,S,Finset.mem_filter,List.mem_toFinset,mem_crossingHeads,List.mem_filter,
      partition.cutSubset_sparse,Finset.mem_inter,mem_neighbors,bne_iff_ne]
    tauto
  have sparse : |(selected.card : ℝ)-((neighbors G x ∩ partition.sparse).card : ℝ)/2| ≤ (cutError D : ℝ) := by
    have test := (setup.cut.1 x (some none)).le
    rw [← selectedEq,partition.cutSubset_sparse_length x] at test
    have cast := (Rat.cast_le (K := ℝ)).mpr test
    push_cast at cast
    exact cast
  have raw : ((neighbors G x ∩ partition.sparse).card : ℝ) + (prefixDenseNeighbors partition x : ℝ) = D := by
    exact_mod_cast sparse_degree_add_dense partition regular x
  have splitReal : (selected.card : ℝ)+(denseCrossingHeads partition setup.bits x).card = S.card := by
    exact_mod_cast split
  linarith only [raw,splitReal,(abs_le.mp total).1,(abs_le.mp sparse).2]

theorem prefixExtraBeforeCoins_mean_lower
    (nonempty : ∀ i, 0 < (crossingHeads G setup.bits i).length)
    (priorityPositive : 0 < P)
    (extra : (i : Fin n) → FiniteProbability (Fin (D+1) → Bool))
    (target : Rat) (target0 : 0 ≤ target)
    (x : Fin n) (internalError : (cutError D : ℝ) ≤ (D : ℝ)/200)
    (exteriorError : 2*(cutError D : ℝ) ≤ (prefixDenseNeighbors partition x : ℝ)/100)
    (palette : ∀ u, ((crossingHeads G setup.bits u).length : ℝ) ≤ (51/100 : ℝ)*(D : ℝ))
    (survives : ∀ u, ∀ i : Fin (crossingHeads G setup.bits u).length,
      (21/50 : ℝ) ≤ meanKernel (M := M) setup.coloring setup.bits i)
    (quiet : ∀ c, (14/25 : ℝ) ≤ (proposalLaw setup.bits nonempty timePositive).mass
      (neighborColorQuiet setup.coloring setup.bits x c))
    {ρ : ℝ} (rho0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ u, 1/((crossingHeads G setup.bits u).length : ℝ) ≤ ρ)
    (coupling : ρ+(D : ℝ)*ρ*quietCouplingError D ρ ≤ 1/500) :
    (2/25 : ℝ)*prefixExteriorFraction partition x*(D : ℝ) ≤
      (independentTrials (startupTrials setup.coloring (denseSparseRestrictions partition setup.coloring J)
        (setup.coloring.missingColor regular) setup.bits nonempty timePositive priorityPositive extra target target0)).toReal.expectation
      (fun ω => ((extraBeforeCoins setup.coloring setup.bits partition.cutTag x ω).card : ℝ)) := by
  let old := setup.coloring
  let b := setup.bits
  let R := denseSparseRestrictions partition old J
  let cells := extraOptionSites old b partition.cutTag x
  let heads := denseCrossingHeads partition b x
  have D0 : 0 < D := by have := setup.degree; omega
  have Dpos : (0 : ℝ) < D := by exact_mod_cast D0
  have headCount : heads.card ≤ cells.card := by
    apply extraOptionSites_card_ge_of_heads old b partition.cutTag x heads
    · intro y hy
      exact List.mem_toFinset.mp (Finset.mem_filter.mp hy).1
    · intro y hy
      have dense : y ∉ partition.sparse := (Finset.mem_filter.mp hy).2
      cases result : partition.cutTag y with
      | none => exact False.elim (dense ((partition.cutTag_none y).mp result))
      | some d => exact ⟨d,rfl⟩
  have each (e : Fin (D+1) × Fin n) (listed : e ∈ cells) :
      (1/6 : ℝ) ≤ (proposalLaw b nonempty timePositive).mass (extraRawTest old b partition.cutTag x e) := by
    simp only [cells,extraOptionSites,Finset.mem_filter] at listed
    obtain ⟨d,owns⟩ := listed.2
    let S := partition.blockCrossingNeighbors b e.2 d
    have atBlock : e.2 ∈ partition.blocks d := (partition.cutTag_some e.2 d).mp owns
    have parts (u : Fin n) (listed : u ∈ S) : u ∈ crossingHeads G b e.2 ∧ u ∈ partition.blocks d :=
      (partition.mem_blockCrossingNeighbors b e.2 u d).mp listed
    exact extraRawTest_mass_ge_one_sixth old b partition.cutTag nonempty timePositive regular D0 x e d S owns
      (fun u hu => (partition.cutTag_some u d).mpr (parts u hu).2)
      (fun u hu => (parts u hu).1)
      (partition.blockCrossingNeighbors_internal_lower setup internalError e.2 d atBlock)
      (fun u _ => palette u) (fun u _ => survives u) (quiet e.1) rho0 small marginal coupling
  have bound := extraBeforeCoins_startup_mean_lower old R (old.missingColor regular) b partition.cutTag
    nonempty timePositive priorityPositive extra target target0 x cells (fun _ h => h) each
  refine le_trans ?_ bound
  have headReal : (heads.card : ℝ) ≤ cells.card := by exact_mod_cast headCount
  have positive : (0 : ℝ) ≤ prefixDenseNeighbors partition x := Nat.cast_nonneg _
  have physical := denseCrossingHeads_card_lower partition setup x
  have exteriorEq : prefixExteriorFraction partition x*(D : ℝ) = (prefixDenseNeighbors partition x : ℝ) := by
    unfold prefixExteriorFraction
    field_simp
  rw [mul_assoc,exteriorEq]
  linarith only [headReal,positive,physical,exteriorError]

end
end WeakTotalColoring
