import WeakTotalColoringMathlib.PaletteGroupStatistics
import WeakTotalColoringMathlib.PaletteSplitSelection

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open GraphFinsets PaletteAveraging

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (parentColor : Fin (D + 1) → A)

def parentVertex (x : V) : A := parentColor (old.missingColor regular x)

def colorFiber (parentColor : Fin (D + 1) → A) (p : A) : Finset (Fin (D + 1)) :=
  Finset.univ.filter (fun c => parentColor c = p)

theorem mem_colorFiber (p : A) (c : Fin (D + 1)) : c ∈ colorFiber parentColor p ↔ parentColor c = p := by
  simp [colorFiber]

theorem sameParent_eq_colorVertices (x : V) :
    sameParent G (parentVertex old regular parentColor) x =
      colorVertices old regular (colorFiber parentColor (parentVertex old regular parentColor x)) := by
  ext y
  simp only [mem_sameParent, mem_colorVertices, mem_colorFiber, parentVertex]

def codegreeWeight (G : Graph V) (D : ℕ) (x y : V) : ℝ := (offDiagonalCodegree G x y : ℝ) / D

def adjacencyWeight (G : Graph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

theorem codegreeWeight_unit (regular : G.Regular D) (hD : 0 < D) (x y : V) :
    0 ≤ codegreeWeight G D x y ∧ codegreeWeight G D x y ≤ 1 := by
  unfold codegreeWeight
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨by positivity, (div_le_iff₀ hDR).mpr ?_⟩
  have h : offDiagonalCodegree G x y ≤ D := by
    by_cases he : x = y
    · simp [offDiagonalCodegree, he]
    · rw [offDiagonalCodegree, if_neg he, ← common_neighbors_card (G := G) x y, ← regular x, ← neighbors_card]
      exact Finset.card_le_card Finset.inter_subset_left
  simpa only [one_mul] using (show (offDiagonalCodegree G x y : ℝ) ≤ (D : ℝ) by exact_mod_cast h)

theorem codegreeWeight_symm (x y : V) : codegreeWeight G D x y = codegreeWeight G D y x := by
  by_cases he : x = y
  · subst y
    rfl
  · have h : G.codegree x y = G.codegree y x := by
      rw [← common_neighbors_card, ← common_neighbors_card, Finset.inter_comm]
    simp [codegreeWeight, offDiagonalCodegree, he, Ne.symm he, h]

omit [DecidableEq V] in
theorem adjacencyWeight_unit (x y : V) : 0 ≤ adjacencyWeight G x y ∧ adjacencyWeight G x y ≤ 1 := by
  unfold adjacencyWeight
  split <;> norm_num

omit [DecidableEq V] in
theorem adjacencyWeight_symm (x y : V) : adjacencyWeight G x y = adjacencyWeight G y x := by
  by_cases he : G.Adj x y
  · simp [adjacencyWeight,he,G.adj_symm he]
  · simp [adjacencyWeight,he,show ¬G.Adj y x from fun h => he (G.adj_symm h)]

theorem codegreeWeight_mass_eq (x : V) :
    (∑ y ∈ sameParent G (parentVertex old regular parentColor) x, codegreeWeight G D x y) =
      (codegreeSum old regular (colorFiber parentColor (parentVertex old regular parentColor x)) x : ℝ) / D := by
  rw [sameParent_eq_colorVertices]
  simp only [codegreeWeight, codegreeSum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

theorem adjacencyWeight_mass_eq (x : V) :
    (∑ y ∈ sameParent G (parentVertex old regular parentColor) x, adjacencyWeight G x y) =
      (neighborCount old regular (colorFiber parentColor (parentVertex old regular parentColor x)) x : ℝ) := by
  rw [sameParent_eq_colorVertices]
  let site := colorVertices old regular (colorFiber parentColor (parentVertex old regular parentColor x))
  unfold adjacencyWeight
  rw [← Finset.sum_filter]
  have h : site.filter (fun y => G.Adj x y) = neighbors G x ∩ site := by
    ext y
    simp [mem_neighbors, and_comm]
  change (∑ _ ∈ site.filter (fun y => G.Adj x y), (1 : ℝ)) = _
  rw [h]
  simp [neighborCount, site, Finset.sum_const]

theorem otherLeaves_mass_eq (x : V) :
    (∑ v ∈ neighbors G x, ((otherLeaves G (parentVertex old regular parentColor) v x).card : ℝ)) =
      (codegreeSum old regular (colorFiber parentColor (parentVertex old regular parentColor x)) x : ℝ) := by
  let fiber := colorFiber parentColor (parentVertex old regular parentColor x)
  have hx : old.missingColor regular x ∈ fiber := (mem_colorFiber parentColor _ _).mpr rfl
  rw [codegreeSum_eq_neighbor_excess old regular fiber x hx, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v hv
  let s := neighbors G v ∩ colorVertices old regular fiber
  have hx' : x ∈ s := Finset.mem_inter.mpr
    ⟨(mem_neighbors G _ _).mpr (G.adj_symm ((mem_neighbors G _ _).mp hv)),
     (mem_colorVertices old regular fiber x).mpr hx⟩
  have hEq : otherLeaves G (parentVertex old regular parentColor) v x = s.erase x := by
    ext y
    simp only [otherLeaves, Finset.mem_filter, Finset.mem_erase, s, Finset.mem_inter, mem_colorVertices, fiber, mem_colorFiber]
    exact ⟨fun ⟨ha,hb,hc⟩ => ⟨hb,ha,hc⟩, fun ⟨ha,hb,hc⟩ => ⟨hb,ha,hc⟩⟩
  rw [hEq, Finset.card_erase_of_mem hx']
  rfl

variable [Fintype A]

def normalizedPairMass (parentSize : A → ℝ) (v : V) : ℝ :=
  ∑ a : A, (orderedLeafPairs old regular (colorFiber parentColor a) v).card /
    ((D : ℝ) * parentSize a)

omit [Fintype A] in
private theorem pair_first_group {a : A} {v : V} {p : V × V}
    (hp : p ∈ orderedLeafPairs old regular (colorFiber parentColor a) v) :
    parentVertex old regular parentColor p.1 = a := by
  have h := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  exact (mem_colorFiber parentColor _ _).mp ((mem_colorVertices old regular _ _).mp (Finset.mem_inter.mp h).2)

theorem parentPairMass_eq_group_sum (active : A → Prop) (parentSize : A → ℝ) (v : V) :
    parentPairMass G D (parentVertex old regular parentColor) active parentSize v =
      ∑ a ∈ Finset.univ.filter active, (orderedLeafPairs old regular (colorFiber parentColor a) v).card /
        ((D : ℝ) * parentSize a) := by
  let blocks := (Finset.univ : Finset A).filter active
  let terms (a : A) := orderedLeafPairs old regular (colorFiber parentColor a) v
  have hPartition : splitPairs G (parentVertex old regular parentColor) active v = blocks.biUnion terms := by
    ext p
    constructor
    · intro h
      obtain ⟨listed,hne,hEq,hAct⟩ := Finset.mem_filter.mp h
      let a := parentVertex old regular parentColor p.1
      refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAct⟩,?_⟩
      apply Finset.mem_filter.mpr
      obtain ⟨hX,hY⟩ := Finset.mem_product.mp listed
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hX,
        (mem_colorVertices old regular _ _).mpr ((mem_colorFiber parentColor _ _).mpr rfl)⟩,
        Finset.mem_inter.mpr ⟨hY,(mem_colorVertices old regular _ _).mpr ((mem_colorFiber parentColor _ _).mpr hEq.symm)⟩⟩,hne⟩
    · intro h
      obtain ⟨a,hBlock,hin⟩ := Finset.mem_biUnion.mp h
      obtain ⟨both,hne⟩ := Finset.mem_filter.mp hin
      obtain ⟨hX,hY⟩ := Finset.mem_product.mp both
      have hv := pair_first_group old regular parentColor hin
      have hw : parentVertex old regular parentColor p.2 = a := (mem_colorFiber parentColor _ _).mp
        ((mem_colorVertices old regular _ _).mp (Finset.mem_inter.mp hY).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hX).1,(Finset.mem_inter.mp hY).1⟩,
        hne,hv.trans hw.symm,hv.symm ▸ (Finset.mem_filter.mp hBlock).2⟩
  have disj : (blocks : Set A).PairwiseDisjoint terms := by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hne ((pair_first_group old regular parentColor hp).symm.trans (pair_first_group old regular parentColor hq))
  unfold parentPairMass
  rw [hPartition, Finset.sum_biUnion disj]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ _ ∈ terms a, 1 / ((D : ℝ) * parentSize a) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [pair_first_group old regular parentColor hp]
    _ = _ := by simp [terms, Finset.sum_const, div_eq_mul_inv, nsmul_eq_mul]

def splitWeights (G : Graph V) (D : ℕ) (which : Bool) : V → V → ℝ :=
  if which then adjacencyWeight G else codegreeWeight G D

/-- The estimates for an actual palette split with the old normalized
group bounds at most two. -/
theorem exists_geometry_split_round (partner : Fin (D + 1) → Fin (D + 1)) (involutive : Function.Involutive partner)
    (after : Bool → Fin (D + 1) → ℝ) (unit : ∀ b c, 0 ≤ after b c ∧ after b c ≤ 1) (hD : 0 < D)
    (active : A → Prop) (parentSize : A → ℝ) (sideSize : A → Bool → ℝ)
    (s : ℝ) (sLarge : 400 ≤ s) (nonnegative : ∀ a, 0 ≤ parentSize a) (positive : ∀ a b, 0 < sideSize a b)
    (largeParent : ∀ a, active a → s ≤ parentSize a)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (hQ : ∀ x, active (parentVertex old regular parentColor x) →
      (codegreeSum old regular (colorFiber parentColor (parentVertex old regular parentColor x)) x : ℝ) ≤
        2 * (D : ℝ) * parentSize (parentVertex old regular parentColor x))
    (hNeighbors : ∀ x, active (parentVertex old regular parentColor x) →
      (neighborCount old regular (colorFiber parentColor (parentVertex old regular parentColor x)) x : ℝ) ≤
        2 * parentSize (parentVertex old regular parentColor x))
    (hPairs : ∀ v, normalizedPairMass old regular parentColor parentSize v ≤ 2) :
    ∃ bits : Coin (G := G) (D := D) → Bool,
      let parent := parentVertex old regular parentColor
      (∀ b r, active (parent r.1) →
        |linearStatistic old regular partner parent sideSize (splitWeights G D b) after r bits -
          linearPrior old regular partner parent sideSize after (splitWeights G D b) r| ≤
          DyadicLayers.unconditionedThreshold 10000 (100 / s)) ∧
      ∀ v, |pairStatistic old regular partner parent active sideSize after v bits -
        pairPrior old regular partner parent active sideSize after v| ≤
        DyadicLayers.unconditionedThreshold 10000 (100 / s) + 2 / s := by
  let parent := parentVertex old regular parentColor
  refine exists_joint_split_round old regular partner parent active parentSize sideSize hD involutive after unit s sLarge
    positive largeParent largeSide (splitWeights G D) ?_ ?_ ?_ ?_ ?_
  · intro b x y
    cases b
    · exact codegreeWeight_unit regular hD x y
    · exact adjacencyWeight_unit (G := G) x y
  · intro b x y
    cases b
    · exact codegreeWeight_symm (G := G) (D := D) x y
    · exact adjacencyWeight_symm (G := G) x y
  · intro b x ha
    cases b
    · change (∑ y ∈ sameParent G parent x, codegreeWeight G D x y) ≤ _
      rw [codegreeWeight_mass_eq old regular parentColor x]
      refine (div_le_iff₀ (show 0 < (D : ℝ) by exact_mod_cast hD)).mpr ((hQ x ha).trans_eq ?_)
      ring
    · change (∑ y ∈ sameParent G parent x, adjacencyWeight G x y) ≤ _
      rw [adjacencyWeight_mass_eq old regular parentColor x]
      exact hNeighbors x ha
  · intro x ha
    change (∑ v ∈ neighbors G x, ((otherLeaves G (parentVertex old regular parentColor) v x).card : ℝ)) ≤ _
    rw [otherLeaves_mass_eq old regular parentColor x]
    exact hQ x ha
  · intro v
    change parentPairMass G D (parentVertex old regular parentColor) active parentSize v ≤ _
    rw [parentPairMass_eq_group_sum old regular parentColor active parentSize v]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans (hPairs v)
    intro a _ _
    have h := nonnegative a
    positivity

end
end WeakTotalColoring.PaletteGroups
