import WeakTotalColoring.DenseBlocks
import WeakTotalColoringMathlib.BalancedMissingColors

namespace WeakTotalColoring.CoordinateKempeMixing

open MixingPotentials

noncomputable section
universe u v

variable {V : Type u} {I : Type v} [DecidableEq V] [DecidableEq I]

private abbrev Test (V : Type u) (I : Type v) := V ⊕ (I ⊕ I)

/-- The light exterior incidence weight of a vertex for a block. -/
def lightBoundaryWeight (G : Graph V) (block : List V) (light : Nat) (x : V) : Nat :=
  if x ∉ block ∧ G.degreeWithin block x < light then G.degreeWithin block x else 0

private def testList (G : Graph V) (indices : List I) : List (Test V I) :=
  G.vertices.map Sum.inl ++ (indices.map (fun i => Sum.inr (Sum.inl i)) ++
    indices.map (fun i => Sum.inr (Sum.inr i)))

private def testWeight (G : Graph V) (block : I → List V) (light : Nat) : Test V I → V → ℚ
  | .inl v => fun x => if G.Adj v x then 1 else 0
  | .inr (.inl i) => fun x => if x ∈ block i then 1 else 0
  | .inr (.inr i) => fun x => lightBoundaryWeight G (block i) light x

private def testMaximum (light : Nat) : Test V I → ℚ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr _) => ((max 1 light : Nat) : ℚ)

private def neigh (G : Graph V) (v : V) : List V := G.vertices.filter (G.adj v)

omit [DecidableEq V] [DecidableEq I] in
private theorem testList_nodup (G : Graph V) (indices : List I) (nd : indices.Nodup) :
    (testList G indices).Nodup := by
  have v : (G.vertices.map (Sum.inl : V → Test V I)).Nodup :=
    List.pairwise_map.mpr (G.vertices_nodup.imp (fun ne eq => ne (Sum.inl.inj eq)))
  have left : (indices.map (fun i => (Sum.inr (Sum.inl i) : Test V I))).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun ne eq => ne (Sum.inl.inj (Sum.inr.inj eq))))
  have right : (indices.map (fun i => (Sum.inr (Sum.inr i) : Test V I))).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun ne eq => ne (Sum.inr.inj (Sum.inr.inj eq))))
  unfold testList
  apply List.nodup_append.mpr
  refine ⟨v, List.nodup_append.mpr ⟨left, right, ?_⟩, ?_⟩
  · intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    cases eq
  · intro a ha b hb eq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with inside | outside
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp inside
      cases eq
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp outside
      cases eq

omit [DecidableEq V] [DecidableEq I] in
private theorem testMaximum_pos (light : Nat) (i : Test V I) : 0 < testMaximum light i := by
  rcases i with v | (i | i) <;> simp [testMaximum]

omit [DecidableEq I] in
private theorem testWeight_bounds (G : Graph V) (block : I → List V) (light : Nat) (i : Test V I) (x : V) :
    0 ≤ testWeight G block light i x ∧ testWeight G block light i x ≤ testMaximum light i := by
  rcases i with v | (i | i)
  · simp only [testWeight, testMaximum]
    split <;> norm_num
  · simp only [testWeight, testMaximum]
    split <;> norm_num
  · simp only [testWeight, testMaximum, lightBoundaryWeight]
    split
    · rename_i active
      refine ⟨by positivity, ?_⟩
      exact_mod_cast (Nat.le_trans active.2.le (Nat.le_max_right 1 light))
    · exact ⟨le_refl 0, by positivity⟩

private theorem lightWeight_get_neighbor (G : Graph V) (block : List V) (light : Nat) {x : V}
    (active : lightBoundaryWeight G block light x ≠ 0) :
    ∃ y ∈ block, G.Adj x y := by
  unfold lightBoundaryWeight at active
  split at active
  · exact List.countP_pos_iff.mp (Nat.pos_of_ne_zero active)
  · exact False.elim (active rfl)

private theorem indicator_nonzero {p : Prop} [Decidable p] : ((if p then (1 : ℚ) else 0) ≠ 0) ↔ p := by
  by_cases hp : p <;> simp [hp]

omit [DecidableEq I] in
private theorem scope_neighborhood_eq (G : Graph V) (block : I → List V) (light : Nat) (v : V) :
    weightScope (G := G) (testWeight G block light) (.inl v) = neigh G v := by
  apply List.filter_congr
  intro x _
  change decide ((if G.Adj v x then (1 : ℚ) else 0) ≠ 0) = G.adj v x
  cases hx : G.adj v x <;> simp [Graph.Adj, hx]

omit [DecidableEq V] in
private theorem flatMap_neigh_length (G : Graph V) {D : Nat} (regular : G.Regular D) (xs : List V) :
    (xs.flatMap (neigh G)).length = xs.length * D := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    have here : (neigh G x).length = D := regular x
    rw [here, Nat.add_comm]

omit [DecidableEq I] in
private theorem test_scope_le (G : Graph V) {D : Nat} (regular : G.Regular D) (positive : 0 < D)
    (block : I → List V) (blockSize : ∀ i, (block i).length ≤ 2 * D) (light : Nat) (i : Test V I) :
    (weightScope (G := G) (testWeight G block light) i).length ≤ 3 * D ^ 2 := by
  have dSq : D ≤ D ^ 2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (Nat.succ_le_of_lt positive)
  rcases i with v | (i | i)
  · rw [scope_neighborhood_eq]
    change G.degree v ≤ _
    rw [regular v]
    omega
  · have subset : weightScope (G := G) (testWeight G block light) (.inr (.inl i)) ⊆ block i := by
      intro x hx
      exact indicator_nonzero.mp (of_decide_eq_true (List.mem_filter.mp hx).2)
    have count : (weightScope (G := G) (testWeight G block light) (.inr (.inl i))).length ≤ (block i).length :=
      (List.filter_sublist.nodup G.vertices_nodup).length_le_of_subset subset
    exact count.trans ((blockSize i).trans (by omega))
  · have subset : weightScope (G := G) (testWeight G block light) (.inr (.inr i)) ⊆ (block i).flatMap (neigh G) := by
      intro x hx
      have nz : (lightBoundaryWeight G (block i) light x : ℚ) ≠ 0 := of_decide_eq_true (List.mem_filter.mp hx).2
      obtain ⟨y, hy, edge⟩ := lightWeight_get_neighbor G (block i) light (x := x) (fun he => nz (by simp [he]))
      exact List.mem_flatMap.mpr ⟨y, hy, List.mem_filter.mpr ⟨G.mem_vertices x, G.adj_symm edge⟩⟩
    have count := (List.filter_sublist.nodup G.vertices_nodup).length_le_of_subset subset
    rw [flatMap_neigh_length G regular] at count
    refine count.trans ((Nat.mul_le_mul_right D (blockSize i)).trans ?_)
    calc
      (2 * D) * D = 2 * D ^ 2 := by ring
      _ ≤ _ := by omega

omit [DecidableEq I] in
private theorem only_one_block (indices : List I) (nd : indices.Nodup) (block : I → List V)
    (disjoint : ∀ i j, i ≠ j → ∀ x ∈ block i, x ∉ block j) (x : V) :
    (indices.filter (fun i => decide (x ∈ block i))).length ≤ 1 := by
  let row := indices.filter fun i => decide (x ∈ block i)
  have n : row.Nodup := List.filter_sublist.nodup nd
  cases line : row with
  | nil => change row.length ≤ 1; simp [line]
  | cons i tail =>
    have mem : i ∈ row := by rw [line]; exact List.mem_cons_self
    have notOthers : tail = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      have diff : i ≠ j := by
        have ni : (i :: tail).Nodup := line ▸ n
        intro eq
        exact (List.nodup_cons.mp ni).1 (eq.symm ▸ hj)
      have memj : j ∈ row := by rw [line]; exact List.mem_cons_of_mem i hj
      exact disjoint i j diff x
        (of_decide_eq_true (List.mem_filter.mp mem).2) (of_decide_eq_true (List.mem_filter.mp memj).2)
    change row.length ≤ 1
    simp [line, notOthers]

omit [DecidableEq I] in
private theorem exterior_test_count_le (G : Graph V) {D : Nat} (regular : G.Regular D)
    (indices : List I) (nd : indices.Nodup) (block : I → List V)
    (disjoint : ∀ i j, i ≠ j → ∀ x ∈ block i, x ∉ block j) (light : Nat) (x : V) :
    (indices.filter (fun i => decide (lightBoundaryWeight G (block i) light x ≠ 0))).length ≤ D := by
  classical
  let row := indices.filter (fun i => decide (lightBoundaryWeight G (block i) light x ≠ 0))
  let select := fun i => if possible : ∃ y ∈ block i, G.Adj x y then Classical.choose possible else x
  have valid (i : I) (hi : i ∈ row) : select i ∈ block i ∧ G.Adj x (select i) := by
    have possible := lightWeight_get_neighbor G (block i) light (of_decide_eq_true (List.mem_filter.mp hi).2)
    dsimp [select]
    rw [dif_pos possible]
    exact Classical.choose_spec possible
  have injective : (row.map select).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun {i j} hi hj ne eq =>
      disjoint i j ne (select i) (valid i hi).1 (eq.symm ▸ (valid j hj).1))
      (List.filter_sublist.nodup nd))
  have subset : row.map select ⊆ neigh G x := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨G.mem_vertices _, (valid i hi).2⟩
  have bound := injective.length_le_of_subset subset
  rw [List.length_map] at bound
  exact bound.trans (le_of_eq (regular x))

omit [DecidableEq I] in
private theorem test_reuse_le (G : Graph V) {D : Nat} (regular : G.Regular D) (positive : 0 < D)
    (indices : List I) (nd : indices.Nodup) (block : I → List V)
    (disjoint : ∀ i j, i ≠ j → ∀ x ∈ block i, x ∉ block j) (light : Nat) (x : V) :
    ((testList G indices).filter (fun i => decide (testWeight G block light i x ≠ 0))).length ≤ 3 * D := by
  unfold testList
  simp only [List.filter_append, List.filter_map, List.length_append, List.length_map, Function.comp_def]
  have nei : G.vertices.filter (fun v => decide (testWeight G block light (.inl v) x ≠ 0)) = neigh G x := by
    unfold neigh
    apply List.filter_congr
    intro v _
    rw [show G.adj x v = G.adj v x from G.symm x v]
    change decide ((if G.Adj v x then (1 : ℚ) else 0) ≠ 0) = G.adj v x
    cases hx : G.adj v x <;> simp [Graph.Adj, hx]
  have blocks : indices.filter (fun i => decide (testWeight G block light (.inr (.inl i)) x ≠ 0)) =
      indices.filter (fun i => decide (x ∈ block i)) := by
    apply List.filter_congr
    intro i _
    change decide ((if x ∈ block i then (1 : ℚ) else 0) ≠ 0) = _
    by_cases hi : x ∈ block i <;> simp [hi]
  have lights : indices.filter (fun i => decide (testWeight G block light (.inr (.inr i)) x ≠ 0)) =
      indices.filter (fun i => decide (lightBoundaryWeight G (block i) light x ≠ 0)) := by
    apply List.filter_congr
    intro i _
    change decide ((lightBoundaryWeight G (block i) light x : ℚ) ≠ 0) = _
    simp
  rw [nei, blocks, lights, show (neigh G x).length = D from regular x]
  have blockCap := only_one_block indices nd block disjoint x
  have lightCap := exterior_test_count_le G regular indices nd block disjoint light x
  omega

private theorem indicatorSum {A : Type u} (xs : List A) (test : A → Bool) :
    (xs.map (fun x => if test x then (1 : ℚ) else 0)).sum = ((xs.filter test).length : ℚ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : test x <;> simp [h, ih, add_comm]

private theorem natSumCast {A : Type u} (xs : List A) (f : A → Nat) :
    (((xs.map f).sum : Nat) : ℚ) = (xs.map (fun x => (f x : ℚ))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sumFilter {A : Type u} (xs : List A) (test : A → Bool) (f : A → Nat) :
    ((xs.filter test).map f).sum = (xs.map (fun x => if test x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [h, ih]

private theorem sumNatMono {A : Type u} (xs : List A) (f g : A → Nat)
    (mono : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (mono x List.mem_cons_self) (ih (fun y hy => mono y (List.mem_cons_of_mem _ hy)))

private theorem lightWeightMass_le (G : Graph V) (block : List V) (nd : block.Nodup) (light : Nat) :
    weightMass G (fun x => (lightBoundaryWeight G block light x : ℚ)) ≤
      (G.boundarySize (fun x => decide (x ∈ block)) : ℚ) := by
  change (G.vertices.map (fun x => (lightBoundaryWeight G block light x : ℚ))).sum ≤ _
  rw [← natSumCast, G.boundary_eq_sum_exterior_degrees block nd, sumFilter]
  apply (Nat.cast_le : (_ : ℚ) ≤ _ ↔ _).mpr
  apply sumNatMono
  intro x _
  by_cases outside : x ∉ block <;> by_cases low : G.degreeWithin block x < light <;>
    simp [lightBoundaryWeight, outside, low]

variable {G : Graph V} {D : Nat}

/-- Missing-color multiplicity in a selected vertex set. -/
def missingCount (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
    (inside : V → Bool) (target : Fin (D + 1)) : Nat :=
  (G.vertices.filter (fun x => inside x && decide (old.missingColor regular x = target))).length

/-- The light exterior footprint at a given missing color. -/
def lightMissingFootprint (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
    (block : List V) (light : Nat) (target : Fin (D + 1)) : Nat :=
  (G.vertices.map (fun x => if old.missingColor regular x = target then lightBoundaryWeight G block light x else 0)).sum

omit [DecidableEq V] in
private theorem missingCount_eq_potential (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
    (inside : V → Bool) (target : Fin (D + 1)) :
    (missingCount old regular inside target : ℚ) =
      potential regular (fun x => if inside x then 1 else 0) (fun c => if c = target then 1 else 0) old := by
  unfold missingCount
  rw [← indicatorSum]
  change (G.vertices.map _).sum = (G.vertices.map _).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases hx : inside x <;> by_cases eq : old.missingColor regular x = target <;> simp [hx, eq]

private theorem lightMissingFootprint_eq_potential (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
    (block : List V) (light : Nat) (target : Fin (D + 1)) :
    (lightMissingFootprint old regular block light target : ℚ) =
      potential regular (fun x => (lightBoundaryWeight G block light x : ℚ))
        (fun c => if c = target then 1 else 0) old := by
  unfold lightMissingFootprint
  rw [natSumCast]
  change (G.vertices.map _).sum = (G.vertices.map _).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases eq : old.missingColor regular x = target <;> simp [eq]

/-- The concrete tests in Lemma 4.2. The incoming block size and edge
boundary caps can be supplied directly by a dense block decomposition. -/
theorem eventually_dense_block_missing_colors (ε : ℚ) (positive : 0 < ε) (small : ε ≤ 1) :
    ∃ cutoff : Nat, 2 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ {V : Type u} {I : Type v} [DecidableEq V] [DecidableEq I] {G : Graph V},
      ∀ (_old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
        (indices : List I) (block : I → List V) (light : Nat),
        indices.Nodup →
        (∀ i, (block i).Nodup) →
        (∀ i, (block i).length ≤ 2 * D) →
        (∀ i j, i ≠ j → ∀ x ∈ block i, x ∉ block j) →
      ∃ coloring : EdgeColoring G (Fin (D + 1)),
        let L := logarithmicReserve D
        let bound := 12000016 * L ^ (4 : Nat)
        (∀ v c, (missingCount coloring regular (G.adj v) c : ℚ) ≤ bound) ∧
        (∀ i ∈ indices, ∀ c, (missingCount coloring regular (fun x => decide (x ∈ block i)) c : ℚ) ≤ bound) ∧
        (∀ i ∈ indices, ∀ c, (lightMissingFootprint coloring regular (block i) light c : ℚ) ≤
          (1 + 1 / L) ^ (2 : Nat) * ((G.boundarySize (fun x => decide (x ∈ block i)) : ℚ) * uniformCoefficient D) +
            12000000 * ((max 1 light : Nat) : ℚ) * L ^ (4 : Nat)) ∧
        ∀ v, (equalMissingCount coloring regular v : ℚ) ≤ (2 + ε) * D := by
  obtain ⟨cutoff, two, eventuallyWorks⟩ := eventually_balanced_missing_colors.{u,max u v} 3 ε positive small
  refine ⟨cutoff, two, ?_⟩
  intro D large V I _ _ G old regular indices block light nd blockNodup blockSize disjoint
  have dPos : 0 < D := by omega
  obtain ⟨coloring, hWeighted, hPairs⟩ := eventuallyWorks D large old regular (testList G indices)
    (testWeight G block light) (testMaximum light) (testList_nodup G indices nd)
    (fun i _ => testMaximum_pos light i) (fun i _ => testWeight_bounds G block light i)
    (fun i _ => test_scope_le G regular dPos block blockSize light i)
    (test_reuse_le G regular dPos indices nd block disjoint light)
    (fun v => ⟨.inl v, List.mem_append_left _ (List.mem_map.mpr ⟨v, G.mem_vertices v, rfl⟩), rfl, rfl⟩)
  let L := logarithmicReserve D
  let F := (1 : ℚ) + 1 / L
  have L1 : 1 ≤ L := by
    change (1 : ℚ) ≤ ((D.log2 + 1 : Nat) : ℚ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have f0 : 0 ≤ F := by dsimp [F]; positivity
  have f₂ : F ≤ 2 := by
    have x := div_le_self (show (0 : ℚ) ≤ 1 by norm_num) L1
    dsimp [F]; linarith
  have fSquare : F ^ 2 ≤ 4 := by nlinarith [pow_le_pow_left₀ f0 f₂ 2]
  have L4 : (1 : ℚ) ≤ L ^ 4 := one_le_pow₀ L1
  have uniform0 : 0 ≤ uniformCoefficient D := by unfold uniformCoefficient; positivity
  have neighbor : (D : ℚ) * uniformCoefficient D ≤ 2 := uniform_neighbor_mass_le_two D
  have atMost (M : ℚ) (nonneg : 0 ≤ M) (upper : M ≤ 2 * D) :
      F ^ 2 * (M * uniformCoefficient D) + 12000000 * L ^ 4 ≤ 12000016 * L ^ 4 := by
    have hM := mul_le_mul_of_nonneg_right upper uniform0
    have mu : M * uniformCoefficient D ≤ 4 := by nlinarith [hM, neighbor]
    have main := mul_le_mul fSquare mu (mul_nonneg nonneg uniform0) (by norm_num)
    nlinarith only [main, L4]
  refine ⟨coloring, ?_, ?_, ?_, hPairs⟩
  · intro v c
    have h := hWeighted (.inl v) (List.mem_append_left _ (List.mem_map.mpr ⟨v, G.mem_vertices v, rfl⟩)) c
    rw [missingCount_eq_potential]
    change potential regular (fun x => if G.Adj v x then 1 else 0) _ coloring ≤ _
    simp only [testWeight, testMaximum, neighborhoodWeightMass regular, mul_one] at h
    exact h.trans (atMost (D : ℚ) (by positivity) (by linarith [Nat.cast_nonneg (α := ℚ) D]))
  · intro i hi c
    have h := hWeighted (.inr (.inl i)) (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩))) c
    rw [missingCount_eq_potential]
    simp only [decide_eq_true_eq]
    simp only [testWeight, testMaximum, mul_one] at h
    apply h.trans
    let s := G.vertices.filter (fun x => decide (x ∈ block i))
    have equal : weightMass G (fun x => if x ∈ block i then 1 else 0) = (s.length : ℚ) := by
      change (G.vertices.map (fun x => if x ∈ block i then (1 : ℚ) else 0)).sum = (s.length : ℚ)
      simpa only [decide_eq_true_eq] using indicatorSum G.vertices (fun x => decide (x ∈ block i))
    have size : s.length ≤ 2 * D :=
      Nat.le_trans ((List.filter_sublist.nodup G.vertices_nodup).length_le_of_subset
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)) (blockSize i)
    rw [equal]
    exact atMost _ (by positivity) (by exact_mod_cast size)
  · intro i hi c
    have h := hWeighted (.inr (.inr i)) (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))) c
    rw [lightMissingFootprint_eq_potential]
    simp only [testWeight, testMaximum] at h
    apply h.trans
    simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (lightWeightMass_le G (block i) (blockNodup i) light) uniform0)
        (sq_nonneg F)) (le_refl _)

end
end WeakTotalColoring.CoordinateKempeMixing
