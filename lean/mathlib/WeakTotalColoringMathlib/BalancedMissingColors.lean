import WeakTotalColoringMathlib.MixingScales

namespace WeakTotalColoring.CoordinateKempeMixing

open MixingPotentials BinaryCoordinateMixing

universe u v

noncomputable section

private abbrev L (D : Nat) := logarithmicReserve D
private abbrev F (D : Nat) := (1 : ℚ) + 1 / L D

private def productTests {A : Type u} {B : Type v} (tests : List A) (labels : List B) : List (A × B) :=
  tests.flatMap (fun i => labels.map (i, ·))

private theorem mem_productTests {A : Type u} {B : Type v} (tests : List A) (labels : List B) (i : A) (b : B) :
    (i, b) ∈ productTests tests labels ↔ i ∈ tests ∧ b ∈ labels := by
  simp [productTests]

private theorem productTests_filter_length {A : Type u} {B : Type v}
    (tests : List A) (labels : List B) (pred : A → Bool) :
    ((productTests tests labels).filter (fun i => pred i.1)).length =
      (tests.filter pred).length * labels.length := by
  induction tests with
  | nil => simp [productTests]
  | cons i tests ih =>
    have row : ((labels.map (i, ·)).filter (fun p => pred p.1)).length =
        if pred i then labels.length else 0 := by
      rw [List.filter_map, List.length_map]
      change (labels.filter (fun _ => pred i)).length = _
      cases pred i <;> simp
    change ((labels.map (i, ·) ++ productTests tests labels).filter _).length =
      ((i :: tests).filter pred).length * labels.length
    rw [List.filter_append, List.length_append, row, ih]
    cases h : pred i <;> simp [h, Nat.add_mul, Nat.add_comm]

private def paletteGroup (D g : Nat) : List (Fin (D + 1)) :=
  if listed : g ∈ binaryExponents (D + 1) then groupColors g listed else []

private theorem paletteGroup_nodup (D g : Nat) : (paletteGroup D g).Nodup := by
  unfold paletteGroup
  split
  · exact groupColors_nodup _ _
  · exact List.nodup_nil

private theorem groupLength_le (D : Nat) (Dpos : 0 < D) :
    (binaryExponents (D + 1)).length ≤ 2 * D :=
  Nat.le_trans (groups_length_le D) (Nat.mul_le_mul_left _ (reserve_le_degree D Dpos))

private theorem one_le_L (D : Nat) : (1 : ℚ) ≤ L D := by
  unfold L logarithmicReserve
  exact_mod_cast (show 1 ≤ D.log2 + 1 by omega)

private theorem factor_le_two (D : Nat) : F D ≤ 2 := by
  have h := div_le_self (show (0 : ℚ) ≤ 1 by norm_num) (one_le_L D)
  change 1 + 1 / L D ≤ 2
  linarith only [h]

theorem uniform_neighbor_mass_le_two (D : Nat) : (D : ℚ) * uniformCoefficient D ≤ 2 := by
  let q := ((D + 1 : Nat) : ℚ)
  have qpos : 0 < q := by dsimp [q]; positivity
  have dq : (D : ℚ) ≤ q := by dsimp [q]; push_cast; linarith
  have qone : 1 ≤ q := by
    change (1 : ℚ) ≤ ((D + 1 : Nat) : ℚ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le D)
  have leCube : q ≤ q ^ 3 := by
    simpa using pow_le_pow_right₀ qone (show (1 : Nat) ≤ 3 by decide)
  have first : (D : ℚ) * (1 / q) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_iff₀ qpos).mpr (by simpa using dq)
  have second : (D : ℚ) * (1 / q ^ 3) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_iff₀ (pow_pos qpos _)).mpr (by simpa using dq.trans leCube)
  change (D : ℚ) * (1 / q + 1 / q ^ 3) ≤ 2
  rw [mul_add]
  linarith only [first, second]

variable {V : Type u} {G : Graph V} [DecidableEq V] {Test : Type v} [DecidableEq Test]

/-- The two actual Kempe mixing stages for an arbitrary polynomially local
family of nonnegative weights containing the neighborhood indicator tests. -/
theorem eventually_balanced_missing_colors (A : Nat) (ε : ℚ) (hε : 0 < ε) (hεUpper : ε ≤ 1) :
    ∃ cutoff : Nat, 2 ≤ cutoff ∧ ∀ D ≥ cutoff,
    ∀ {V : Type u} {G : Graph V} [DecidableEq V] {Test : Type v} [DecidableEq Test],
    ∀ (_old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
      (tests : List Test) (weights : Test → V → ℚ) (wMax : Test → ℚ),
      tests.Nodup →
      (∀ i ∈ tests, 0 < wMax i) →
      (∀ i ∈ tests, ∀ x, 0 ≤ weights i x ∧ weights i x ≤ wMax i) →
      (∀ i ∈ tests, (weightScope (G := G) weights i).length ≤ A * D ^ 2) →
      (∀ x, (tests.filter (fun i => decide (weights i x ≠ 0))).length ≤ A * D) →
      (∀ v, ∃ i ∈ tests, weights i = (fun x => if G.Adj v x then 1 else 0) ∧ wMax i = 1) →
    ∃ coloring : EdgeColoring G (Fin (D + 1)),
      (∀ i ∈ tests, ∀ c : Fin (D + 1),
        potential regular (weights i) (fun color => if color = c then 1 else 0) coloring ≤
          F D ^ (2 : Nat) * (weightMass G (weights i) * uniformCoefficient D) +
            12000000 * wMax i * (L D) ^ (4 : Nat)) ∧
      ∀ v, (equalMissingCount coloring regular v : ℚ) ≤ (2 + ε) * D := by
  let A' := 2 * A
  let K₀ : ℚ := 12000008
  let reserve : Nat := 8 * (A' + 2) * (A' + 4) + 4
  have hHalf : 0 < ε / 2 := by positivity
  obtain ⟨cut₁, cut₁two, enoughInitial⟩ := eventually_initial_collision_bound.{u} 4000000 (ε / 2) (by norm_num) hHalf
  obtain ⟨cut₂, _, enoughCoordinate⟩ := eventually_coordinate_stage.{u,v} A' K₀ (ε / 2) (by norm_num [K₀]) hHalf
  refine ⟨max cut₁ (max cut₂ reserve), cut₁two.trans (Nat.le_max_left _ _), ?_⟩
  intro D large V G _ Test _ old regular tests weights wMax nd positive measurable sites reuse neighbors
  have enough₁ : cut₁ ≤ D := Nat.le_trans (Nat.le_max_left _ _) large
  have enough₂ : cut₂ ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) large
  have enoughReserve : reserve ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) large
  have largeD : 2 ≤ D := cut₁two.trans enough₁
  have Dpos : 0 < D := by omega
  let δ := mixingDelta D
  have δRange := mixingDelta_range D
  let s := A' * D ^ 2
  let groupTests := productTests tests (binaryExponents (D + 1))
  let oneTests := productTests tests (List.finRange (D + 1))
  let Y := fun (i : Test × Nat) => weights i.1
  let Z := fun (i : Test × Fin (D + 1)) => weights i.1
  let C := fun (i : Test × Nat) => paletteGroup D i.2
  have Dscope : ∀ i ∈ tests, (weightScope (G := G) weights i).length ≤ s :=
    fun i hi => (sites i hi).trans (Nat.mul_le_mul_right _ (by dsimp [A']; omega))
  have testProductScope {B : Type} (labels : List B) (i : Test × B) (listed : i ∈ productTests tests labels) :
      (weightScope (G := G) (fun g : Test × B => weights g.1) i).length ≤ s := by
    obtain ⟨test, b⟩ := i
    exact Dscope test ((mem_productTests tests labels test b).mp listed).1
  have testProductReuse {B : Type} (labels : List B) (len : labels.length ≤ 2 * D) (x : V) :
      ((productTests tests labels).filter (fun p => decide (weights p.1 x ≠ 0))).length ≤ s := by
    rw [productTests_filter_length tests labels (fun i => decide (weights i x ≠ 0))]
    calc
      _ ≤ (A * D) * (2 * D) := Nat.mul_le_mul (reuse x) len
      _ = _ := by dsimp [s, A']; ring
  have small : 4 * (1 / (D : ℚ) ^ (50 : Nat)) * (((s * (2 * s) : Nat) : ℚ) + 1) ≤ 1 := by
    have strong := coordinate_dependency_small A' D s s 0 enoughReserve (Nat.le_refl _) (Nat.le_refl _)
    let deg := max s (D + D * D) * (2 * (s + (D + D * D) * (activeGroups D 0).length))
    have hDeg : s * (2 * s) ≤ deg := Nat.mul_le_mul (Nat.le_max_left _ _)
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    exact (mul_le_mul_of_nonneg_left (add_le_add (show ((s * (2 * s) : Nat) : ℚ) ≤ (deg : ℚ)
      by exact_mod_cast hDeg) (le_refl (1 : ℚ))) (by positivity)).trans strong
  have ndGroup := flatMap_pairs_nodup tests (binaryExponents (D + 1)) nd (binaryExponents_nodup _)
  obtain ⟨middle, balanced⟩ := exists_balanced_weighted_groups regular old groupTests Y C
    (fun i => paletteGroup_nodup D i.2) (fun i => wMax i.1)
    (fun ⟨i,g⟩ hi => positive i ((mem_productTests tests _ i g).mp hi).1)
    (fun ⟨i,g⟩ hi => measurable i ((mem_productTests tests _ i g).mp hi).1)
    δ δRange.1 δRange.2 D largeD s s ndGroup
    (testProductScope _) (testProductReuse _ (groupLength_le D Dpos)) small
  have weightMass0 (i : Test) (hi : i ∈ tests) : 0 ≤ weightMass G (weights i) := by
    have identity : weightMass G (weights i) = potential regular (weights i) (fun _ => 1) old := by
      simp [weightMass, potential]
    rw [identity]
    exact potential_nonneg regular (weights i) _ old (fun x => (measurable i hi x).1) (by simp)
  have groupBound (i : Test) (hi : i ∈ tests) (g : Nat) (listed : g ∈ binaryExponents (D + 1)) :
      potential regular (weights i) (fun color => if color ∈ groupColors g listed then 1 else 0) middle ≤
        F D * (weightMass G (weights i) * (((2 ^ g : Nat) : ℚ) * uniformCoefficient D)) +
          4000000 * wMax i * (L D) ^ (4 : Nat) := by
    have h := balanced (i,g) ((mem_productTests tests _ i g).mpr ⟨hi, listed⟩)
    have bound := repeatedBound_polylog D (MixingSchedule.requiredRounds (D + 1))
      (Nat.le_trans (pairingRounds_le D) (Nat.mul_le_mul_right _ (by decide : 16 ≤ 20)))
      (weightMass G (weights i) * (((2 ^ g : Nat) : ℚ) * uniformCoefficient D)) (wMax i)
      (by have w := weightMass0 i hi; unfold uniformCoefficient; positivity) (positive i hi).le
    have labels : C (i,g) = groupColors g listed := by simp [C, paletteGroup, listed]
    have vector : groupIndicator C (i,g) =
        fun color => if color ∈ groupColors g listed then 1 else 0 := by
      funext color
      unfold groupIndicator
      rw [labels]
    rw [vector, labels, groupColors_length] at h
    exact h.trans bound
  have starting (i : Test) (hi : i ∈ tests) (c : Fin (D + 1)) :
      potential regular (weights i) (kernel 0 c) middle ≤
        F D * (weightMass G (weights i) * uniformCoefficient D) +
          4000000 * wMax i * (L D) ^ (4 : Nat) := by
    let m := ((2 ^ width c : Nat) : ℚ)
    let w := remainingWeight (width c)
    let err := 4000000 * wMax i * (L D) ^ (4 : Nat)
    have w0 := (remainingWeight_pos (width c)).le
    have hProduct : m * w = 1 := by rw [mul_comm]; exact remainingWeight_mul_pow_two _
    rw [initial_singleton_eq_group middle regular (weights i) c]
    calc
      _ ≤ (F D * (weightMass G (weights i) * (m * uniformCoefficient D)) + err) * w :=
        mul_le_mul_of_nonneg_right (groupBound i hi (width c) (width_mem c)) w0
      _ = F D * (weightMass G (weights i) * uniformCoefficient D) + err * w := by
        calc
          _ = F D * (weightMass G (weights i) * uniformCoefficient D) * (m * w) + err * w := by ring
          _ = _ := by rw [hProduct, mul_one]
      _ ≤ _ := by dsimp [err]; exact add_le_add (le_refl _) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (remainingWeight_le_one (width c))
          (show 0 ≤ 4000000 * wMax i * (L D) ^ (4 : Nat) from
            mul_nonneg (mul_nonneg (by norm_num) (positive i hi).le) (by positivity)))
  have affine (i : Test) (hi : i ∈ tests) (c : Fin (D + 1)) (j : Nat) (jBound : j ≤ coordinateRounds D) :
      repeatedBound (1 + δ) (weightedAllowance D δ (wMax i))
          (potential regular (weights i) (kernel 0 c) middle) j ≤
        F D ^ (2 : Nat) * (weightMass G (weights i) * uniformCoefficient D) +
          12000000 * wMax i * (L D) ^ (4 : Nat) := by
    have h := repeatedBound_polylog D j (jBound.trans ((coordinateRounds_le D).trans (by omega)))
      (potential regular (weights i) (kernel 0 c) middle) (wMax i)
      (potential_nonneg regular (weights i) _ middle (fun x => (measurable i hi x).1) (fun k => (kernel_unit 0 c k).1))
      (positive i hi).le
    have f0 : 0 ≤ F D := by dsimp [F]; have hL := one_le_L D; positivity
    have last := mul_le_mul_of_nonneg_left (starting i hi c) f0
    have herror : 0 ≤ 4000000 * wMax i * (L D) ^ (4 : Nat) := by
      have w := (positive i hi).le
      positivity
    have e := mul_le_mul_of_nonneg_right (factor_le_two D) herror
    exact h.trans (by nlinarith only [last, e])
  have initial : ∀ v, localPotential middle regular 0 v ≤ (1 + ε / 2) * D := by
    apply enoughInitial D enough₁ middle regular
    intro g listed v
    obtain ⟨i, hi, eqWeight, eqMax⟩ := neighbors v
    have h := groupBound i hi g listed
    rw [eqWeight, eqMax, neighborhoodWeightMass regular] at h
    rw [groupNeighborhoodSize_eq_potential middle regular g v listed]
    unfold groupDensity
    nlinarith only [h]
  let K := K₀ * (L D) ^ (4 : Nat)
  have singleton : ∀ v c, ∃ i ∈ oneTests,
      Z i = (fun x => if G.Adj v x then 1 else 0) ∧ i.2 = c ∧
      ∀ j ≤ coordinateRounds D, repeatedBound (1 + δ) (weightedAllowance D δ (wMax i.1))
        (potential regular (Z i) (kernel 0 i.2) middle) j ≤ K := by
    intro v c
    obtain ⟨i, hi, eqWeight, eqMax⟩ := neighbors v
    refine ⟨(i,c), (mem_productTests tests _ i c).mpr ⟨hi, List.mem_finRange c⟩, eqWeight, rfl, ?_⟩
    intro j hj
    have h := affine i hi c j hj
    rw [eqWeight, eqMax, neighborhoodWeightMass regular] at h
    change repeatedBound (1 + δ) (weightedAllowance D δ (wMax i))
      (potential regular (weights i) (kernel 0 c) middle) j ≤ K
    rw [eqWeight, eqMax]
    apply h.trans
    have f0 : 0 ≤ F D := by dsimp [F]; have hL := one_le_L D; positivity
    have power := pow_le_pow_left₀ f0 (factor_le_two D) 2
    have a0 : 0 ≤ (D : ℚ) * uniformCoefficient D := by unfold uniformCoefficient; positivity
    have leading := mul_le_mul power (uniform_neighbor_mass_le_two D) a0 (by norm_num)
    have reserve := one_le_pow₀ (one_le_L D) (n := 4)
    dsimp [K, K₀]
    nlinarith only [leading, reserve]
  have oneLen : (List.finRange (D + 1)).length ≤ 2 * D := by simp; omega
  have ndOne := flatMap_pairs_nodup tests (List.finRange (D + 1)) nd (List.nodup_finRange _)
  obtain ⟨coloring, finalWeights, finalPairs⟩ := enoughCoordinate D enough₂ middle regular oneTests Z Prod.snd ndOne
    (fun i => wMax i.1)
    (fun ⟨i,c⟩ hi => positive i ((mem_productTests tests _ i c).mp hi).1)
    (fun ⟨i,c⟩ hi => measurable i ((mem_productTests tests _ i c).mp hi).1)
    δ δRange.1 δRange.2 K ((1 + ε / 2) * D) (by dsimp [K, K₀]; positivity) (le_refl _)
    (by nlinarith only [mul_le_mul_of_nonneg_right hεUpper (show (0 : ℚ) ≤ D by positivity)]) initial
    (testProductScope _) (testProductReuse _ oneLen) singleton
  refine ⟨coloring, ?_, ?_⟩
  · intro i hi c
    exact (finalWeights (i,c) ((mem_productTests tests _ i c).mpr ⟨hi, List.mem_finRange c⟩)).trans
      (affine i hi c (coordinateRounds D) (Nat.le_refl _))
  · intro v
    have h := finalPairs v
    nlinarith only [h]

end
end WeakTotalColoring.CoordinateKempeMixing
