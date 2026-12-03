import WeakTotalColoringMathlib.CoordinateStage
import WeakTotalColoringMathlib.DegreeScales

namespace WeakTotalColoring.CoordinateKempeMixing

open BinaryCoordinateMixing

noncomputable section

private abbrev L (D : Nat) := MixingPotentials.logarithmicReserve D

theorem coordinateRounds_le (D : Nat) : coordinateRounds D ≤ D.log2 + 1 := by
  have high := Nat.lt_log2_self (n := D)
  have hp := Nat.two_pow_pos (D.log2 + 1)
  apply Nat.lt_succ_iff.mp
  apply (Nat.log2_lt (Nat.succ_ne_zero D)).mpr
  change D + 1 < 2 ^ ((D.log2 + 1) + 1)
  rw [Nat.pow_succ]
  omega

theorem groups_length_le (D : Nat) : (binaryExponents (D + 1)).length ≤ 2 * (D.log2 + 1) := by
  have h := binaryExponents_length_le (D + 1)
  have t := coordinateRounds_le D
  unfold coordinateRounds at t
  omega

theorem reserve_le_degree (D : Nat) (pos : 0 < D) : D.log2 + 1 ≤ D :=
  Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := D.log2))) (Nat.log2_self_le (Nat.ne_of_gt pos))

def coordinateDeviation (D : Nat) : ℚ := (D : ℚ) / (L D) ^ (3 : Nat)

def prefixClassCap (K : ℚ) (coordinate group : Nat) : Nat :=
  (K / remainingWeight (group - coordinate)).ceil.toNat

/-- A nearest integer upper bound on the eligible cardinality. -/
theorem prefixClassCap_bounds (K : ℚ) (hK : 0 ≤ K) (coordinate group : Nat) :
    K ≤ (prefixClassCap K coordinate group : ℚ) * remainingWeight (group - coordinate) ∧
    (prefixClassCap K coordinate group : ℚ) * remainingWeight (group - coordinate) ≤
      K + remainingWeight (group - coordinate) := by
  let w := remainingWeight (group - coordinate)
  let u := K / w
  have hw : 0 < w := remainingWeight_pos _
  have hu : 0 ≤ u := div_nonneg hK hw.le
  have hc : (0 : Int) ≤ u.ceil := by
    by_contra! no
    have less : (u.ceil : ℚ) < 0 := by exact_mod_cast no
    exact (not_lt_of_ge hu) ((show u ≤ (u.ceil : ℚ) from Rat.le_ceil).trans_lt less)
  have cast : (prefixClassCap K coordinate group : ℚ) = (u.ceil : ℚ) := by
    change (u.ceil.toNat : ℚ) = _
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hc]
  rw [cast]
  have low := mul_le_mul_of_nonneg_right (show u ≤ (u.ceil : ℚ) from Rat.le_ceil) hw.le
  have high := mul_le_mul_of_nonneg_right (show (u.ceil : ℚ) ≤ u + 1 from Rat.ceil_lt.le) hw.le
  have cancel : u * w = K := by dsimp [u]; exact div_mul_cancel₀ _ hw.ne'
  rw [cancel] at low
  rw [add_mul, cancel, one_mul] at high
  exact ⟨low, high⟩

private theorem scale_le (K : ℚ) (hK : 0 ≤ K) {coordinate group : Nat} (active : coordinate < group) :
    ((8 * prefixClassCap K coordinate group + 1 : Nat) : ℚ) *
      remainingWeight (group - (coordinate + 1)) ≤ 16 * K + 9 := by
  let w := remainingWeight (group - (coordinate + 1))
  have before : remainingWeight (group - coordinate) = w / 2 := by
    rw [show group - coordinate = group - (coordinate + 1) + 1 by omega, remainingWeight_succ]
  have upper := (prefixClassCap_bounds K hK coordinate group).2
  rw [before] at upper
  have wBound := remainingWeight_le_one (group - (coordinate + 1))
  push_cast
  change (8 * (prefixClassCap K coordinate group : ℚ) + 1) * w ≤ 16 * K + 9
  nlinarith only [upper, wBound]

private theorem reserve_cast (D : Nat) : (L D : ℝ) = (D.log2 : ℝ) + 1 := by
  simp [L, MixingPotentials.logarithmicReserve]

private theorem reserve_one (D : Nat) : (1 : ℚ) ≤ L D := by
  unfold L MixingPotentials.logarithmicReserve
  exact_mod_cast (show 1 ≤ D.log2 + 1 by omega)

theorem coordinateDeviation_pos {D : Nat} (Dpos : 0 < D) : 0 < coordinateDeviation D := by
  have hL : 0 < L D := zero_lt_one.trans_le (reserve_one D)
  unfold coordinateDeviation
  positivity

/-- Explicit polynomial dependency margin for the mixed coordinate tests. -/
theorem coordinate_dependency_small (A D sites incidences coordinate : Nat)
    (large : 8 * (A + 2) * (A + 4) + 4 ≤ D)
    (siteBound : sites ≤ A * D ^ 2) (reuseBound : incidences ≤ A * D ^ 2) :
    let deg := max sites (D + D * D) * (2 * (incidences + (D + D * D) * (activeGroups D coordinate).length))
    4 * (1 / (D : ℚ) ^ (50 : Nat)) * ((deg : ℚ) + 1) ≤ 1 := by
  let deg := max sites (D + D * D) * (2 * (incidences + (D + D * D) * (activeGroups D coordinate).length))
  have Dpos : 0 < D := by omega
  have oneD : 1 ≤ D := Nat.succ_le_of_lt Dpos
  have dSquare : D ≤ D * D := by simpa using Nat.mul_le_mul_left D oneD
  have hScope : D + D * D ≤ 2 * D ^ 2 := by rw [pow_two]; omega
  have hGroups : (activeGroups D coordinate).length ≤ 2 * D :=
    Nat.le_trans List.filter_sublist.length_le
      (Nat.le_trans (groups_length_le D) (Nat.mul_le_mul_left 2 (reserve_le_degree D Dpos)))
  have weightedScope : sites ≤ (A + 2) * D ^ 2 :=
    Nat.le_trans siteBound (Nat.mul_le_mul_right _ (by omega))
  have largest : max sites (D + D * D) ≤ (A + 2) * D ^ 2 := by
    apply max_le weightedScope
    exact Nat.le_trans hScope (Nat.mul_le_mul_right _ (by omega))
  have firstIncidence : incidences ≤ A * D ^ 3 :=
    Nat.le_trans reuseBound (Nat.mul_le_mul_left A (Nat.pow_le_pow_right Dpos (by decide : 2 ≤ 3)))
  have secondIncidence : (D + D * D) * (activeGroups D coordinate).length ≤ 4 * D ^ 3 := by
    calc
      _ ≤ (2 * D ^ 2) * (2 * D) := Nat.mul_le_mul hScope hGroups
      _ = _ := by ring
  have combined : incidences + (D + D * D) * (activeGroups D coordinate).length ≤ (A + 4) * D ^ 3 := by
    rw [Nat.add_mul A 4 (D ^ 3)]
    exact Nat.add_le_add firstIncidence secondIncidence
  have capped : deg ≤ 2 * (A + 2) * (A + 4) * D ^ 5 := by
    calc
      _ ≤ ((A + 2) * D ^ 2) * (2 * ((A + 4) * D ^ 3)) :=
        Nat.mul_le_mul largest (Nat.mul_le_mul_left 2 combined)
      _ = _ := by ring
  let C := 8 * (A + 2) * (A + 4) + 4
  have hPow : 1 ≤ D ^ 5 := Nat.succ_le_of_lt (Nat.pow_pos Dpos)
  have scale : 4 * (deg + 1) ≤ D ^ 50 := by
    calc
      _ ≤ 4 * (2 * (A + 2) * (A + 4) * D ^ 5 + 1) := Nat.mul_le_mul_left 4 (Nat.add_le_add_right capped 1)
      _ = 8 * (A + 2) * (A + 4) * D ^ 5 + 4 := by ring
      _ ≤ C * D ^ 5 := by
        dsimp [C]
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 4 hPow) _
      _ ≤ D * D ^ 5 := Nat.mul_le_mul_right _ large
      _ = D ^ 6 := by ring
      _ ≤ D ^ 50 := Nat.pow_le_pow_right Dpos (by decide)
  let den := (D : ℚ) ^ (50 : Nat)
  have denPos : 0 < den := by dsimp [den]; positivity
  change 4 * (1 / den) * ((deg : ℚ) + 1) ≤ 1
  rw [show 4 * (1 / den) * ((deg : ℚ) + 1) = (4 * ((deg : ℚ) + 1)) / den by ring]
  apply (div_le_iff₀ denPos).mpr
  rw [one_mul]
  dsimp only [den]
  exact_mod_cast scale

/-- For any fixed polylogarithmic cap and final error tolerance, one uniform
degree cutoff supplies all collision Bernstein rate certificates. -/
theorem eventually_coordinate_growth (C ε : ℚ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ cutoff : Nat, 2 ≤ cutoff ∧ ∀ D ≥ cutoff,
      ∀ (K initial : ℚ), 0 ≤ K → K ≤ C * (L D) ^ (4 : Nat) → initial ≤ 2 * (D : ℚ) →
      (coordinateRounds D : ℚ) * (((binaryExponents (D + 1)).length : ℚ) * coordinateDeviation D) ≤ ε * D ∧
      ∀ coordinate < coordinateRounds D, ∀ group ∈ activeGroups D coordinate,
        (50 * L D) *
          (4 * ((8 * prefixClassCap K coordinate group + 1 : Nat) : ℚ) *
            remainingWeight (group - (coordinate + 1)) *
            (collisionMeanBound D initial (coordinateDeviation D) + coordinateDeviation D)) ≤
          coordinateDeviation D ^ (2 : Nat) := by
  let C₀ : ℝ := 1200 * (16 * (C : ℝ) + 9)
  have hCReal : (0 : ℝ) ≤ (C : ℝ) := Rat.cast_nonneg.mpr hC
  have hεReal : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  obtain ⟨scaleCutoff, _, enough⟩ := eventually_log2_succ_pow_le_degree C₀ (by dsimp [C₀]; positivity) 11
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε : ℝ))
  refine ⟨max 2 (max scaleCutoff (2 ^ N)), Nat.le_max_left _ _, ?_⟩
  intro D large K initial hK hCap hInitial
  have dTwo : 2 ≤ D := Nat.le_trans (Nat.le_max_left _ _) large
  have dPos : 0 < D := by omega
  have hD : (0 : ℝ) < (D : ℝ) := by positivity
  let l := (L D : ℝ)
  let d := (D : ℝ)
  let r := (coordinateRounds D : ℝ)
  let g := ((binaryExponents (D + 1)).length : ℝ)
  let z := (coordinateDeviation D : ℝ)
  let err := r * (g * z)
  have hl : 1 ≤ l := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (reserve_one D)
  have lp := zero_lt_one.trans_le hl
  have lr : r ≤ l := by
    change (coordinateRounds D : ℝ) ≤ l
    rw [show l = ((D.log2 + 1 : Nat) : ℝ) by
      simp [l, L, MixingPotentials.logarithmicReserve]]
    exact_mod_cast coordinateRounds_le D
  have lg : g ≤ 2 * l := by
    change ((binaryExponents (D + 1)).length : ℝ) ≤ 2 * l
    rw [show l = ((D.log2 + 1 : Nat) : ℝ) by
      simp [l, L, MixingPotentials.logarithmicReserve]]
    exact_mod_cast groups_length_le D
  have hz : z = d / l ^ 3 := by
    simp [z, d, l, coordinateDeviation, Rat.cast_div, Rat.cast_pow]
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hErr : err ≤ 2 * d / l := by
    calc
      _ ≤ l * ((2 * l) * z) := mul_le_mul lr (mul_le_mul_of_nonneg_right lg hz0)
        (by positivity) (by positivity)
      _ = _ := by rw [hz]; field_simp [lp.ne']
  have hLog : (2 : ℝ) / (ε : ℝ) ≤ l := by
    have t : 2 ^ N ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) large
    have u := (Nat.le_log2 (Nat.ne_of_gt dPos)).mpr t
    have lift : (N : ℝ) ≤ (D.log2 : ℝ) := by exact_mod_cast u
    exact hN.le.trans (lift.trans (by dsimp [l]; rw [reserve_cast]; linarith))
  have errorBudget : err ≤ (ε : ℝ) * d := by
    apply hErr.trans
    apply (div_le_iff₀ lp).mpr
    have h := (div_le_iff₀ hεReal).mp hLog
    nlinarith only [mul_le_mul_of_nonneg_right h hD.le]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [err, r, g, z, d, Rat.cast_mul, Rat.cast_natCast] using errorBudget
  · intro coordinate before group listed
    have active := activeGroups_lt listed
    let s := ((8 * prefixClassCap K coordinate group + 1 : Nat) : ℝ) *
      (remainingWeight (group - (coordinate + 1)) : ℝ)
    let M := (collisionMeanBound D initial (coordinateDeviation D) : ℝ)
    have hs0 : 0 ≤ s := by
      exact mul_nonneg (Nat.cast_nonneg _)
        (Rat.cast_nonneg.mpr (remainingWeight_pos (group - (coordinate + 1))).le)
    have hs : s ≤ (16 * (C : ℝ) + 9) * l ^ 4 := by
      have base := (Rat.cast_le (K := ℝ)).mpr (scale_le K hK active)
      have hcap := (Rat.cast_le (K := ℝ)).mpr hCap
      have minPow : 1 ≤ l ^ 4 := one_le_pow₀ hl
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat, Rat.cast_pow] at base hcap
      dsimp only [s, l]
      nlinarith only [base, hcap, minPow]
    have hM : M + z ≤ 6 * d := by
      have start := (Rat.cast_le (K := ℝ)).mpr hInitial
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at start
      have hzD : z ≤ d := by
        rw [hz]
        exact div_le_self hD.le (one_le_pow₀ hl)
      have hErrD := hErr.trans (div_le_self (show 0 ≤ 2 * d by positivity) hl)
      have hMexpand : M = (initial : ℝ) + d + err := by
        simp [M, collisionMeanBound, d, err, z, g, r]
      rw [hMexpand]
      linarith only [start, hzD, hErrD]
    have growthSize := enough D (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) large)
    rw [← reserve_cast] at growthSize
    have budget : C₀ * l ^ 11 ≤ d := growthSize
    have hgrowth : (50 * l) * (4 * s * (M + z)) ≤ z ^ 2 := by
      calc
        _ ≤ (50 * l) * (4 * s * (6 * d)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
        _ ≤ (50 * l) * (4 * ((16 * (C : ℝ) + 9) * l ^ 4) * (6 * d)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity))
            (by positivity)
        _ = C₀ * l ^ 5 * d := by dsimp [C₀]; ring
        _ ≤ z ^ 2 := by
          rw [hz, div_pow, ← pow_mul]
          apply (le_div_iff₀ (pow_pos lp _)).mpr
          calc
            _ = C₀ * l ^ 11 * d := by ring
            _ ≤ d ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right budget hD.le
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [l, s, M, z, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_pow, mul_assoc] using hgrowth

universe u v

/-- Degree-uniform assembly of the coordinate stage. Singleton caps are the
affine bounds coming from the incoming group tests. -/
theorem eventually_coordinate_stage (A : Nat) (C ε : ℚ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ cutoff : Nat, 2 ≤ cutoff ∧ ∀ D ≥ cutoff,
    ∀ {V : Type u} [DecidableEq V] {G : Graph V},
    ∀ {Test : Type v} [DecidableEq Test],
    ∀ (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
      (tests : List Test) (weights : Test → V → ℚ) (targets : Test → Fin (D + 1)), tests.Nodup →
    ∀ (wMax : Test → ℚ), (∀ i ∈ tests, 0 < wMax i) →
      (∀ i ∈ tests, ∀ x, 0 ≤ weights i x ∧ weights i x ≤ wMax i) →
    ∀ (δ : ℚ), 0 < δ → δ ≤ 1 →
    ∀ (K initialCollision : ℚ), 0 ≤ K → K ≤ C * (L D) ^ (4 : Nat) →
      initialCollision ≤ 2 * (D : ℚ) → (∀ v, localPotential old regular 0 v ≤ initialCollision) →
      (∀ i ∈ tests, (weightScope (G := G) weights i).length ≤ A * D ^ 2) →
      (∀ x, (tests.filter (fun i => decide (weights i x ≠ 0))).length ≤ A * D ^ 2) →
      (∀ v c, ∃ i ∈ tests,
        weights i = (fun x => if G.Adj v x then 1 else 0) ∧ targets i = c ∧
        ∀ j ≤ coordinateRounds D, MixingPotentials.repeatedBound (1 + δ) (weightedAllowance D δ (wMax i))
          (MixingPotentials.potential regular (weights i) (kernel 0 (targets i)) old) j ≤ K) →
    ∃ coloring : EdgeColoring G (Fin (D + 1)),
      (∀ i ∈ tests, MixingPotentials.potential regular (weights i)
          (fun color => if color = targets i then 1 else 0) coloring ≤
        MixingPotentials.repeatedBound (1 + δ) (weightedAllowance D δ (wMax i))
          (MixingPotentials.potential regular (weights i) (kernel 0 (targets i)) old) (coordinateRounds D)) ∧
      ∀ v, (equalMissingCount coloring regular v : ℚ) ≤ initialCollision + (1 + ε) * D := by
  obtain ⟨threshold, thresholdTwo, enough⟩ := eventually_coordinate_growth C ε hC hε
  let degreeThreshold := 8 * (A + 2) * (A + 4) + 4
  refine ⟨max threshold degreeThreshold, thresholdTwo.trans (Nat.le_max_left _ _), ?_⟩
  intro D large V decV G Test decTest old regular tests weights targets nd
    wMax wPositive wBound δ hδ hδUpper K initialCollision hK hCap initialLe initial sites reuse singleton
  have degreeLarge : degreeThreshold ≤ D := Nat.le_trans (Nat.le_max_right _ _) large
  have hlarge : threshold ≤ D := Nat.le_trans (Nat.le_max_left _ _) large
  have dTwo : 2 ≤ D := thresholdTwo.trans hlarge
  have devPositive := coordinateDeviation_pos (D := D) (by omega)
  obtain ⟨budget, growth⟩ := enough D hlarge K initialCollision hK hCap initialLe
  obtain ⟨history, good⟩ := exists_coordinate_history old regular dTwo tests weights targets nd
    wMax wPositive wBound δ hδ hδUpper K initialCollision (coordinateDeviation D) devPositive initial singleton
    (A * D ^ 2) (A * D ^ 2) sites reuse
    (fun coordinate _ => coordinate_dependency_small A D _ _ coordinate degreeLarge (Nat.le_refl _) (Nat.le_refl _))
    (prefixClassCap K)
    (fun j _ group _ => (prefixClassCap_bounds K hK j group).1) growth
  let coloring := coloringAfter old history (coordinateRounds D)
  refine ⟨coloring, ?_, ?_⟩
  · intro i hi
    have h := weightedPotential_of_good_history old regular tests weights targets (1 + δ)
      (fun i => weightedAllowance D δ (wMax i)) (coordinateDeviation D) history (coordinateRounds D) good
      (by positivity) i hi
    have terminal : kernel (coordinateRounds D) (targets i) =
        fun color => if color = targets i then 1 else 0 := by
      funext color
      rw [kernel_eq_equality (coordinateRounds D) (targets i) color (Nat.le_refl _)]
      by_cases same : color = targets i
      · simp [same]
      · simp [same, Ne.symm same]
    rw [terminal] at h
    exact h
  · intro v
    have final := localPotential_of_good_history old regular tests weights targets (1 + δ)
      (fun i => weightedAllowance D δ (wMax i)) (coordinateDeviation D) history (coordinateRounds D) good
      devPositive.le v
    rw [localPotential_eq_equalMissingCount (coloringAfter old history (coordinateRounds D)) regular
      (coordinateRounds D) v (Nat.le_refl _), regular v] at final
    have all := final.trans (add_le_add (add_le_add (initial v) (le_refl (D : ℚ))) budget)
    linarith only [all]

end
end WeakTotalColoring.CoordinateKempeMixing
