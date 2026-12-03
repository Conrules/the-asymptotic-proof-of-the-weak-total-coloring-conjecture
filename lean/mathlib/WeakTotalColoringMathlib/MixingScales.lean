import WeakTotalColoringMathlib.CoordinateScales

namespace WeakTotalColoring.CoordinateKempeMixing

noncomputable section

private abbrev L (D : Nat) := MixingPotentials.logarithmicReserve D

/-- A single small relative allowance used in both mixing stages. -/
def mixingDelta (D : Nat) : ℚ := 1 / (100 * (L D) ^ (2 : Nat))

private theorem one_le_reserve (D : Nat) : (1 : ℚ) ≤ L D := by
  unfold L MixingPotentials.logarithmicReserve
  exact_mod_cast (show 1 ≤ D.log2 + 1 by omega)

theorem mixingDelta_range (D : Nat) : 0 < mixingDelta D ∧ mixingDelta D ≤ 1 := by
  have hL := one_le_reserve D
  have pow : (1 : ℚ) ≤ (L D) ^ (2 : Nat) := one_le_pow₀ hL
  have base : (1 : ℚ) ≤ 100 * (L D) ^ (2 : Nat) := by linarith
  unfold mixingDelta
  exact ⟨div_pos zero_lt_one (zero_lt_one.trans_le base), div_le_self zero_le_one base⟩

theorem pairingRounds_le (D : Nat) :
    MixingSchedule.requiredRounds (D + 1) ≤ 16 * (D.log2 + 1) := by
  let q := D + 1
  have power : q ^ 8 ≤ 2 ^ (8 * (q.log2 + 1)) := by
    have h : q ≤ 2 ^ (q.log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
    simpa only [← Nat.pow_mul, Nat.mul_comm 8] using Nat.pow_le_pow_left h 8
  have r := MixingSchedule.requiredRounds_minimal q (8 * (q.log2 + 1)) power
  have coord := coordinateRounds_le D
  change q.log2 ≤ D.log2 + 1 at coord
  exact Nat.le_trans r (by omega)

private theorem affine_iterate_le (factor error start : ℚ) (factorOne : 1 ≤ factor) (errorNonneg : 0 ≤ error)
    (iterations : Nat) :
    MixingPotentials.repeatedBound factor error start iterations ≤
      factor ^ iterations * (start + (iterations : ℚ) * error) := by
  induction iterations with
  | zero => simp [MixingPotentials.repeatedBound]
  | succ it ih =>
    have one : (1 : ℚ) ≤ factor ^ (it + 1) := one_le_pow₀ factorOne
    have afford := mul_le_mul_of_nonneg_right one errorNonneg
    have scaled := mul_le_mul_of_nonneg_left ih (zero_le_one.trans factorOne)
    have addBoth := add_le_add scaled afford
    simp only [one_mul] at addBoth
    change factor * MixingPotentials.repeatedBound factor error start it + error ≤ _
    rw [Nat.cast_succ, add_mul]
    calc
      _ ≤ factor * (factor ^ it * (start + (it : ℚ) * error)) + factor ^ (it + 1) * error := addBoth
      _ = _ := by rw [pow_succ]; ring

private theorem repeatedBound_relative_growth (D iterations : Nat)
    (count : iterations ≤ 20 * (D.log2 + 1)) :
    (1 + mixingDelta D) ^ iterations ≤ 1 + 1 / L D := by
  let l := (L D : ℝ)
  let δ := (mixingDelta D : ℝ)
  let x := (iterations : ℝ) * δ
  have hL : 1 ≤ l := by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (one_le_reserve D)
  have lp := zero_lt_one.trans_le hL
  have hδ : 0 < δ := Rat.cast_pos.mpr (mixingDelta_range D).1
  have hδspell : δ = 1 / (100 * l ^ 2) := by
    simp only [δ, l, mixingDelta, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  have hN : (iterations : ℝ) ≤ 20 * l := by
    have hCast : (iterations : ℝ) ≤ ((20 * (D.log2 + 1) : Nat) : ℝ) := by exact_mod_cast count
    simpa [l, L, MixingPotentials.logarithmicReserve] using hCast
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1 / (5 * l) := by
    change (iterations : ℝ) * δ ≤ _
    rw [hδspell]
    apply (le_div_iff₀ (by positivity : 0 < 5 * l)).mpr
    have hden : 0 < 100 * l ^ 2 := by positivity
    field_simp [hden.ne', lp.ne']
    linarith only [hN]
  have hHalf : x ≤ 1 / 2 := by
    apply hx.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hTaylor := RealFiniteProbability.exp_le_quadratic_of_abs_le
    (x := x) (a := 1 / 2) (by simpa [abs_of_nonneg hx0] using hHalf) (by norm_num)
  have smallPower : Real.exp x ≤ 1 + 1 / l := by
    have two : 2 * x ≤ 1 / l := by
      apply (le_div_iff₀ lp).mpr
      have scale := (le_div_iff₀ (show 0 < 5 * l by positivity)).mp hx
      nlinarith only [scale]
    norm_num at hTaylor
    have sq : x ^ 2 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left (show x ≤ 1 by linarith) hx0]
    linarith only [hTaylor, two, sq]
  have expScale : (1 + δ) ^ iterations ≤ Real.exp x := by
    have h : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    rw [show Real.exp x = (Real.exp δ) ^ iterations from Real.exp_nat_mul δ iterations]
    exact pow_le_pow_left₀ (by positivity) h _
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [δ, l, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow] using expScale.trans smallPower

/-- Across up to twenty logarithmically many rounds, the exact affine
moment bounds incur multiplicative loss at most `1 + 1/L` and additive
loss at most `4,000,000 wMax L^4`. -/
theorem repeatedBound_polylog (D iterations : Nat) (count : iterations ≤ 20 * (D.log2 + 1))
    (start wMax : ℚ) (startNonneg : 0 ≤ start) (wNonneg : 0 ≤ wMax) :
    MixingPotentials.repeatedBound (1 + mixingDelta D) (weightedAllowance D (mixingDelta D) wMax)
        start iterations ≤ (1 + 1 / L D) * start + 4000000 * wMax * (L D) ^ (4 : Nat) := by
  let l := L D
  let δ := mixingDelta D
  let err := weightedAllowance D δ wMax
  have hL : 1 ≤ l := one_le_reserve D
  have lp := zero_lt_one.trans_le hL
  have errEq : err = 100000 * wMax * l ^ 3 := by
    change 1000 * wMax * l / (1 / (100 * l ^ 2)) = _
    field_simp [lp.ne']
    ring
  have nonneg : 0 ≤ err := by rw [errEq]; positivity
  have step := affine_iterate_le (1 + δ) err start (by
    have h := (mixingDelta_range D).1.le
    change 1 ≤ 1 + mixingDelta D
    linarith) nonneg iterations
  have factor := repeatedBound_relative_growth D iterations count
  have hBound : (iterations : ℚ) ≤ 20 * l := by
    have cast : (iterations : ℚ) ≤ ((20 * (D.log2 + 1) : Nat) : ℚ) := by exact_mod_cast count
    simpa [l, L, MixingPotentials.logarithmicReserve] using cast
  have hFactor : 1 + 1 / l ≤ 2 := by
    linarith only [div_le_self (show (0 : ℚ) ≤ 1 by norm_num) hL]
  refine step.trans ?_
  calc
    _ ≤ (1 + 1 / l) * (start + (iterations : ℚ) * err) :=
      mul_le_mul_of_nonneg_right factor (by positivity)
    _ = (1 + 1 / l) * start + (1 + 1 / l) * ((iterations : ℚ) * err) := by ring
    _ ≤ (1 + 1 / l) * start + 2 * ((20 * l) * err) := by
      have t := mul_le_mul_of_nonneg_right hBound nonneg
      exact add_le_add (le_refl _) (mul_le_mul hFactor t (by positivity) (by norm_num))
    _ = _ := by rw [errEq]; ring

private theorem list_sum_le {A : Type} (xs : List A) (f g : A → ℚ)
    (each : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact add_le_add (each a List.mem_cons_self) (ih (fun x hx => each x (List.mem_cons_of_mem _ hx)))

/-- Bounding each neighborhood group by `a 2^g + b` controls the
initial collision score by a leading uniform term and a polylogarithmic remainder. -/
theorem initial_collision_le_of_affine_group_counts {V : Type*} {G : Graph V} {D : Nat}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (v : V)
    (a b : ℚ)
    (counts : ∀ g ∈ binaryExponents (D + 1), ∀ x,
      (groupNeighborhoodSize old regular g x : ℚ) ≤ a * ((2 ^ g : Nat) : ℚ) + b) :
    localPotential old regular 0 v ≤ a ^ 2 * ((D + 1 : Nat) : ℚ) +
      (2 * a * b + b ^ 2) * ((binaryExponents (D + 1)).length : ℚ) := by
  let groups := binaryExponents (D + 1)
  let m := fun g : Nat => ((2 ^ g : Nat) : ℚ)
  have term (g : Nat) : (a * m g + b) ^ 2 * BinaryCoordinateMixing.remainingWeight g ≤
      a ^ 2 * m g + (2 * a * b + b ^ 2) := by
    let w := BinaryCoordinateMixing.remainingWeight g
    have hOne : w * m g = 1 := BinaryCoordinateMixing.remainingWeight_mul_pow_two g
    have hW : w ≤ 1 := remainingWeight_le_one g
    calc
      _ = (a ^ 2 * m g) * (w * m g) + (2 * a * b) * (w * m g) + b ^ 2 * w := by ring
      _ ≤ _ := by
        rw [hOne, mul_one, mul_one]
        have hb := mul_le_mul_of_nonneg_left hW (sq_nonneg b)
        linarith only [hb]
  have expand : ∀ xs : List Nat, (xs.map (fun g => a ^ 2 * m g + (2 * a * b + b ^ 2))).sum =
      a ^ 2 * (((xs.map (fun g => 2 ^ g)).sum : Nat) : ℚ) + (2 * a * b + b ^ 2) * (xs.length : ℚ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons g xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_add, Nat.cast_succ, m]
      ring
  calc
    _ ≤ (groups.map (fun g => (a * m g + b) ^ 2 * BinaryCoordinateMixing.remainingWeight g)).sum := by
      simpa only [pow_two] using localPotential_initial_le old regular v (fun g => a * m g + b) counts
    _ ≤ (groups.map (fun g => a ^ 2 * m g + (2 * a * b + b ^ 2))).sum := list_sum_le _ _ _ (fun g _ => term g)
    _ = _ := by rw [expand, binaryExponents_sum_pow]

def uniformCoefficient (D : Nat) : ℚ := 1 / ((D + 1 : Nat) : ℚ) + 1 / ((D + 1 : Nat) : ℚ) ^ (3 : Nat)

def groupDensity (D : Nat) : ℚ := (1 + 1 / L D) * (D : ℚ) * uniformCoefficient D

private theorem leading_density_le (D : Nat) (positive : 0 < D) :
    groupDensity D ≤ 4 ∧ groupDensity D ^ 2 * ((D + 1 : Nat) : ℚ) ≤
      (1 + 15 / L D) * D := by
  let l := L D
  let q := ((D + 1 : Nat) : ℚ)
  let d := (D : ℚ)
  let x := 1 / l
  let f := 1 + x
  let a := groupDensity D
  have hL : 1 ≤ l := one_le_reserve D
  have lp := zero_lt_one.trans_le hL
  have qPos : 0 < q := by dsimp [q]; positivity
  have dq : d ≤ q := by dsimp [d, q]; push_cast; linarith
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have qOne : 1 ≤ q := by
    change (1 : ℚ) ≤ ((D + 1 : Nat) : ℚ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le D)
  have lq : l ≤ q := by
    have bound := Nat.le_trans (reserve_le_degree D positive) (Nat.le_succ D)
    change ((D.log2 + 1 : Nat) : ℚ) ≤ _
    dsimp [q]
    exact_mod_cast bound
  have hSmall : 1 / q ^ 2 ≤ x := by
    apply div_le_div_of_nonneg_left (by norm_num) lp
    exact lq.trans (by rw [pow_two]; nlinarith only [mul_le_mul_of_nonneg_left qOne qPos.le])
  have a0 : 0 ≤ a := by
    change 0 ≤ f * d * (1 / q + 1 / q ^ 3)
    dsimp [f, x]; positivity
  have hA : a ≤ f ^ 2 * (d / q) := by
    change f * d * (1 / q + 1 / q ^ 3) ≤ _
    calc
      _ = f * (d / q) * (1 + 1 / q ^ 2) := by field_simp [qPos.ne']
      _ ≤ f * (d / q) * f := mul_le_mul_of_nonneg_left (by dsimp [f]; linarith) (by dsimp [f, x]; positivity)
      _ = _ := by ring
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have xOne : x ≤ 1 := div_le_self zero_le_one hL
  have f0 : 0 ≤ f := by dsimp [f]; positivity
  have fTwo : f ≤ 2 := by dsimp [f]; linarith
  have ratio : d / q ≤ 1 := (div_le_iff₀ qPos).mpr (by simpa only [one_mul] using dq)
  have four : a ≤ 4 := by
    calc
      _ ≤ _ := hA
      _ ≤ (2 : ℚ) ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ f0 fTwo _) ratio (by positivity) (by positivity)
      _ = _ := by norm_num
  have fFourth : f ^ 4 ≤ 1 + 15 * x := by
    have x2 : x ^ 2 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_right xOne x0]
    have x3 : x ^ 3 ≤ x ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left xOne (sq_nonneg x)]
    have x4 : x ^ 4 ≤ x ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left xOne (pow_nonneg x0 3)]
    dsimp [f]
    nlinarith only [x2, x3, x4]
  refine ⟨four, ?_⟩
  calc
    a ^ 2 * q ≤ (f ^ 2 * (d / q)) ^ 2 * q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 hA _) qPos.le
    _ = f ^ 4 * (d ^ 2 / q) := by field_simp [qPos.ne']
    _ ≤ f ^ 4 * d := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg f0 _)
      apply (div_le_iff₀ qPos).mpr
      simpa only [pow_two] using mul_le_mul_of_nonneg_left dq d0
    _ ≤ (1 + 15 * x) * d := mul_le_mul_of_nonneg_right fFourth d0
    _ = _ := by dsimp [x, d]; ring

/-- The near-uniform first-stage group caps imply initial score at most
`(1+ε)D` after one degree-uniform cutoff. -/
theorem eventually_initial_collision_bound (B ε : ℚ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ cutoff : Nat, 2 ≤ cutoff ∧ ∀ D ≥ cutoff,
    ∀ {V : Type*} {G : Graph V} (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D),
      (∀ g ∈ binaryExponents (D + 1), ∀ x, (groupNeighborhoodSize old regular g x : ℚ) ≤
        groupDensity D * ((2 ^ g : Nat) : ℚ) + B * (L D) ^ (4 : Nat)) →
      ∀ v, localPotential old regular 0 v ≤ (1 + ε) * D := by
  let C : ℚ := 16 * B + 2 * B ^ 2
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have reserve0 : (0 : ℝ) ≤ (2 * C / ε : ℚ) := Rat.cast_nonneg.mpr (by positivity)
  obtain ⟨threshold, _, enough⟩ := eventually_log2_succ_pow_le_degree (2 * C / ε : ℚ) reserve0 9
  obtain ⟨N, enoughLog⟩ := exists_nat_gt (30 / (ε : ℝ))
  refine ⟨max 2 (max threshold (2 ^ N)), Nat.le_max_left _ _, ?_⟩
  intro D large V G old regular counts v
  have Dtwo : 2 ≤ D := (Nat.le_max_left _ _).trans large
  have pos : 0 < D := by omega
  let l := L D
  let d := (D : ℚ)
  let g := ((binaryExponents (D + 1)).length : ℚ)
  let a := groupDensity D
  let b := B * l ^ (4 : Nat)
  have lOne : 1 ≤ l := one_le_reserve D
  have lp := zero_lt_one.trans_le lOne
  have aBound := leading_density_le D pos
  have gBound : g ≤ 2 * l := by
    change ((binaryExponents (D + 1)).length : ℚ) ≤ 2 * ((D.log2 + 1 : Nat) : ℚ)
    exact_mod_cast groups_length_le D
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have g0 : 0 ≤ g := by dsimp [g]; positivity
  have noise : (2 * a * b + b ^ 2) * g ≤ C * l ^ 9 := by
    have linear (t : ℚ) (ht : 0 ≤ t) : t * l ^ 5 ≤ t * l ^ 9 := by
      apply mul_le_mul_of_nonneg_left _ ht
      exact pow_le_pow_right₀ lOne (by decide : 5 ≤ 9)
    calc
      _ ≤ (2 * 4 * b + b ^ 2) * g := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aBound.1 (by norm_num)) b0)
          (le_refl _)) g0
      _ ≤ (2 * 4 * b + b ^ 2) * (2 * l) := mul_le_mul_of_nonneg_left gBound (by positivity)
      _ = (16 * B) * l ^ 5 + (2 * B ^ 2) * l ^ 9 := by dsimp [b]; ring
      _ ≤ _ := by rw [show C * l ^ 9 = (16 * B) * l ^ 9 + (2 * B ^ 2) * l ^ 9 by dsimp [C]; ring]
                  exact add_le_add (linear (16 * B) (by positivity)) (le_refl _)
  have scale : (2 * C / ε) * l ^ 9 ≤ d := by
    have h := enough D (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) large)
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [l, d, L, MixingPotentials.logarithmicReserve] using h
  have noiseSmall : C * l ^ 9 ≤ ε / 2 * d := by
    have ht := mul_le_mul_of_nonneg_left scale (show 0 ≤ ε / 2 by positivity)
    have eq : ε / 2 * (2 * C / ε * l ^ 9) = C * l ^ 9 := by field_simp [hε.ne']
    rwa [eq] at ht
  have logScale : (30 : ℚ) / ε ≤ l := by
    have bound : 2 ^ N ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) large
    have larger := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr bound
    have lift : (N : ℝ) ≤ (D.log2 : ℝ) := by exact_mod_cast larger
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [l, L, MixingPotentials.logarithmicReserve] using enoughLog.le.trans (show (N : ℝ) ≤ (D.log2 : ℝ) + 1 by linarith)
  have relative : 15 / l ≤ ε / 2 := by
    apply (div_le_iff₀ lp).mpr
    have h := (div_le_iff₀ hε).mp logScale
    nlinarith only [h]
  have leading := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℚ)) relative)
    (show 0 ≤ d by dsimp [d]; positivity)
  have observed := initial_collision_le_of_affine_group_counts old regular v a b counts
  exact observed.trans ((add_le_add (aBound.2.trans leading) (noise.trans noiseSmall)).trans
    (le_of_eq (by dsimp [d]; ring)))

end
end WeakTotalColoring.CoordinateKempeMixing
