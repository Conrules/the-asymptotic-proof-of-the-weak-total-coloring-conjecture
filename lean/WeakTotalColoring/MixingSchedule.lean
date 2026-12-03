import WeakTotalColoring.PairingEnergy

namespace WeakTotalColoring.MixingSchedule

open ModularPairing

universe u

variable {Index : Type u} {q : Nat}

/-- Total squared energy of a finite family of palette vectors. -/
def familyEnergy (indices : List Index) (vectors : Index → Fin q → Rat) : Rat :=
  (indices.map (fun i => vectorEnergy (vectors i))).sum

def ZeroSums (indices : List Index) (vectors : Index → Fin q → Rat) : Prop :=
  ∀ i ∈ indices, vectorSum (vectors i) = 0

def averageFamily (shift : Fin q) (vectors : Index → Fin q → Rat) : Index → Fin q → Rat :=
  fun i => average shift (vectors i)

theorem averageFamily_zeroSums (indices : List Index) (vectors : Index → Fin q → Rat)
    (zeros : ZeroSums indices vectors) (shift : Fin q) : ZeroSums indices (averageFamily shift vectors) := by
  intro i hi
  exact (average_preserves_sum shift (vectors i)).trans (zeros i hi)

theorem expected_averageFamily_energy (positive : 0 < q) (indices : List Index)
    (vectors : Index → Fin q → Rat) (zeros : ZeroSums indices vectors) :
    (FiniteProbability.uniformFin q positive).expectation (fun shift => familyEnergy indices (averageFamily shift vectors)) =
      familyEnergy indices vectors / 2 := by
  let P := FiniteProbability.uniformFin q positive
  induction indices with
  | nil => simp [familyEnergy, Rat.div_def]
  | cons i indices ih =>
    have hi := zeros i List.mem_cons_self
    have ht := ih (fun j hj => zeros j (List.mem_cons_of_mem _ hj))
    change P.expectation (fun shift => vectorEnergy (average shift (vectors i)) +
      familyEnergy indices (averageFamily shift vectors)) = (vectorEnergy (vectors i) + familyEnergy indices vectors) / 2
    rw [P.expectation_add, expected_average_energy positive _ hi, ht]
    simp only [Rat.div_def, Rat.add_mul]

private theorem exists_le_on_nonempty_list {A : Type u} (items : List A) (f : A → Rat)
    (nonempty : items ≠ []) : ∃ x ∈ items, ∀ y ∈ items, f x ≤ f y := by
  induction items with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x, by simp, fun y hy => (List.mem_singleton.mp hy) ▸ Rat.le_refl⟩
    · obtain ⟨y, hy, hmin⟩ := ih empty
      rcases Rat.le_total (a := f x) (b := f y) with hxy | hyx
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with heq | hz
        · subst z
          exact Rat.le_refl
        · exact Rat.le_trans hxy (hmin z hz)
      · refine ⟨y, List.mem_cons_of_mem _ hy, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with heq | hz
        · subst z
          exact hyx
        · exact hmin z hz

/-- A single fixed shift halves the total energy of all columns, after summing their energies. -/
theorem exists_halving_shift (positive : 0 < q) (indices : List Index)
    (vectors : Index → Fin q → Rat) (zeros : ZeroSums indices vectors) :
    ∃ shift : Fin q, familyEnergy indices (averageFamily shift vectors) ≤ familyEnergy indices vectors / 2 := by
  let f := fun shift => familyEnergy indices (averageFamily shift vectors)
  have nonempty : List.finRange q ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    simp at hlen
    omega
  obtain ⟨shift, _, hmin⟩ := exists_le_on_nonempty_list (List.finRange q) f nonempty
  let P := FiniteProbability.uniformFin q positive
  have havg : P.expectation (fun _ => f shift) ≤ P.expectation f :=
    P.expectation_mono (fun s => hmin s (List.mem_finRange s))
  rw [P.expectation_const, expected_averageFamily_energy positive indices vectors zeros] at havg
  exact ⟨shift, havg⟩

def applySchedule (shifts : List (Fin q)) (vectors : Index → Fin q → Rat) : Index → Fin q → Rat :=
  match shifts with
  | [] => vectors
  | shift :: tail => applySchedule tail (averageFamily shift vectors)

theorem applySchedule_zeroSums (shifts : List (Fin q)) (indices : List Index)
    (vectors : Index → Fin q → Rat) (zeros : ZeroSums indices vectors) :
    ZeroSums indices (applySchedule shifts vectors) := by
  induction shifts generalizing vectors with
  | nil => exact zeros
  | cons s tail ih => exact ih _ (averageFamily_zeroSums indices vectors zeros s)

private theorem half_power_nonneg (T : Nat) : 0 ≤ ((1 : Rat) / 2) ^ T := by
  have hhalf : 0 ≤ (1 : Rat) / 2 := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
  induction T with
  | zero => rw [Rat.pow_zero]; decide
  | succ T ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hhalf

/-- Choose a deterministic list of `T` shifts for simultaneous energy contraction. -/
theorem exists_contracting_schedule (positive : 0 < q) (indices : List Index)
    (vectors : Index → Fin q → Rat) (zeros : ZeroSums indices vectors) (T : Nat) :
    ∃ shifts : List (Fin q), shifts.length = T ∧
      familyEnergy indices (applySchedule shifts vectors) ≤ ((1 : Rat) / 2) ^ T * familyEnergy indices vectors := by
  induction T generalizing vectors with
  | zero => exact ⟨[], rfl, by simp [applySchedule, Rat.one_mul]⟩
  | succ T ih =>
    obtain ⟨shift, hshift⟩ := exists_halving_shift positive indices vectors zeros
    obtain ⟨tail, hlen, htail⟩ := ih _ (averageFamily_zeroSums indices vectors zeros shift)
    refine ⟨shift :: tail, by simp [hlen], ?_⟩
    change familyEnergy indices (applySchedule tail (averageFamily shift vectors)) ≤
      ((1 : Rat) / 2) ^ (T + 1) * familyEnergy indices vectors
    apply Rat.le_trans htail
    calc
      _ ≤ ((1 : Rat) / 2) ^ T * (familyEnergy indices vectors / 2) :=
        Rat.mul_le_mul_of_nonneg_left hshift (half_power_nonneg T)
      _ = ((1 : Rat) / 2) ^ (T + 1) * familyEnergy indices vectors := by
        rw [Rat.pow_succ]
        grind [Rat.div_def]

private theorem sum_constants {A : Type u} (items : List A) (value : Rat) :
    (items.map (fun _ => value)).sum = (items.length : Rat) * value := by
  induction items with
  | nil => simp
  | cons a items ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, ih]
    grind

private theorem vectorSum_single_special {q : Nat} (column : Fin q) (diagonal offDiagonal : Rat) :
    vectorSum (fun row => if row = column then diagonal else offDiagonal) =
      diagonal + ((q : Rat) - 1) * offDiagonal := by
  let colors := List.finRange q
  let rest := colors.erase column
  let value := fun row : Fin q => if row = column then diagonal else offDiagonal
  have reorder : colors.Perm (column :: rest) := List.perm_cons_erase (List.mem_finRange column)
  have missing : column ∉ rest := (List.nodup_finRange q).not_mem_erase
  have hLen : (rest.length : Rat) = (q : Rat) - 1 := by
    have hn : rest.length = q - 1 := by
      simp only [rest, colors, List.length_erase_of_mem (List.mem_finRange column), List.length_finRange]
    have hsub := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_one_add_one_eq_of_pos column.pos)
    rw [Rat.natCast_add] at hsub
    rw [hn]
    grind
  change (colors.map value).sum = _
  rw [Mixing.sum_eq_of_perm (reorder.map value), List.map_cons, List.sum_cons]
  have hd : value column = diagonal := by simp [value]
  have hs : rest.map value = rest.map (fun _ => offDiagonal) := by
    apply List.map_congr_left
    intro row hr
    have hne : row ≠ column := fun heq => missing (heq ▸ hr)
    simp [value, hne]
  rw [hd, hs, sum_constants, hLen]

/-- The columns of the identity matrix after subtracting the uniform column. -/
def centeredIdentity (column row : Fin q) : Rat :=
  (if row = column then 1 else 0) - 1 / (q : Rat)

theorem centeredIdentity_zeroSum (column : Fin q) : vectorSum (centeredIdentity column) = 0 := by
  let center : Rat := 1 / (q : Rat)
  have values : centeredIdentity column = fun row => if row = column then 1 - center else -center := by
    funext row
    by_cases h : row = column <;> simp [centeredIdentity, h, center, Rat.sub_eq_add_neg, Rat.zero_add]
  rw [values, vectorSum_single_special]
  have reciprocal : center * (q : Rat) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr column.pos))
  grind

theorem centeredIdentity_column_energy (column : Fin q) :
    vectorEnergy (centeredIdentity column) = 1 - 1 / (q : Rat) := by
  let center : Rat := 1 / (q : Rat)
  have values : (fun row => centeredIdentity column row * centeredIdentity column row) =
      fun row => if row = column then (1 - center) * (1 - center) else center * center := by
    funext row
    by_cases h : row = column
    · simp [centeredIdentity, h, center]
    · simp only [centeredIdentity, h, if_false]
      change (0 - center) * (0 - center) = center * center
      grind
  rw [vectorEnergy, values, vectorSum_single_special]
  have reciprocal : center * (q : Rat) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr column.pos))
  change (1 - center) * (1 - center) + ((q : Rat) - 1) * (center * center) = 1 - center
  grind

/-- The centered identity has squared Frobenius norm `q - 1` for a nonempty palette. -/
theorem centeredIdentity_family_energy (positive : 0 < q) :
    familyEnergy (List.finRange q) centeredIdentity = (q : Rat) - 1 := by
  change ((List.finRange q).map (fun i => vectorEnergy (centeredIdentity i))).sum = _
  rw [show (fun i : Fin q => vectorEnergy (centeredIdentity i)) = (fun _ => 1 - 1 / (q : Rat)) from
    funext centeredIdentity_column_energy, sum_constants, List.length_finRange]
  have reciprocal := Rat.div_mul_cancel (a := (1 : Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr positive))
  grind

/-- A fixed `T`-round schedule mixes all centered identity columns at once. -/
theorem exists_centered_identity_schedule (positive : 0 < q) (T : Nat) :
    ∃ shifts : List (Fin q), shifts.length = T ∧
      familyEnergy (List.finRange q) (applySchedule shifts centeredIdentity) ≤
        ((1 : Rat) / 2) ^ T * ((q : Rat) - 1) := by
  have zeros : ZeroSums (List.finRange q) (@centeredIdentity q) := fun i _ => centeredIdentity_zeroSum i
  obtain ⟨shifts, length, energy⟩ := exists_contracting_schedule positive (List.finRange q) centeredIdentity zeros T
  exact ⟨shifts, length, by simpa only [centeredIdentity_family_energy positive] using energy⟩

private theorem applySchedule_sub_constant (shifts : List (Fin q))
    (vectors : Index → Fin q → Rat) (constant : Rat) :
    applySchedule shifts (fun i c => vectors i c - constant) =
      fun i c => applySchedule shifts vectors i c - constant := by
  induction shifts generalizing vectors with
  | nil => rfl
  | cons s tail ih =>
    have move : averageFamily s (fun i c => vectors i c - constant) =
        fun i c => averageFamily s vectors i c - constant := by
      funext i c
      simp only [averageFamily, average]
      grind [Rat.div_def]
    simp only [applySchedule]
    rw [move, ih]

/-- The entry of the averaging product at the specified column and row. -/
def transition (shifts : List (Fin q)) (column row : Fin q) : Rat :=
  applySchedule shifts (fun i c => if c = i then 1 else 0) column row

theorem centered_transition_eq (shifts : List (Fin q)) (column row : Fin q) :
    transition shifts column row - 1 / (q : Rat) = applySchedule shifts centeredIdentity column row := by
  exact (congrFun (congrFun (applySchedule_sub_constant shifts (fun i c => if c = i then 1 else 0)
    (1 / (q : Rat))) column) row).symm

private theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hx : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have n : 0 ≤ -x := Rat.le_neg_iff.mpr (by simpa using hx)
    have hn := Rat.mul_nonneg n n
    grind

private theorem nonneg_sum_map {A : Type u} (items : List A) (f : A → Rat) (h : ∀ x, 0 ≤ f x) :
    0 ≤ (items.map f).sum := by
  induction items with
  | nil => exact Rat.le_refl
  | cons a tail ih => exact Rat.add_nonneg (h a) ih

private theorem value_le_sum_map {A : Type u} (items : List A) (f : A → Rat) (h : ∀ x, 0 ≤ f x)
    {i : A} (mem : i ∈ items) : f i ≤ (items.map f).sum := by
  induction items with
  | nil => simp at mem
  | cons a tail ih =>
    change f i ≤ f a + (tail.map f).sum
    rcases List.mem_cons.mp mem with ei | ht
    · subst i
      have hsum : f a + 0 ≤ f a + (tail.map f).sum := Rat.add_le_add_left.mpr (nonneg_sum_map tail f h)
      simpa only [Rat.add_zero] using hsum
    · have hsum : 0 + (tail.map f).sum ≤ f a + (tail.map f).sum := Rat.add_le_add_right.mpr (h a)
      exact Rat.le_trans (ih ht) (by simpa only [Rat.zero_add] using hsum)

/-- The square of every individual entry is bounded by the full Frobenius energy. -/
theorem square_le_familyEnergy (indices : List Index) (vectors : Index → Fin q → Rat)
    {i : Index} (mem : i ∈ indices) (c : Fin q) : vectors i c * vectors i c ≤ familyEnergy indices vectors := by
  have hrow : vectors i c * vectors i c ≤ vectorEnergy (vectors i) :=
    value_le_sum_map (List.finRange q) (fun c => vectors i c * vectors i c) (fun _ => square_nonneg _) (List.mem_finRange c)
  have henergy : ∀ j, 0 ≤ vectorEnergy (vectors j) := fun j =>
    nonneg_sum_map (List.finRange q) (fun c => vectors j c * vectors j c) (fun _ => square_nonneg _)
  exact Rat.le_trans hrow (value_le_sum_map indices (fun j => vectorEnergy (vectors j)) henergy mem)

private theorem abs_le_of_square_le {a bound : Rat} (positive : 0 < bound)
    (quad : a * a ≤ bound * bound) : a.abs ≤ bound := by
  have absSquare : a.abs * a.abs = a * a := by
    by_cases nonneg : 0 ≤ a
    · rw [Rat.abs_of_nonneg nonneg]
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp nonneg))]
      grind
  apply Rat.not_lt.mp
  intro contra
  have lt : bound * bound < a.abs * bound := Rat.mul_lt_mul_of_pos_right contra positive
  have le : a.abs * bound ≤ a.abs * a.abs := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_of_lt contra) Rat.abs_nonneg
  exact (Rat.not_le.mpr lt) (Rat.le_trans le (by simpa only [absSquare] using quad))

private theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    simp only [← Nat.add_assoc, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem rat_mul_pow (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

private theorem rat_one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Rat.pow_succ, ih, Rat.mul_one]

private theorem energy_threshold_of_power (positive : 0 < q) (T : Nat) (rounds : q ^ 8 ≤ 2 ^ T) :
    ((1 : Rat) / 2) ^ T * ((q : Rat) - 1) ≤
      (1 / (q : Rat) ^ (3 : Nat)) * (1 / (q : Rat) ^ (3 : Nat)) := by
  let a : Rat := q
  let threshold : Rat := 1 / a ^ (3 : Nat)
  have aPositive : 0 < a := Rat.natCast_pos.mpr positive
  have aOne : 1 ≤ a := Rat.natCast_le_natCast.mpr positive
  have qPower : a ^ (8 : Nat) ≤ (2 : Rat) ^ T := by
    have two : ((2 : Nat) : Rat) = (2 : Rat) := rfl
    simpa only [a, Rat.natCast_pow, two] using Rat.natCast_le_natCast.mpr rounds
  have scaledHalf : ((1 : Rat) / 2) ^ T * (2 : Rat) ^ T = 1 := by
    rw [← rat_mul_pow, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), rat_one_pow]
  have scaledThreshold : threshold * (a ^ (3 : Nat)) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos aPositive))
  have sqShift : threshold * threshold * a ^ (8 : Nat) = a * a := by
    change threshold * threshold * a ^ ((3 + 3) + 2 : Nat) = a * a
    rw [rat_pow_add a (3 + 3) 2, rat_pow_add a 3 3]
    have sq : a ^ (2 : Nat) = a * a := by
      change a ^ ((0 + 1) + 1 : Nat) = a * a
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [sq]
    calc
      _ = (threshold * a ^ (3 : Nat)) * (threshold * a ^ (3 : Nat)) * (a * a) := by grind
      _ = _ := by simp only [scaledThreshold, Rat.one_mul]
  have aSubLe : a - 1 ≤ a := by
    apply Rat.sub_right_le_iff_le_add.mpr
    have h : a + 0 ≤ a + 1 := Rat.add_le_add_left.mpr (by decide : (0 : Rat) ≤ 1)
    simpa only [Rat.add_zero] using h
  have aLeSq : a ≤ a * a := by
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right aOne (Rat.le_of_lt aPositive)
  change ((1 : Rat) / 2) ^ T * (a - 1) ≤ threshold * threshold
  apply Rat.le_of_mul_le_mul_right (c := (2 : Rat) ^ T) _ (Rat.pow_pos (by decide : (0 : Rat) < 2))
  calc
    _ = (a - 1) * (((1 : Rat) / 2) ^ T * (2 : Rat) ^ T) := by grind
    _ = a - 1 := by rw [scaledHalf, Rat.mul_one]
    _ ≤ a * a := Rat.le_trans aSubLe aLeSq
    _ = threshold * threshold * a ^ (8 : Nat) := sqShift.symm
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_left qPower (square_nonneg threshold)

/-- If `2^T ≥ q^8`, one fixed schedule puts every transition entry within `q⁻³`
    of the uniform entry. -/
theorem exists_uniform_transition_schedule (positive : 0 < q) (T : Nat) (power : q ^ 8 ≤ 2 ^ T) :
    ∃ shifts : List (Fin q), shifts.length = T ∧
      ∀ column row, (transition shifts column row - 1 / (q : Rat)).abs ≤ 1 / (q : Rat) ^ (3 : Nat) := by
  obtain ⟨shifts, length, frobenius⟩ := exists_centered_identity_schedule positive T
  refine ⟨shifts, length, ?_⟩
  intro column row
  rw [centered_transition_eq]
  have qpowPos : 0 < (q : Rat) ^ (3 : Nat) := Rat.pow_pos (Rat.natCast_pos.mpr positive)
  have thresholdPos : 0 < 1 / (q : Rat) ^ (3 : Nat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr qpowPos
  apply abs_le_of_square_le thresholdPos
  exact Rat.le_trans (square_le_familyEnergy _ _ (List.mem_finRange column) row)
    (Rat.le_trans frobenius (energy_threshold_of_power positive T power))

/-- The least integer equivalent to rounding `8 log₂ q` upward for positive `q`. -/
def requiredRounds (q : Nat) : Nat := if q ≤ 1 then 0 else Nat.log2 (q ^ 8 - 1) + 1

theorem pow_le_requiredRounds (q : Nat) : q ^ 8 ≤ 2 ^ requiredRounds q := by
  by_cases short : q ≤ 1
  · have h : q ^ 8 ≤ 1 ^ 8 := Nat.pow_le_pow_left short 8
    rw [requiredRounds, if_pos short, Nat.pow_zero]
    exact h
  · have hb : 2 ^ 8 ≤ q ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have hp : q ^ 8 - 1 ≠ 0 := by
      have ht : 1 < 2 ^ 8 := by decide
      omega
    unfold requiredRounds
    rw [if_neg short]
    have hlt := (Nat.log2_lt hp).mp (Nat.lt_succ_self (Nat.log2 (q ^ 8 - 1)))
    omega

theorem requiredRounds_minimal (q T : Nat) (power : q ^ 8 ≤ 2 ^ T) : requiredRounds q ≤ T := by
  by_cases short : q ≤ 1
  · simp [requiredRounds, short]
  · have hb : 2 ^ 8 ≤ q ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have hp : q ^ 8 - 1 ≠ 0 := by
      have ht : 1 < 2 ^ 8 := by decide
      omega
    have hlt := (Nat.log2_lt hp).mpr (show q ^ 8 - 1 < 2 ^ T by omega)
    rw [requiredRounds, if_neg short]
    omega

theorem exists_requiredRounds_transition_schedule (positive : 0 < q) :
    ∃ shifts : List (Fin q), shifts.length = requiredRounds q ∧
      ∀ column row, (transition shifts column row - 1 / (q : Rat)).abs ≤ 1 / (q : Rat) ^ (3 : Nat) :=
  exists_uniform_transition_schedule positive (requiredRounds q) (pow_le_requiredRounds q)

end WeakTotalColoring.MixingSchedule
