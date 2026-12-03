import WeakTotalColoringMathlib.WithinGroupProcess

namespace WeakTotalColoring.OldColoringBasic

open scoped Classical BigOperators

noncomputable section

universe u v
variable {V : Type u} {T : Type v} {G : Graph V} {D : Nat} [DecidableEq V]

def terminalProfile (D : Nat) : Profile D where
  value c a := if a = c then 1 else 0
  range c a := by split <;> norm_num
  total a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ different; simp [Ne.symm different]
    · simp

def beforeSchedule (steps : List (Stage D)) (terminal : Profile D) : Profile D :=
  steps.foldr Stage.before terminal

/-- The column proofs for all suffix profiles along a prescribed
schedule, together with group preservation at each stage. -/
def scheduleGeometry (regular : G.Regular D) (group : Fin (D + 1) → T) (assign : V → T)
    (terminal : Profile D) : List (Stage D) → Prop
  | [] => True
  | s :: tail => (∀ c, group (s.pairing c) = group c) ∧
      s.Geometry (beforeSchedule tail terminal) regular group assign ∧ scheduleGeometry regular group assign terminal tail

theorem schedule_weightedError_nonneg (steps : List (Stage D)) : 0 ≤ (steps.map Stage.weightedError).sum := by
  induction steps with
  | nil => simp
  | cons s tail ih => exact add_nonneg s.weightedError_nonneg ih

/-- Choose successive actual Kempe rounds while keeping every currently
reachable weighted and occupancy test within its accumulated budget. -/
theorem execute_schedule (regular : G.Regular D) (group : Fin (D + 1) → T) (assign : V → T)
    (terminal : Profile D) (D₂ : Nat) (positive : 0 < D) (large : 2 ^ 50 ≤ D)
    (rate : (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ D / (2 * 10 ^ 18)) (small : (D₂ : ℝ) ≤ (D : ℝ) / 10 ^ 24)
    (codegree : ∀ x y : V, x ≠ y → G.codegree x y ≤ D₂)
    (steps : List (Stage D)) (geometry : scheduleGeometry regular group assign terminal steps)
    (current : State G D) (hCurrent : current.inGroups regular group assign) (w f a : ℝ)
    (bound : current.Bounds regular (beforeSchedule steps terminal) w f a)
    (wCap : w + (steps.map Stage.weightedError).sum ≤ 1.001 * D) :
    ∃ next : State G D, next.inGroups regular group assign ∧
      next.Bounds regular terminal (w + (steps.map Stage.weightedError).sum)
        (f - (steps.map (fun s => s.occupancyLoss D₂)).sum) (a + (steps.map Stage.absenceError).sum) := by
  induction steps generalizing current w f a with
  | nil => exact ⟨current, hCurrent, by simpa [beforeSchedule] using bound⟩
  | cons s tail ih =>
    obtain ⟨preserve, hStage, rest⟩ := geometry
    have earlier : w ≤ 1.001 * D :=
      (le_add_of_nonneg_right (schedule_weightedError_nonneg (s :: tail))).trans wCap
    obtain ⟨next, nextGroups, nextBound⟩ := s.advance (beforeSchedule tail terminal) regular group assign preserve D₂
      positive large rate small codegree hStage current hCurrent w f a bound earlier
    have later : (w + s.weightedError) + (tail.map Stage.weightedError).sum ≤ 1.001 * D := by
      simpa only [List.map_cons, List.sum_cons, ← add_assoc] using wCap
    obtain ⟨last, lastGroups, lastBound⟩ := ih rest next nextGroups (w + s.weightedError)
      (f - s.occupancyLoss D₂) (a + s.absenceError) nextBound later
    refine ⟨last, lastGroups, ?_⟩
    simpa only [List.map_cons, List.sum_cons, add_assoc, sub_sub] using lastBound

def fairWidths (steps : List (Stage D)) : List Nat := steps.filterMap Stage.widthIndex

theorem schedule_weightedError_eq (steps : List (Stage D)) :
    (steps.map Stage.weightedError).sum = ((fairWidths steps).map roundError).sum * D := by
  induction steps with
  | nil => simp [fairWidths]
  | cons s tail ih =>
    cases mode : s.widthIndex <;> simp [fairWidths, mode, Stage.weightedError, ih, add_mul]

theorem schedule_occupancyLoss_eq (steps : List (Stage D)) (D₂ : Nat) :
    (steps.map (fun s => s.occupancyLoss D₂)).sum =
      (steps.map Stage.weightedError).sum + (fairWidths steps).length * (D₂ : ℝ) := by
  induction steps with
  | nil => simp [fairWidths]
  | cons s tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases mode : s.widthIndex <;> simp [Stage.occupancyLoss, mode, fairWidths, add_mul] <;> ring

theorem schedule_absenceError_eq (steps : List (Stage D)) :
    (steps.map Stage.absenceError).sum = (fairWidths steps).length * KempeAbsence.tolerance D := by
  induction steps with
  | nil => simp [fairWidths]
  | cons s tail ih =>
    cases mode : s.widthIndex <;> simp [Stage.absenceError, mode, fairWidths, ih, add_mul, add_comm]

theorem schedule_weightedError_le (steps : List (Stage D))
    (inRange : ∀ j ∈ fairWidths steps, j < 160) (two : ∀ j, (fairWidths steps).count j ≤ 2) :
    (steps.map Stage.weightedError).sum ≤ (3 / 10 ^ 8 : ℝ) * D := by
  rw [schedule_weightedError_eq]
  exact mul_le_mul_of_nonneg_right (roundError_sum_list_le _ inRange two) (Nat.cast_nonneg _)

theorem fairWidths_length_le (steps : List (Stage D))
    (inRange : ∀ j ∈ fairWidths steps, j < 160) (two : ∀ j, (fairWidths steps).count j ≤ 2) :
    (fairWidths steps).length ≤ 320 := by
  let widths := fairWidths steps
  have sub : widths.toFinset ⊆ Finset.range 160 := fun j h => Finset.mem_range.mpr (inRange j (List.mem_toFinset.mp h))
  change widths.length ≤ 320
  rw [← List.sum_toFinset_count_eq_length]
  calc
    _ ≤ ∑ _ ∈ widths.toFinset, (2 : Nat) := Finset.sum_le_sum fun j _ => two j
    _ ≤ ∑ _ ∈ Finset.range 160, (2 : Nat) := Finset.sum_le_sum_of_subset_of_nonneg sub (by simp)
    _ = _ := by simp

theorem eventually_within_group_thresholds : ∃ D₀ : Nat, ∀ D ≥ D₀,
    0 < D ∧ 2 ^ 50 ≤ D ∧ 10000 * groupNeighborCap ≤ D ∧
      (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ (D : ℝ) / (2 * 10 ^ 18) := by
  obtain ⟨N, rate⟩ := eventually_absence_rate
  refine ⟨max N (max (2 ^ 50) (10000 * groupNeighborCap)), ?_⟩
  intro D hD
  have lower := (Nat.le_max_right N (max (2 ^ 50) (10000 * groupNeighborCap))).trans hD
  have hPow := (Nat.le_max_left (2 ^ 50) (10000 * groupNeighborCap)).trans lower
  have hGroup := (Nat.le_max_right (2 ^ 50) (10000 * groupNeighborCap)).trans lower
  exact ⟨lt_of_lt_of_le (by decide) hPow, hPow, hGroup, rate D ((Nat.le_max_left _ _).trans hD)⟩

open GraphFinsets MissingColorStats

/-- Starting with the three initial profile estimates, the schedule
produces the exact two missing-color bounds and the stated arc weights. -/
theorem execute_basic_coloring (regular : G.Regular D) (group : Fin (D + 1) → T) (assign : V → T)
    (D₂ : Nat) (positive : 0 < D) (large : 2 ^ 50 ≤ D) (largeGroup : 10000 * groupNeighborCap ≤ D)
    (rate : (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ D / (2 * 10 ^ 18)) (small : (D₂ : ℝ) ≤ (D : ℝ) / 10 ^ 24)
    (codegree : ∀ x y : V, x ≠ y → G.codegree x y ≤ D₂)
    (steps : List (Stage D)) (geometry : scheduleGeometry regular group assign (terminalProfile D) steps)
    (inRange : ∀ j ∈ fairWidths steps, j < 160) (two : ∀ j, (fairWidths steps).count j ≤ 2)
    (initial : State G D) (hInitial : initial.inGroups regular group assign)
    (initialBounds : initial.Bounds regular (beforeSchedule steps (terminalProfile D))
      ((1 + 1 / 100000 : ℝ) ^ 2 * D) (0.63210 * D) (0.607 * D))
    (initialNeighbors : ∀ x,
      ((neighbors G x).filter (fun y => assign y = assign x)).card ≤ groupNeighborCap) :
    ∃ last : State G D, last.inGroups regular group assign ∧
      ∀ x, let missing := last.missing regular
        (ReserveTargetTests.missingRow (G := G) missing x (missing x)).length ≤ groupNeighborCap ∧
        (∑ v ∈ neighbors G x,
          (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : Nat) : ℝ)) ≤ 1.001 * D ∧
        (1.01079 : ℚ) * D ≤ tailWeight G missing last.active x + centerWeight G missing last.active x ∧
        tailWeight G missing last.active x ≤ (0.99 : ℚ) * D := by
  have err := schedule_weightedError_le steps inRange two
  have few := fairWidths_length_le steps inRange two
  have D0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have wCap : (1 + 1 / 100000 : ℝ) ^ 2 * D + (steps.map Stage.weightedError).sum ≤ 1.001 * D := by
    norm_num at err ⊢
    linarith only [err, D0]
  obtain ⟨last, lastGroup, bound⟩ := execute_schedule regular group assign _ D₂ positive large rate small codegree
    steps geometry initial hInitial _ _ _ initialBounds wCap
  have fBound : (0.631 : ℝ) * D + groupNeighborCap ≤
      0.63210 * D - (steps.map (fun s => s.occupancyLoss D₂)).sum := by
    rw [schedule_occupancyLoss_eq]
    have size : 10000 * (groupNeighborCap : ℝ) ≤ D := by exact_mod_cast largeGroup
    have loss := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few : ((fairWidths steps).length : ℝ) ≤ 320)
      (Nat.cast_nonneg D₂)
    norm_num at err small loss ⊢
    linarith only [err, small, loss, size, D0]
  have aBound : (0.607 : ℝ) * D + (steps.map Stage.absenceError).sum ≤ 0.608 * D := by
    rw [schedule_absenceError_eq]
    have t0 : 0 ≤ KempeAbsence.tolerance D := by unfold KempeAbsence.tolerance; positivity
    have loss := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few : ((fairWidths steps).length : ℝ) ≤ 320) t0
    norm_num [KempeAbsence.tolerance] at loss ⊢
    linarith only [loss, D0]
  refine ⟨last, lastGroup, terminal_bounds regular (last.missing regular) group last.active last.neighbor ?_ ?_ ?_ ?_⟩
  · intro x
    have grp (y : V) : group (last.missing regular y) = assign y := lastGroup y
    simpa only [grp] using initialNeighbors x
  · intro x
    exact (bound.weighted x (last.missing regular x) (by simp [terminalProfile])).trans wCap
  · intro x
    exact fBound.trans (bound.occupancy x (last.missing regular x) (by simp [terminalProfile]))
  · intro x
    exact (bound.absence x).trans aBound

end

end WeakTotalColoring.OldColoringBasic
