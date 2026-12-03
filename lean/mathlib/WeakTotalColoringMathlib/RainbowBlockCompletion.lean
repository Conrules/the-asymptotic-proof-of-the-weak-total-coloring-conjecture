import WeakTotalColoring.RainbowCutExterior
import WeakTotalColoringMathlib.RainbowCutLayouts
import WeakTotalColoringMathlib.RainbowCutMPS

namespace WeakTotalColoring.Rainbow.CutSampling

universe u v w a e
variable {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {Exterior : Type e} {G : Graph V}
variable [DecidableEq V] {old : EdgeColoring G C} {M : Matrix Row Color V}
variable (P : HeadPresentation old M) (shape : Shape Row Color)

/-- The concrete block cut uses the existing vertices and current
palette, with exactly the preassigned vertex bits held fixed. -/
theorem exists_prescribed_balanced_cut (fixed : V → Option Bool)
    (heads : List V) (loss headCap length : Nat)
    (balanced : shape.rows.length = shape.colors.length)
    (rows : shape.rows.length ≤ length) (positive : 0 < length)
    (cover : ∀ r c h, M.Cell r c h → h ∈ heads)
    (rowCoverage : ∀ r, shape.colors.length ≤ Matrix.rowDegree shape M r + loss)
    (columnCoverage : ∀ c, shape.rows.length ≤ Matrix.columnDegree shape M c + loss)
    (headBound : ∀ h, Matrix.headMultiplicity shape M h ≤ headCap)
    (z : ℝ) (hz : 0 < z)
    (total : ((tests shape heads).length : ℝ) * (2 * rate length z) < 1) :
    ∃ (vertexBit : V → Bool) (colorBit : Color → Bool),
      (∀ v b, fixed v = some b → vertexBit v = b) ∧
      ∀ b, BalancedSide P shape vertexBit colorBit b
        (z + 3 * (G.vertices.countP (fun v => (fixed v).isSome) : ℝ)) loss headCap := by
  let layout := Layout.fromShape G shape
  let preset := Layout.prescribe G shape fixed
  obtain ⟨bits, good⟩ := exists_tested_cut P layout shape preset heads loss headCap length balanced rows positive
    (Layout.prescribe_color G shape fixed) cover rowCoverage columnCoverage headBound z hz total
  obtain ⟨colorBit, side⟩ := good.balance P layout shape balanced
  refine ⟨fun v => bits (layout.vertex v), colorBit, ?_, ?_⟩
  · intro v b fixedBit
    exact good.agrees _ b ((Layout.prescribe_vertex G shape fixed v).trans fixedBit)
  · simpa [preset, Layout.pinnedCount_eq_vertices] using side

private theorem matchingCount_mono {p : Rat} (hp : p ≤ 1) {N N' : Nat} (larger : N ≤ N') :
    matchingCount p N ≤ matchingCount p N' := by
  apply Int.toNat_le_toNat
  apply Rat.floor_monotone
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast larger) (mul_nonneg (sub_nonneg.mpr hp) (by norm_num))

theorem le_matchingCount {p : Rat} {N count : Nat}
    (bound : (count : Rat) ≤ (1 - p) * (1 / 2) * (N : Rat)) :
    count ≤ matchingCount p N := by
  have h : (count : Int) ≤ (((1 - p) * (1 / 2) * (N : Rat)).floor) :=
    Rat.le_floor_iff.mpr (by simpa using bound)
  exact Int.toNat_le_toNat h

private theorem restrict_count {R : Type w} {L : Type v} {H : Type u} {T : Matrix R L H} {small large : Nat}
    (family : T.HasDisjointRainbowMatchings large) (le : small ≤ large) :
    T.HasDisjointRainbowMatchings small := by
  obtain ⟨f, disjoint⟩ := family
  exact ⟨fun i => f (Fin.castLE le i), fun i j ne r =>
    disjoint (Fin.castLE le i) (Fin.castLE le j)
      (fun eq => ne (Fin.ext (congrArg (fun k : Fin large => k.val) eq))) r⟩

variable [DecidableEq Color]

/-- Every partial assignment whose exterior footprint respects the
budgets leaves a uniformly sized family of block choices. The choices
are disjoint row-color cells, and each retains its cut-crossing head. -/
theorem assignments_after_exterior {vertexBit : V → Bool} {colorBit : Color → Bool}
    {delta : ℝ} {loss cap : Nat}
    (sides : ∀ b, BalancedSide P shape vertexBit colorBit b delta loss cap)
    {exponent Nmin rowBudget columnBudget : Nat} (find : MatchingBoundAtExponent.{w, v, u} exponent)
    {gamma gamma' p : Rat} (typicality : UnitParameter gamma') (slack : UnitParameter p)
    (wider : gamma ≤ gamma') (positive : 0 < Nmin)
    (sizeLower : (Nmin : ℝ) ≤ (shape.rows.length : ℝ) / 2 - delta)
    (degreeMargin : 4 * delta + (loss : ℝ) ≤ (gamma : ℝ) * (Nmin : ℝ) / 4)
    (headMargin : (cap : ℝ) / 4 + 3 * delta ≤ (1 - (p : ℝ)) * (Nmin : ℝ) / 2)
    (deletionMargin : ((2 * max rowBudget columnBudget : Nat) : Rat) ≤
      (gamma' - gamma) * (Nmin : Rat) / 4)
    (sizeCondition : (exponent : Rat) ≤ (Nmin : Rat) * gamma' ^ exponent)
    (gammaSmallP : gamma' * (exponent : Rat) ≤ p ^ exponent)
    (gammaSmallD : gamma' * (exponent : Rat) ≤ (1 / 2 : Rat) ^ exponent)
    (external : Row → List Exterior) (assigned : Exterior → Option Color)
    (rowBound : ∀ r, (external r).length ≤ rowBudget)
    (columnBound : ∀ c, Matrix.exteriorFootprint external assigned shape c ≤ columnBudget) :
    let after := Matrix.eraseExteriorConflicts external assigned M
    ∃ choices : Fin (matchingCount p Nmin) → Assignment after.Cell (P.cutRowBit vertexBit) vertexBit,
      ∀ i j, i ≠ j → ∀ r, (choices i).color r ≠ (choices j).color r := by
  let after := Matrix.eraseExteriorConflicts external assigned M
  have restricts : after.Restricts M := Matrix.erase_restricts M _
  have family (b : Bool) : (after.onSide (P.cutRowBit vertexBit) colorBit vertexBit b).HasDisjointRainbowMatchings
      (matchingCount p Nmin) := by
    let N := P.sideSize shape vertexBit b
    have nGe : Nmin ≤ N := (sides b).sideSize_lower sizeLower
    have margin : ((2 * max rowBudget columnBudget : Nat) : Rat) ≤ (gamma' - gamma) * (N : Rat) / 4 :=
      deletionMargin.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast nGe) (sub_nonneg.mpr wider)) (by norm_num))
    have deg : gamma * ((1 / 2 : Rat) * (N : Rat)) + ((max rowBudget columnBudget : Nat) : Rat) ≤
        gamma' * ((1 / 2 : Rat) * (N : Rat)) := by
      have budgetNonneg : (0 : Rat) ≤ ((max rowBudget columnBudget : Nat) : Rat) := by positivity
      simp only [Nat.cast_mul, Nat.cast_ofNat] at margin
      linarith only [margin, budgetNonneg]
    have codeg : gamma * (((1 / 2 : Rat) * (1 / 2 : Rat)) * (N : Rat)) +
        ((2 * max rowBudget columnBudget : Nat) : Rat) ≤ gamma' * (((1 / 2 : Rat) * (1 / 2 : Rat)) * (N : Rat)) := by
      linarith only [margin]
    have original := (sides b).matchings_after_restriction find typicality slack positive sizeLower
      degreeMargin headMargin deg codeg sizeCondition gammaSmallP gammaSmallD
      (Matrix.onSide_restricts restricts (P.cutRowBit vertexBit) colorBit vertexBit b)
      (Matrix.sideLossBound_eraseExteriorConflicts shape M external assigned (P.cutRowBit vertexBit)
        colorBit vertexBit b rowBound columnBound)
    exact restrict_count original (matchingCount_mono slack.2 nGe)
  have paired := assignments_of_disjoint_side_matchings after
    (P.cutRowBit vertexBit) colorBit vertexBit (fun _ => matchingCount p Nmin) family
  change ∃ choices : Fin (min (matchingCount p Nmin) (matchingCount p Nmin)) →
    Assignment after.Cell (P.cutRowBit vertexBit) vertexBit,
      ∀ i j, i ≠ j → ∀ r, (choices i).color r ≠ (choices j).color r at paired
  rw [Nat.min_self] at paired
  exact paired

end WeakTotalColoring.Rainbow.CutSampling
