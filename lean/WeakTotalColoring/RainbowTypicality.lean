import WeakTotalColoring.Rainbow

namespace WeakTotalColoring.Rainbow

universe u v w z

/-- The two parts of a finite row–color graph. The shape is fixed when cells are erased. -/
structure Shape (Row : Type u) (Color : Type v) where
  rows : List Row
  colors : List Color
  rows_nodup : rows.Nodup
  colors_nodup : colors.Nodup
  mem_rows : ∀ r, r ∈ rows
  mem_colors : ∀ c, c ∈ colors

abbrev Matrix (Row : Type u) (Color : Type v) (Head : Type w) := Row → Color → Option Head

namespace Matrix

variable {Row : Type u} {Color : Type v} {Head : Type w}

def Cell (M : Matrix Row Color Head) (r : Row) (c : Color) (h : Head) : Prop := M r c = some h

instance [DecidableEq Head] (M : Matrix Row Color Head) (r : Row) (c : Color) (h : Head) :
    Decidable (M.Cell r c h) := inferInstanceAs (Decidable (M r c = some h))

/-- A restriction deletes cells and preserves each retained head symbol. -/
def Restricts (after before : Matrix Row Color Head) : Prop :=
  ∀ r c h, after.Cell r c h → before.Cell r c h

def erase (M : Matrix Row Color Head) (keep : Row → Color → Bool) : Matrix Row Color Head :=
  fun r c => if keep r c then M r c else none

theorem erase_restricts (M : Matrix Row Color Head) (keep : Row → Color → Bool) :
    (M.erase keep).Restricts M := by
  intro r c h hcell
  cases hk : keep r c <;> simp_all [erase, Cell]

private theorem present_restricts {after before : Matrix Row Color Head} (restriction : after.Restricts before)
    {r : Row} {c : Color} (h : (after r c).isSome = true) : (before r c).isSome = true := by
  cases ha : after r c with
  | none => simp [ha] at h
  | some head =>
    have hb : before r c = some head := restriction r c head ha
    rw [hb]
    rfl

variable (shape : Shape Row Color) (M : Matrix Row Color Head)

def rowDegree (r : Row) : Nat := shape.colors.countP (fun c => (M r c).isSome)

def columnDegree (c : Color) : Nat := shape.rows.countP (fun r => (M r c).isSome)

def rowCodegree (r s : Row) : Nat := shape.colors.countP (fun c => (M r c).isSome && (M s c).isSome)

def columnCodegree (c d : Color) : Nat := shape.rows.countP (fun r => (M r c).isSome && (M r d).isSome)

def headMultiplicity [DecidableEq Head] (head : Head) : Nat :=
  (shape.rows.map (fun r => shape.colors.countP (fun c => decide (M.Cell r c head)))).sum

def rowLoss (after : Matrix Row Color Head) (r : Row) : Nat :=
  shape.colors.countP (fun c => (M r c).isSome && !(after r c).isSome)

def columnLoss (after : Matrix Row Color Head) (c : Color) : Nat :=
  shape.rows.countP (fun r => (M r c).isSome && !(after r c).isSome)

private theorem countP_split_of_imp {α : Type u} (xs : List α) (a b : α → Bool)
    (subset : ∀ x, b x = true → a x = true) :
    xs.countP a = xs.countP b + xs.countP (fun x => a x && !b x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := subset x
    cases ha : a x <;> cases hb : b x <;> simp [ha, hb] at h ⊢ <;> omega

private theorem countP_pair_le_with_losses {α : Type u} (xs : List α) (a b c d : α → Bool) :
    xs.countP (fun x => a x && b x) ≤ xs.countP (fun x => c x && d x) +
      xs.countP (fun x => a x && !c x) + xs.countP (fun x => b x && !d x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases ha : a x <;> cases hb : b x <;> cases hc : c x <;> cases hd : d x <;>
      simp [ha, hb, hc, hd] <;> omega

variable {after before : Matrix Row Color Head}

theorem rowDegree_eq_add_rowLoss (restriction : after.Restricts before) (r : Row) :
    rowDegree shape before r = rowDegree shape after r + rowLoss shape before after r :=
  countP_split_of_imp _ _ _ (fun _ hp => present_restricts restriction hp)

theorem columnDegree_eq_add_columnLoss (restriction : after.Restricts before) (c : Color) :
    columnDegree shape before c = columnDegree shape after c + columnLoss shape before after c :=
  countP_split_of_imp _ _ _ (fun _ hp => present_restricts restriction hp)

/-- Common neighbors of two rows can be lost only through a deletion in one of the rows. -/
theorem rowCodegree_restricts (restriction : after.Restricts before) (r s : Row) :
    rowCodegree shape after r s ≤ rowCodegree shape before r s ∧
    rowCodegree shape before r s ≤ rowCodegree shape after r s +
      rowLoss shape before after r + rowLoss shape before after s := by
  refine ⟨?_, countP_pair_le_with_losses _ _ _ _ _⟩
  unfold rowCodegree
  apply List.countP_mono_left
  intro c _ h
  obtain ⟨hr, hs⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨present_restricts restriction hr, present_restricts restriction hs⟩

/-- Common neighbors of two columns can be lost only through a deletion in one of the columns. -/
theorem columnCodegree_restricts (restriction : after.Restricts before) (c d : Color) :
    columnCodegree shape after c d ≤ columnCodegree shape before c d ∧
    columnCodegree shape before c d ≤ columnCodegree shape after c d +
      columnLoss shape before after c + columnLoss shape before after d := by
  refine ⟨?_, countP_pair_le_with_losses _ _ _ _ _⟩
  unfold columnCodegree
  apply List.countP_mono_left
  intro r _ h
  obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨present_restricts restriction hc, present_restricts restriction hd⟩

/-- Deleting cells cannot increase the multiplicity of any head symbol. -/
theorem headMultiplicity_restricts [DecidableEq Head] (restriction : after.Restricts before) (h : Head) :
    headMultiplicity shape after h ≤ headMultiplicity shape before h := by
  unfold headMultiplicity
  have hrow (r : Row) : shape.colors.countP (fun c => decide (after.Cell r c h)) ≤
      shape.colors.countP (fun c => decide (before.Cell r c h)) := by
    apply List.countP_mono_left
    intro c _ present
    exact decide_eq_true (restriction r c h (of_decide_eq_true present))
  generalize shape.rows = rows
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hle := hrow r
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Head symbols do not repeat in a row or a column of a properly colored matrix. -/
def Proper : Prop :=
  (∀ r c d h, M.Cell r c h → M.Cell r d h → c = d) ∧
  (∀ r s c h, M.Cell r c h → M.Cell s c h → r = s)

theorem proper_restricts (restriction : after.Restricts before) (proper : before.Proper) : after.Proper :=
  ⟨fun r c d h ha hb => proper.1 r c d h (restriction r c h ha) (restriction r d h hb),
    fun r s c h ha hb => proper.2 r s c h (restriction r c h ha) (restriction s c h hb)⟩

def GloballyBounded [DecidableEq Head] (bound : Rat) : Prop :=
  ∀ h, (headMultiplicity shape M h : Rat) ≤ bound

theorem globallyBounded_restricts [DecidableEq Head] (restriction : after.Restricts before) {bound : Rat}
    (h : GloballyBounded shape before bound) : GloballyBounded shape after bound := by
  intro head
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (headMultiplicity_restricts shape restriction head)) (h head)

/-- Row and column deletion budgets can be tracked separately. -/
structure LossBound (shape : Shape Row Color) (before after : Matrix Row Color Head)
    (rows columns : Nat) : Prop where
  rows_le : ∀ r, rowLoss shape before after r ≤ rows
  columns_le : ∀ c, columnLoss shape before after c ≤ columns

section ExteriorConflicts

variable {Exterior : Type z} [DecidableEq Color]
variable (external : Row → List Exterior) (assigned : Exterior → Option Color)

/-- A cell is forbidden when an already colored exterior neighbor uses its column color. -/
def exteriorConflict (r : Row) (c : Color) : Bool :=
  (external r).any (fun x => decide (assigned x = some c))

def eraseExteriorConflicts (M : Matrix Row Color Head) : Matrix Row Color Head :=
  M.erase (fun r c => !exteriorConflict external assigned r c)

/-- The exterior footprint of a column counts incidences with already assigned neighbors
    of that color, with separate incidences for different rows. -/
def exteriorFootprint (shape : Shape Row Color) (c : Color) : Nat :=
  (shape.rows.map (fun r => (external r).countP (fun x => decide (assigned x = some c)))).sum

private theorem conflict_of_exterior_loss (M : Matrix Row Color Head) {r : Row} {c : Color}
    (h : ((M r c).isSome && !(eraseExteriorConflicts external assigned M r c).isSome) = true) :
    exteriorConflict external assigned r c = true := by
  cases hc : exteriorConflict external assigned r c
  · simp [eraseExteriorConflicts, erase, hc] at h
    have hp := h.1
    simp [h.2] at hp
  · rfl

/-- The additional deletions in a row are bounded by its exterior degree. -/
theorem rowLoss_eraseExteriorConflicts_le (shape : Shape Row Color) (M : Matrix Row Color Head) (r : Row) :
    rowLoss shape M (eraseExteriorConflicts external assigned M) r ≤ (external r).length := by
  unfold rowLoss
  rw [List.countP_eq_length_filter]
  refine Nat.le_trans (List.Nodup.length_le_of_subset
    (shape.colors_nodup.filter _) (l₂ := (external r).filterMap assigned) ?_)
    (List.length_filterMap_le ..)
  intro c hc
  have hconflict := conflict_of_exterior_loss external assigned M (List.mem_filter.mp hc).2
  obtain ⟨x, hx, hcolor⟩ := List.any_eq_true.mp hconflict
  exact List.mem_filterMap.mpr ⟨x, hx, of_decide_eq_true hcolor⟩

/-- The additional deletions in a column are bounded by the exterior footprint at that color. -/
theorem columnLoss_eraseExteriorConflicts_le (shape : Shape Row Color) (M : Matrix Row Color Head) (c : Color) :
    columnLoss shape M (eraseExteriorConflicts external assigned M) c ≤ exteriorFootprint external assigned shape c := by
  unfold columnLoss exteriorFootprint
  generalize shape.rows = rows
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    by_cases hc : ((M r c).isSome && !(eraseExteriorConflicts external assigned M r c).isSome) = true
    · have hconflict := conflict_of_exterior_loss external assigned M hc
      have hrow : 0 < (external r).countP (fun x => decide (assigned x = some c)) :=
        List.countP_pos_iff.mpr (List.any_eq_true.mp hconflict)
      rw [if_pos hc]
      omega
    · rw [if_neg hc]
      omega

theorem lossBound_eraseExteriorConflicts (shape : Shape Row Color) (M : Matrix Row Color Head)
    {rowBudget columnBudget : Nat} (rowBound : ∀ r, (external r).length ≤ rowBudget)
    (footprintBound : ∀ c, exteriorFootprint external assigned shape c ≤ columnBudget) :
    LossBound shape M (eraseExteriorConflicts external assigned M) rowBudget columnBudget :=
  ⟨fun r => Nat.le_trans (rowLoss_eraseExteriorConflicts_le external assigned shape M r) (rowBound r),
    fun c => Nat.le_trans (columnLoss_eraseExteriorConflicts_le external assigned shape M c) (footprintBound c)⟩

end ExteriorConflicts

/-- A natural count lies within a rational absolute error of its target. -/
def InWindow (target error : Rat) (count : Nat) : Prop :=
  target - error ≤ (count : Rat) ∧ (count : Rat) ≤ target + error

private theorem sub_le_sub_of_le {target small large : Rat} (h : small ≤ large) :
    target - large ≤ target - small := by
  apply Rat.sub_right_le_iff_le_add.mpr
  calc
    target = target - small + small := Rat.sub_add_cancel.symm
    _ ≤ target - small + large := Rat.add_le_add_left.mpr h

private theorem window_weaken {target small large : Rat} {count : Nat} (h : small ≤ large)
    (window : InWindow target small count) : InWindow target large count :=
  ⟨Rat.le_trans (sub_le_sub_of_le h) window.1,
    Rat.le_trans window.2 (Rat.add_le_add_left.mpr h)⟩

private theorem window_after_deletions {target error : Rat} {before after loss : Nat}
    (window : InWindow target error before) (hbefore : before ≤ after + loss) (hafter : after ≤ before) :
    InWindow target (error + (loss : Rat)) after := by
  have hb := Rat.natCast_le_natCast.mpr hbefore
  rw [Rat.natCast_add] at hb
  have hsub : target - (error + (loss : Rat)) = target - error - (loss : Rat) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
  have hlower : target - error - (loss : Rat) ≤ (after : Rat) :=
    Rat.sub_right_le_iff_le_add.mpr (Rat.le_trans window.1 hb)
  have herror : error ≤ error + (loss : Rat) := by
    have h : error + 0 ≤ error + (loss : Rat) := Rat.add_le_add_left.mpr Rat.natCast_nonneg
    simpa only [Rat.add_zero] using h
  exact ⟨hsub.symm ▸ hlower, Rat.le_trans (Rat.natCast_le_natCast.mpr hafter) (window_weaken herror window).2⟩

/-- Absolute degree and same-part codegree control for a row–color graph. -/
structure TypicalWithin (shape : Shape Row Color) (M : Matrix Row Color Head)
    (degreeTarget codegreeTarget degreeError codegreeError : Rat) : Prop where
  row_degree : ∀ r, InWindow degreeTarget degreeError (rowDegree shape M r)
  column_degree : ∀ c, InWindow degreeTarget degreeError (columnDegree shape M c)
  row_codegree : ∀ r s, r ≠ s → InWindow codegreeTarget codegreeError (rowCodegree shape M r s)
  column_codegree : ∀ c d, c ≠ d → InWindow codegreeTarget codegreeError (columnCodegree shape M c d)

/-- Degree errors increase by at most the larger of the row/column budgets. Codegree errors
    increase by at most twice that budget. -/
theorem TypicalWithin.restricts {shape : Shape Row Color} {degreeTarget codegreeTarget degreeError codegreeError : Rat}
    {rowBudget columnBudget : Nat} (typical : TypicalWithin shape before degreeTarget codegreeTarget degreeError codegreeError)
    (restriction : after.Restricts before) (loss : LossBound shape before after rowBudget columnBudget) :
    TypicalWithin shape after degreeTarget codegreeTarget
      (degreeError + ((max rowBudget columnBudget : Nat) : Rat))
      (codegreeError + ((2 * max rowBudget columnBudget : Nat) : Rat)) := by
  let budget := max rowBudget columnBudget
  have rowLoss_le (r : Row) : rowLoss shape before after r ≤ budget :=
    Nat.le_trans (loss.rows_le r) (Nat.le_max_left ..)
  have columnLoss_le (c : Color) : columnLoss shape before after c ≤ budget :=
    Nat.le_trans (loss.columns_le c) (Nat.le_max_right ..)
  constructor
  · intro r
    have hdegree := rowDegree_eq_add_rowLoss shape restriction r
    have hr := rowLoss_le r
    exact window_after_deletions (typical.row_degree r) (by omega : rowDegree shape before r ≤
      rowDegree shape after r + budget) (by omega)
  · intro c
    have hdegree := columnDegree_eq_add_columnLoss shape restriction c
    have hc := columnLoss_le c
    exact window_after_deletions (typical.column_degree c) (by omega : columnDegree shape before c ≤
      columnDegree shape after c + budget) (by omega)
  · intro r s hne
    obtain ⟨hle, hupper⟩ := rowCodegree_restricts shape restriction r s
    have hr := rowLoss_le r
    have hs := rowLoss_le s
    exact window_after_deletions (typical.row_codegree r s hne)
      (by omega : rowCodegree shape before r s ≤ rowCodegree shape after r s + 2 * budget) hle
  · intro c d hne
    obtain ⟨hle, hupper⟩ := columnCodegree_restricts shape restriction c d
    have hc := columnLoss_le c
    have hd := columnLoss_le d
    exact window_after_deletions (typical.column_codegree c d hne)
      (by omega : columnCodegree shape before c d ≤ columnCodegree shape after c d + 2 * budget) hle

/-- The paper's `(γ,d,N)`-typicality condition, using rational error parameters. -/
def Typical (γ d : Rat) (N : Nat) : Prop :=
  shape.rows.length = N ∧ shape.colors.length = N ∧
    TypicalWithin shape M (d * (N : Rat)) ((d * d) * (N : Rat))
      (γ * (d * (N : Rat))) (γ * ((d * d) * (N : Rat)))

/-- Cell deletions preserve relative typicality when the increased error budget covers losses. -/
theorem Typical.restricts {shape : Shape Row Color} {γ γ' d : Rat} {N rowBudget columnBudget : Nat}
    (typical : Typical shape before γ d N) (restriction : after.Restricts before)
    (loss : LossBound shape before after rowBudget columnBudget)
    (degreeAllowance : γ * (d * (N : Rat)) + ((max rowBudget columnBudget : Nat) : Rat) ≤ γ' * (d * (N : Rat)))
    (codegreeAllowance : γ * ((d * d) * (N : Rat)) + ((2 * max rowBudget columnBudget : Nat) : Rat) ≤
      γ' * ((d * d) * (N : Rat))) : Typical shape after γ' d N := by
  refine ⟨typical.1, typical.2.1, ?_⟩
  have moved := typical.2.2.restricts restriction loss
  exact ⟨fun r => window_weaken degreeAllowance (moved.row_degree r),
    fun c => window_weaken degreeAllowance (moved.column_degree c),
    fun r s h => window_weaken codegreeAllowance (moved.row_codegree r s h),
    fun c d h => window_weaken codegreeAllowance (moved.column_codegree c d h)⟩

/-- A rainbow perfect matching chooses every row and color once and uses each head at most once. -/
structure PerfectMatching (M : Matrix Row Color Head) where
  color : Row → Color
  head : Row → Head
  selected : ∀ r, M.Cell r (color r) (head r)
  covers_colors : Function.Surjective color
  color_unique : Function.Injective color
  head_unique : Function.Injective head

def HasDisjointRainbowMatchings (M : Matrix Row Color Head) (count : Nat) : Prop :=
  ∃ family : Fin count → PerfectMatching M,
    ∀ i j, i ≠ j → ∀ r, (family i).color r ≠ (family j).color r

/-- Convert a matching on the subtypes for one side of the cut to the assignment interface. -/
def PerfectMatching.toSideMatching {cell : Row → Color → Head → Prop}
    {rowBit : Row → Bool} {colorBit : Color → Bool} {headBit : Head → Bool} {side : Bool}
    {M : Matrix {r // rowBit r = side} {c // colorBit c = side} {h // headBit h ≠ side}}
    (matching : PerfectMatching M)
    (compatible : ∀ r c h, M.Cell r c h → cell r.val c.val h.val) :
    SideMatching cell rowBit colorBit headBit side where
  color := fun r hr => (matching.color ⟨r, hr⟩).val
  head := fun r hr => (matching.head ⟨r, hr⟩).val
  selected := fun r hr => compatible _ _ _ (matching.selected ⟨r, hr⟩)
  color_side := fun r hr => (matching.color ⟨r, hr⟩).property
  head_side := fun r hr => (matching.head ⟨r, hr⟩).property
  covers_colors := by
    intro c hc
    obtain ⟨r, heq⟩ := matching.covers_colors ⟨c, hc⟩
    exact ⟨r.val, r.property, congrArg Subtype.val heq⟩
  color_unique := fun hr hs heq => congrArg Subtype.val (matching.color_unique
    (a₁ := ⟨_, hr⟩) (a₂ := ⟨_, hs⟩) (Subtype.ext heq))
  head_unique := fun hr hs heq => congrArg Subtype.val (matching.head_unique
    (a₁ := ⟨_, hr⟩) (a₂ := ⟨_, hs⟩) (Subtype.ext heq))

theorem proper_of_headCells {G : Graph Row} (old : EdgeColoring G Color)
    {M : Matrix Row Color Row} (compatible : ∀ r c h, M.Cell r c h → old.HeadCell r c h) : M.Proper :=
  ⟨fun r c d h hc hd => old.headCell_unique_color (compatible r c h hc) (compatible r d h hd),
    fun r s c h hr hs => old.headCell_unique_row (compatible r c h hr) (compatible s c h hs)⟩

end Matrix

def UnitParameter (a : Rat) : Prop := 0 < a ∧ a ≤ 1

/-- The many-matching assertion used in Section 8.4, for a given polynomial exponent. -/
def MatchingBoundAtExponent (exponent : Nat) : Prop :=
  ∀ {Row : Type u} {Color : Type v} {Head : Type w} [DecidableEq Head]
    (shape : Shape Row Color) (matrix : Matrix Row Color Head) (γ p d : Rat) (N : Nat),
    UnitParameter γ → UnitParameter p → UnitParameter d → 0 < N →
    (exponent : Rat) ≤ (N : Rat) * γ ^ exponent →
    γ * (exponent : Rat) ≤ p ^ exponent → γ * (exponent : Rat) ≤ d ^ exponent →
    matrix.Proper → Matrix.Typical shape matrix γ d N →
    Matrix.GloballyBounded shape matrix ((1 - p) * d * (N : Rat)) →
    matrix.HasDisjointRainbowMatchings (((1 - p) * d * (N : Rat)).floor.toNat)

/-- Rational form of the Montgomery–Pokrovskiy–Sudakov dependency in Theorem 8.2. -/
def MontgomeryPokrovskiySudakov : Prop :=
  ∃ exponent : Nat, 0 < exponent ∧ MatchingBoundAtExponent.{u, v, w} exponent

/-- The explicit robustness estimates keep a deleted matrix within the external theorem's
    domain when the original head multiplicity bound and the wider typicality window apply. -/
theorem many_matchings_after_restriction {Row : Type u} {Color : Type v} {Head : Type w}
    [DecidableEq Head] {shape : Shape Row Color} {before after : Matrix Row Color Head}
    {exponent : Nat} (find : MatchingBoundAtExponent.{u, v, w} exponent)
    {γ γ' p d : Rat} {N rowBudget columnBudget : Nat}
    (γUnit : UnitParameter γ') (pUnit : UnitParameter p) (dUnit : UnitParameter d) (Npos : 0 < N)
    (N_large : (exponent : Rat) ≤ (N : Rat) * γ' ^ exponent)
    (γ_small_p : γ' * (exponent : Rat) ≤ p ^ exponent)
    (γ_small_d : γ' * (exponent : Rat) ≤ d ^ exponent)
    (typical : Matrix.Typical shape before γ d N) (proper : before.Proper)
    (globallyBounded : Matrix.GloballyBounded shape before ((1 - p) * d * (N : Rat)))
    (restriction : after.Restricts before) (loss : Matrix.LossBound shape before after rowBudget columnBudget)
    (degreeAllowance : γ * (d * (N : Rat)) + ((max rowBudget columnBudget : Nat) : Rat) ≤ γ' * (d * (N : Rat)))
    (codegreeAllowance : γ * ((d * d) * (N : Rat)) + ((2 * max rowBudget columnBudget : Nat) : Rat) ≤
      γ' * ((d * d) * (N : Rat))) :
    after.HasDisjointRainbowMatchings (((1 - p) * d * (N : Rat)).floor.toNat) := by
  exact find shape after γ' p d N γUnit pUnit dUnit Npos N_large γ_small_p γ_small_d
    (Matrix.proper_restricts restriction proper)
    (typical.restricts restriction loss degreeAllowance codegreeAllowance)
    (Matrix.globallyBounded_restricts shape restriction globallyBounded)

end WeakTotalColoring.Rainbow
