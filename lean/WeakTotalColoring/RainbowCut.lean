import WeakTotalColoring.RainbowTypicality

namespace WeakTotalColoring.Rainbow

universe u v w a b
variable {Row : Type u} {Color : Type v} {Head : Type w}

namespace Shape

private def sideList {A : Type u} (xs : List A) (bit : A → Bool) (b : Bool) : List {x // bit x = b} :=
  xs.filterMap fun x => if h : bit x = b then some ⟨x, h⟩ else none

private theorem sideList_nodup {A : Type u} (xs : List A) (nd : xs.Nodup) (bit : A → Bool) (b : Bool) :
    (sideList xs bit b).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply nd.imp
  intro x y different a ha d hd eq
  split at ha
  · split at hd
    · obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hd
      exact different (congrArg Subtype.val eq)
    · contradiction
  · contradiction

private theorem mem_sideList {A : Type u} (xs : List A) (bit : A → Bool) (b : Bool) (x : {x // bit x = b})
    (present : x.val ∈ xs) : x ∈ sideList xs bit b := by
  apply List.mem_filterMap.mpr
  exact ⟨x.val, present, dif_pos x.property⟩

private theorem length_sideList {A : Type u} (xs : List A) (bit : A → Bool) (b : Bool) :
    (sideList xs bit b).length = xs.countP (fun x => decide (bit x = b)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : bit x = b <;> simp [sideList, h, ← ih]

private theorem countP_sideList {A : Type u} (xs : List A) (bit : A → Bool) (b : Bool) (hit : A → Bool) :
    (sideList xs bit b).countP (fun x => hit x.val) = xs.countP (fun x => decide (bit x = b) && hit x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : bit x = b <;> simp [sideList, List.countP_cons, h, ← ih]

private theorem sum_sideList {A : Type u} (xs : List A) (bit : A → Bool) (b : Bool) (weight : A → Nat) :
    ((sideList xs bit b).map fun x => weight x.val).sum =
      (xs.map fun x => if bit x = b then weight x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : bit x = b <;> simp [sideList, h, ← ih]

/-- The actual rows and colors on one side of a cut. -/
def onSide (shape : Shape Row Color) (rowBit : Row → Bool) (colorBit : Color → Bool) (b : Bool) :
    Shape {r // rowBit r = b} {c // colorBit c = b} where
  rows := sideList shape.rows rowBit b
  colors := sideList shape.colors colorBit b
  rows_nodup := sideList_nodup shape.rows shape.rows_nodup rowBit b
  colors_nodup := sideList_nodup shape.colors shape.colors_nodup colorBit b
  mem_rows r := mem_sideList shape.rows rowBit b r (shape.mem_rows r.val)
  mem_colors c := mem_sideList shape.colors colorBit b c (shape.mem_colors c.val)

theorem onSide_rows_length (shape : Shape Row Color) (rowBit : Row → Bool) (colorBit : Color → Bool) (b : Bool) :
    (shape.onSide rowBit colorBit b).rows.length = shape.rows.countP (fun r => decide (rowBit r = b)) :=
  length_sideList _ _ _

theorem onSide_colors_length (shape : Shape Row Color) (rowBit : Row → Bool) (colorBit : Color → Bool) (b : Bool) :
    (shape.onSide rowBit colorBit b).colors.length = shape.colors.countP (fun c => decide (colorBit c = b)) :=
  length_sideList _ _ _

theorem sum_rows_onSide_le (shape : Shape Row Color) (rowBit : Row → Bool) (colorBit : Color → Bool)
    (b : Bool) (weight : Row → Nat) :
    (((shape.onSide rowBit colorBit b).rows.map fun r => weight r.val).sum) ≤ (shape.rows.map weight).sum := by
  change ((sideList shape.rows rowBit b).map fun r => weight r.val).sum ≤ (shape.rows.map weight).sum
  rw [sum_sideList]
  induction shape.rows with
  | nil => simp
  | cons r rs ih =>
    by_cases hr : rowBit r = b
    · simpa [hr] using Nat.add_le_add_left ih (weight r)
    · simp [hr]
      omega

end Shape

namespace Matrix

def onSide (M : Matrix Row Color Head) (rowBit : Row → Bool) (colorBit : Color → Bool)
    (headBit : Head → Bool) (side : Bool) :
    Matrix {r // rowBit r = side} {c // colorBit c = side} {h // headBit h ≠ side} :=
  fun r c => (M r.val c.val).bind fun h => if legal : headBit h ≠ side then some ⟨h, legal⟩ else none

theorem onSide_cell_iff (M : Matrix Row Color Head) (rowBit : Row → Bool) (colorBit : Color → Bool)
    (headBit : Head → Bool) (side : Bool) (r : {r // rowBit r = side}) (c : {c // colorBit c = side})
    (h : {h // headBit h ≠ side}) :
    (M.onSide rowBit colorBit headBit side).Cell r c h ↔ M.Cell r.val c.val h.val := by
  constructor
  · intro hit
    cases hm : M r.val c.val with
    | none => simp [Cell, onSide, hm] at hit
    | some y =>
      unfold Cell onSide at hit
      rw [hm] at hit
      simp only [Option.bind_some] at hit
      split at hit
      · exact hm.trans (congrArg (fun h : {h // headBit h ≠ side} => some h.val) (Option.some.inj hit))
      · contradiction
  · intro hit
    unfold Cell onSide at *
    rw [hit, Option.bind_some, dif_pos h.property]

theorem onSide_proper {M : Matrix Row Color Head} (proper : M.Proper) (rowBit : Row → Bool)
    (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool) : (M.onSide rowBit colorBit headBit side).Proper := by
  constructor
  · intro r c d h hc hd
    exact Subtype.ext (proper.1 _ _ _ _ ((onSide_cell_iff M rowBit colorBit headBit side r c h).mp hc)
      ((onSide_cell_iff M rowBit colorBit headBit side r d h).mp hd))
  · intro r s c h hr hs
    exact Subtype.ext (proper.2 _ _ _ _ ((onSide_cell_iff M rowBit colorBit headBit side r c h).mp hr)
      ((onSide_cell_iff M rowBit colorBit headBit side s c h).mp hs))

def pointsAcross (M : Matrix Row Color Head) (headBit : Head → Bool) (side : Bool) (r : Row) (c : Color) : Bool :=
  (M r c).any (fun h => decide (headBit h ≠ side))

theorem onSide_present (M : Matrix Row Color Head) (rowBit : Row → Bool) (colorBit : Color → Bool)
    (headBit : Head → Bool) (side : Bool) (r : {r // rowBit r = side}) (c : {c // colorBit c = side}) :
    (M.onSide rowBit colorBit headBit side r c).isSome = M.pointsAcross headBit side r.val c.val := by
  unfold onSide pointsAcross
  cases M r.val c.val with
  | none => rfl
  | some h => by_cases same : headBit h = side <;> simp [same]

theorem rowDegree_onSide (shape : Shape Row Color) (M : Matrix Row Color Head) (rowBit : Row → Bool)
    (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool) (r : {r // rowBit r = side}) :
    rowDegree (shape.onSide rowBit colorBit side) (M.onSide rowBit colorBit headBit side) r =
      shape.colors.countP (fun c => decide (colorBit c = side) && M.pointsAcross headBit side r.val c) := by
  unfold rowDegree
  simp only [onSide_present, Shape.onSide, Shape.countP_sideList]

theorem columnDegree_onSide (shape : Shape Row Color) (M : Matrix Row Color Head) (rowBit : Row → Bool)
    (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool) (c : {c // colorBit c = side}) :
    columnDegree (shape.onSide rowBit colorBit side) (M.onSide rowBit colorBit headBit side) c =
      shape.rows.countP (fun r => decide (rowBit r = side) && M.pointsAcross headBit side r c.val) := by
  unfold columnDegree
  simp only [onSide_present, Shape.onSide]
  exact Shape.countP_sideList shape.rows rowBit side (fun r => M.pointsAcross headBit side r c.val)

theorem rowCodegree_onSide (shape : Shape Row Color) (M : Matrix Row Color Head) (rowBit : Row → Bool)
    (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool) (r s : {r // rowBit r = side}) :
    rowCodegree (shape.onSide rowBit colorBit side) (M.onSide rowBit colorBit headBit side) r s =
      shape.colors.countP (fun c => decide (colorBit c = side) &&
        (M.pointsAcross headBit side r.val c && M.pointsAcross headBit side s.val c)) := by
  unfold rowCodegree
  simp only [onSide_present, Shape.onSide]
  exact Shape.countP_sideList shape.colors colorBit side
    (fun c => M.pointsAcross headBit side r.val c && M.pointsAcross headBit side s.val c)

theorem columnCodegree_onSide (shape : Shape Row Color) (M : Matrix Row Color Head) (rowBit : Row → Bool)
    (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool) (c d : {c // colorBit c = side}) :
    columnCodegree (shape.onSide rowBit colorBit side) (M.onSide rowBit colorBit headBit side) c d =
      shape.rows.countP (fun r => decide (rowBit r = side) &&
        (M.pointsAcross headBit side r c.val && M.pointsAcross headBit side r d.val)) := by
  unfold columnCodegree
  simp only [onSide_present, Shape.onSide]
  exact Shape.countP_sideList shape.rows rowBit side
    (fun r => M.pointsAcross headBit side r c.val && M.pointsAcross headBit side r d.val)

theorem headMultiplicity_onSide [DecidableEq Head] (shape : Shape Row Color) (M : Matrix Row Color Head)
    (rowBit : Row → Bool) (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool)
    (head : {h // headBit h ≠ side}) :
    headMultiplicity (shape.onSide rowBit colorBit side) (M.onSide rowBit colorBit headBit side) head =
      (shape.rows.map (fun r => if rowBit r = side then
        shape.colors.countP (fun c => decide (colorBit c = side) && decide (M.Cell r c head.val))
        else 0)).sum := by
  unfold headMultiplicity
  simp only [show (fun r : {r // rowBit r = side} =>
      (shape.onSide rowBit colorBit side).colors.countP
        (fun c => decide ((M.onSide rowBit colorBit headBit side).Cell r c head))) =
      (fun r => (shape.onSide rowBit colorBit side).colors.countP
        (fun c => decide (M.Cell r.val c.val head.val))) from by
    funext r
    congr 1
    funext c
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using M.onSide_cell_iff rowBit colorBit headBit side r c head]
  simp only [Shape.onSide]
  have perRow (r : {r // rowBit r = side}) :
      (Shape.sideList shape.colors colorBit side).countP
          (fun c => decide (M.Cell r.val c.val head.val)) =
        shape.colors.countP (fun c => decide (colorBit c = side) && decide (M.Cell r.val c head.val)) :=
    Shape.countP_sideList shape.colors colorBit side (fun c => decide (M.Cell r.val c head.val))
  simp only [perRow]
  exact Shape.sum_sideList shape.rows rowBit side
    (fun r => shape.colors.countP (fun c => decide (colorBit c = side) && decide (M.Cell r c head.val)))

end Matrix

/-- Pair the two side families after truncating to their smaller size.
Each resulting assignment covers the full residual block, and the
value is uniquely identified by any of its row–color cells. -/
theorem assignments_of_disjoint_side_matchings
    (M : Matrix Row Color Head) (rowBit : Row → Bool) (colorBit : Color → Bool) (headBit : Head → Bool)
    (count : Bool → Nat)
    (families : ∀ b, (M.onSide rowBit colorBit headBit b).HasDisjointRainbowMatchings (count b)) :
    ∃ choices : Fin (min (count false) (count true)) → Assignment M.Cell rowBit headBit,
      ∀ i j, i ≠ j → ∀ r, (choices i).color r ≠ (choices j).color r := by
  classical
  let atSide (b : Bool) (i : Fin (min (count false) (count true))) : Fin (count b) :=
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by cases b; exact Nat.min_le_left ..; exact Nat.min_le_right ..)⟩
  let originals := fun b => Classical.choose (families b)
  let paired (i : Fin (min (count false) (count true))) (b : Bool) :
      SideMatching M.Cell rowBit colorBit headBit b :=
    (originals b (atSide b i)).toSideMatching (fun r c h cell =>
      (Matrix.onSide_cell_iff M rowBit colorBit headBit b r c h).mp cell)
  refine ⟨fun i => combine (paired i), fun i j different r => combine_cell_disjoint paired ?_ different r⟩
  intro i j diff b r hr
  have distinct : atSide b i ≠ atSide b j := fun eq =>
    diff (Fin.ext (congrArg (fun k : Fin (count b) => k.val) eq))
  exact fun eq => (Classical.choose_spec (families b) _ _ distinct ⟨r, hr⟩) (Subtype.ext eq)

variable {V : Type a} {C : Type b} {G : Graph V}

/-- An actual residual dense block identifies its rows and columns
with vertices and old colors. Heads still name vertices of the block. -/
structure HeadPresentation (old : EdgeColoring G C) (M : Matrix Row Color V) where
  vertex : Row → V
  oldColor : Color → C
  vertex_injective : Function.Injective vertex
  oldColor_injective : Function.Injective oldColor
  cell : ∀ r c h, M.Cell r c h → old.HeadCell (vertex r) (oldColor c) h

namespace HeadPresentation

variable {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)

include P in
theorem proper : M.Proper :=
  ⟨fun r c d h hc hd => P.oldColor_injective (old.headCell_unique_color (P.cell r c h hc) (P.cell r d h hd)),
    fun r s c h hr hs => P.vertex_injective (old.headCell_unique_row (P.cell r c h hr) (P.cell s c h hs))⟩

theorem head_ne_row {r : Row} {c : Color} {h : V} (cell : M.Cell r c h) : h ≠ P.vertex r := by
  obtain ⟨adjacent, _⟩ := P.cell r c h cell
  exact Ne.symm (G.adj_ne adjacent)

include P in
theorem row_pair_heads_distinct {r s : Row} {c : Color} {h k : V} (different : r ≠ s)
    (first : M.Cell r c h) (second : M.Cell s c k) : h ≠ k := by
  rintro rfl
  exact different (P.proper.2 r s c h first second)

include P in
theorem column_pair_heads_distinct {r : Row} {c d : Color} {h k : V} (different : c ≠ d)
    (first : M.Cell r c h) (second : M.Cell r d k) : h ≠ k := by
  rintro rfl
  exact different (P.proper.1 r c d h first second)

/-- A row-pair cell can read a conditioned row bit only in the unique
column for the old edge joining those rows. -/
def joinsRows (r s : Row) (c : Color) : Prop :=
  M.Cell r c (P.vertex s) ∨ M.Cell s c (P.vertex r)

private theorem joining_edge {r s : Row} {c : Color} (hit : P.joinsRows r s c) :
    old.HeadCell (P.vertex r) (P.oldColor c) (P.vertex s) := by
  rcases hit with first | second
  · exact P.cell r c _ first
  · obtain ⟨adjacent, color⟩ := P.cell s c _ second
    exact ⟨G.adj_symm adjacent, (old.symm _ _ adjacent).symm.trans color⟩

theorem joinsRows_unique {r s : Row} {c d : Color} (first : P.joinsRows r s c) (second : P.joinsRows r s d) : c = d :=
  P.oldColor_injective (old.headCell_unique_color (P.joining_edge first) (P.joining_edge second))

theorem row_pair_heads_avoid_roots {r s : Row} {c : Color} {h k : V} (away : ¬ P.joinsRows r s c)
    (first : M.Cell r c h) (second : M.Cell s c k) :
    (h ≠ P.vertex r ∧ h ≠ P.vertex s) ∧ (k ≠ P.vertex r ∧ k ≠ P.vertex s) :=
  ⟨⟨P.head_ne_row first, fun eq => away (.inl (eq ▸ first))⟩,
    ⟨fun eq => away (.inr (eq ▸ second)), P.head_ne_row second⟩⟩

end HeadPresentation

end WeakTotalColoring.Rainbow
