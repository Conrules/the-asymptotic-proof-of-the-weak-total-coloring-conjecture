import WeakTotalColoring.Basic

namespace WeakTotalColoring

universe u v w z

namespace EdgeColoring

variable {V : Type u} {G : Graph V} {C : Type v} (old : EdgeColoring G C)

/-- The row `x`, old color `c`, and head `y` of a cell of a dense-block matrix. -/
def HeadCell (x : V) (c : C) (y : V) : Prop :=
  ∃ (h : G.Adj x y), old.color x y h = c

theorem headCell_unique_head {x y z : V} {c : C}
    (first : old.HeadCell x c y) (second : old.HeadCell x c z) : y = z := by
  classical
  obtain ⟨hy, ehy⟩ := first
  obtain ⟨hz, ehz⟩ := second
  by_cases eq : y = z
  · exact eq
  · exact False.elim (old.proper x y z hy hz eq (ehy.trans ehz.symm))

theorem headCell_unique_color {x y : V} {a b : C}
    (first : old.HeadCell x a y) (second : old.HeadCell x b y) : a = b := by
  obtain ⟨_, h₁⟩ := first
  obtain ⟨_, h₂⟩ := second
  exact h₁.symm.trans h₂

theorem headCell_unique_row {x x' y : V} {c : C}
    (first : old.HeadCell x c y) (second : old.HeadCell x' c y) : x = x' := by
  obtain ⟨h₁, eq₁⟩ := first
  obtain ⟨h₂, eq₂⟩ := second
  exact old.headCell_unique_head ⟨G.adj_symm h₁, (old.symm _ _ h₁).symm.trans eq₁⟩
    ⟨G.adj_symm h₂, (old.symm _ _ h₂).symm.trans eq₂⟩

end EdgeColoring

namespace Rainbow

variable {Row : Type u} {Color : Type v} {Head : Type w}

/-- A rainbow perfect matching on one side of the cut in Section 8.4.
`cell` incorporates the row-color restrictions that remain after deletions. -/
structure SideMatching (cell : Row → Color → Head → Prop)
    (rowBit : Row → Bool) (colorBit : Color → Bool) (headBit : Head → Bool) (side : Bool) where
  color : ∀ r, rowBit r = side → Color
  head : ∀ r, rowBit r = side → Head
  selected : ∀ r h, cell r (color r h) (head r h)
  color_side : ∀ r h, colorBit (color r h) = side
  head_side : ∀ r h, headBit (head r h) ≠ side
  covers_colors : ∀ c, colorBit c = side → ∃ r h, color r h = c
  color_unique : ∀ {r s} (hr : rowBit r = side) (hs : rowBit s = side), color r hr = color s hs → r = s
  head_unique : ∀ {r s} (hr : rowBit r = side) (hs : rowBit s = side), head r hr = head s hs → r = s

variable {cell : Row → Color → Head → Prop}
variable {rowBit : Row → Bool} {colorBit : Color → Bool} {headBit : Head → Bool}

/-- A complete assignment to the remaining rows of one dense block. -/
structure Assignment (cell : Row → Color → Head → Prop)
    (rowBit : Row → Bool) (headBit : Head → Bool) where
  color : Row → Color
  head : Row → Head
  selected : ∀ r, cell r (color r) (head r)
  crosses : ∀ r, headBit (head r) ≠ rowBit r
  covers_colors : ∀ c, ∃ r, color r = c
  color_unique : ∀ {r s}, color r = color s → r = s
  head_unique : ∀ {r s}, head r = head s → r = s

variable (matching : ∀ b, SideMatching cell rowBit colorBit headBit b)

private def combinedColor (r : Row) : Color := (matching (rowBit r)).color r rfl

private def combinedHead (r : Row) : Head := (matching (rowBit r)).head r rfl

private theorem combinedColor_eq {r : Row} {bit : Bool} (h : rowBit r = bit) :
    combinedColor matching r = (matching bit).color r h := by
  cases h
  rfl

private theorem combinedHead_eq {r : Row} {bit : Bool} (h : rowBit r = bit) :
    combinedHead matching r = (matching bit).head r h := by
  cases h
  rfl

private theorem side_eq_of_ne {a b c : Bool} (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The two perfect matchings use disjoint sets of colors and heads. -/
def combine : Assignment cell rowBit headBit where
  color := combinedColor matching
  head := combinedHead matching
  selected := fun r => (matching (rowBit r)).selected r rfl
  crosses := fun r => (matching (rowBit r)).head_side r rfl
  covers_colors := by
    intro c
    obtain ⟨r, hr, eq⟩ := (matching (colorBit c)).covers_colors c rfl
    exact ⟨r, (combinedColor_eq matching hr).trans eq⟩
  color_unique := by
    intro r s eq
    have rSide := (matching (rowBit r)).color_side r rfl
    have sSide := (matching (rowBit s)).color_side s rfl
    have same : rowBit s = rowBit r := sSide.symm.trans ((congrArg colorBit eq).symm.trans rSide)
    exact (matching (rowBit r)).color_unique rfl same (eq.trans (combinedColor_eq matching same))
  head_unique := by
    intro r s eq
    have rSide : headBit (combinedHead matching r) ≠ rowBit r := (matching (rowBit r)).head_side r rfl
    have sSide : headBit (combinedHead matching s) ≠ rowBit s := (matching (rowBit s)).head_side s rfl
    have same := side_eq_of_ne sSide (fun atR => rSide ((congrArg headBit eq).trans atR))
    exact (matching (rowBit r)).head_unique rfl same (eq.trans (combinedHead_eq matching same))

/-- Pairing edge-disjoint families of matchings preserves disjointness of
selected row-color cells across the resulting block assignments. -/
theorem combine_cell_disjoint {Index : Type z}
    (family : Index → ∀ b, SideMatching cell rowBit colorBit headBit b)
    (disjoint : ∀ {i j}, i ≠ j → ∀ b r (h : rowBit r = b),
      (family i b).color r h ≠ (family j b).color r h)
    {i j : Index} (different : i ≠ j) (r : Row) :
    (combine (family i)).color r ≠ (combine (family j)).color r :=
  disjoint different (rowBit r) r rfl

end Rainbow
end WeakTotalColoring
