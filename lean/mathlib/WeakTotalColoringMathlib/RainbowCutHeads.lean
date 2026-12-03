import WeakTotalColoringMathlib.RainbowCutInfluence

namespace WeakTotalColoring.Rainbow.CutSampling

open FiniteProbability BinaryCoordinateMixing

universe u v w a
variable {n : Nat} {Row : Type w} {Color : Type v} {V : Type u} {C : Type a} {G : Graph V}
variable [DecidableEq V] {old : EdgeColoring G C} {M : Matrix Row Color V} (P : HeadPresentation old M)
variable (layout : Layout V Color n) (shape : Shape Row Color)

def headColor (M : Matrix Row Color V) (r : Row) (h : V) : Option Color :=
  shape.colors.find? fun c => decide (M.Cell r c h)

theorem headColor_sound {r : Row} {h : V} {c : Color} (found : headColor shape M r h = some c) :
    M.Cell r c h :=
  of_decide_eq_true (List.find?_some (p := fun d : Color => decide (M.Cell r d h)) found)

include P in
theorem headColor_complete {r : Row} {h : V} {c : Color} (cell : M.Cell r c h) :
    headColor shape M r h = some c := by
  have present : (headColor shape M r h).isSome :=
    List.find?_isSome.mpr ⟨c, shape.mem_colors c, decide_eq_true cell⟩
  cases found : headColor shape M r h with
  | none => simp [found] at present
  | some d =>
    have same := P.proper.1 r d c h (headColor_sound shape found) cell
    rw [same]

/-- A fixed head can contribute at most one color in each row, and
cannot contribute the same color in a second row. -/
def headColorRead (h : V) : ReadRole Row n where
  coordinate r := (headColor shape M r h).map layout.color
  injective := by
    intro r s i hr hs
    cases cr : headColor shape M r h with
    | none => simp [cr] at hr
    | some c =>
      cases cs : headColor shape M s h with
      | none => simp [cs] at hs
      | some d =>
        have hc : layout.color c = i := by simpa [cr] using hr
        have hd : layout.color d = i := by simpa [cs] using hs
        obtain rfl := layout.color_injective (hc.trans hd.symm)
        exact P.proper.2 r s c h (headColor_sound shape cr) (headColor_sound shape cs)

/-- Count a head toward both possible sides without inspecting its own
bit. The test for the side opposite the realized bit is the actual count. -/
def headHit (h : V) (side : Bool) (r : Row) (bits : Fin n → Bool) : Bool :=
  decide (bits (layout.vertex (P.vertex r)) = side) &&
    (headColor shape M r h).any (fun c => decide (bits (layout.color c) = side))

def headTest (h : V) (side : Bool) : CountTest Row n where
  terms := shape.rows
  nodup := shape.rows_nodup
  hit := headHit P layout shape h side
  first := rowRead P layout
  second := headColorRead P layout shape h
  third := ReadRole.empty
  term_eq r x y hr hc _ := by
    unfold headHit
    rw [hr (layout.vertex (P.vertex r)) rfl]
    cases found : headColor shape M r h with
    | none => rfl
    | some c =>
      simp only [Option.any_some]
      have agrees : x (layout.color c) = y (layout.color c) :=
        hc _ (by simp [headColorRead, found])
      rw [agrees]

include P in
private theorem countP_headColor (r : Row) (h : V) (test : Color → Bool) :
    shape.colors.countP (fun c => test c && decide (M.Cell r c h)) =
      if (headColor shape M r h).any test then 1 else 0 := by
  rw [List.countP_eq_length_filter]
  cases found : headColor shape M r h with
  | none =>
    have empty : shape.colors.filter (fun c => test c && decide (M.Cell r c h)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have hcell := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).2
      have impossible := found.symm.trans (headColor_complete P shape hcell)
      simp at impossible
    simp [empty]
  | some c =>
    have hcell := headColor_sound shape found
    cases hit : test c
    · have empty : shape.colors.filter (fun c => test c && decide (M.Cell r c h)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro d hd
        obtain ⟨good, hdcell⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hd).2
        have same := P.proper.1 r d c h (of_decide_eq_true hdcell) hcell
        simp_all
      simp [empty, hit]
    · let filtered := shape.colors.filter (fun c => test c && decide (M.Cell r c h))
      have mem : c ∈ filtered := List.mem_filter.mpr ⟨shape.mem_colors c,
        Bool.and_eq_true_iff.mpr ⟨hit, decide_eq_true hcell⟩⟩
      have bound : filtered.length ≤ 1 := by
        change filtered.length ≤ [c].length
        apply List.Nodup.length_le_of_subset (shape.colors_nodup.filter _)
        intro d hd
        have hdcell := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hd).2).2
        simp [P.proper.1 r d c h hdcell hcell]
      have positive := List.length_pos_of_mem mem
      simpa [hit] using (show filtered.length = 1 by omega)

private theorem sum_map_ite_eq_countP {A : Type u} (xs : List A) (test : A → Bool) :
    (xs.map (fun x => if test x then 1 else 0)).sum = xs.countP test := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : test x <;> simp [hx, ih, add_comm]

include P in
theorem headMultiplicity_eq_count_shape (h : V) :
    Matrix.headMultiplicity shape M h = shape.rows.countP (fun r => (headColor shape M r h).isSome) := by
  unfold Matrix.headMultiplicity
  have perRow (r : Row) : shape.colors.countP (fun c => decide (M.Cell r c h)) =
      if (headColor shape M r h).isSome then 1 else 0 := by
    simpa [Option.isSome] using countP_headColor P shape r h (fun _ => true)
  simp only [perRow, sum_map_ite_eq_countP]

include P in
theorem headMultiplicity_onSide_eq_count (rowBit : Row → Bool) (colorBit : Color → Bool)
    (headBit : V → Bool) (side : Bool) (h : {x // headBit x ≠ side}) :
    Matrix.headMultiplicity (shape.onSide rowBit colorBit side)
        (M.onSide rowBit colorBit headBit side) h =
      shape.rows.countP (fun r => decide (rowBit r = side) &&
        (headColor shape M r h.val).any (fun c => decide (colorBit c = side))) := by
  rw [Matrix.headMultiplicity_onSide]
  have perRow (r : Row) :
      (if rowBit r = side then shape.colors.countP (fun c =>
        decide (colorBit c = side) && decide (M.Cell r c h.val)) else 0) =
      (if decide (rowBit r = side) &&
        (headColor shape M r h.val).any (fun c => decide (colorBit c = side)) then 1 else 0) := by
    by_cases equal : rowBit r = side <;> simp [equal, countP_headColor P]
  simp only [perRow, sum_map_ite_eq_countP]

theorem expectation_head_multiplicity (prescribed : Fin n → Option Bool) (h : V) (side : Bool)
    (colorsFree : ∀ c, prescribed (layout.color c) = none) :
    |(law prescribed).toReal.expectation (fun bits => ((headTest P layout shape h side).evaluate bits : ℝ)) -
        (1 / 4 : ℝ) * Matrix.headMultiplicity shape M h| ≤
      (shape.rows.countP (fun r => (prescribed (layout.vertex (P.vertex r))).isSome) : ℝ) := by
  rw [headMultiplicity_eq_count_shape P]
  apply expectation_countP_window _ _ _ _ _ _ (by norm_num) (by norm_num)
  · intro r _ absent bits
    cases found : headColor shape M r h <;> simp_all [headHit, headTest]
  · intro r _ present free
    cases found : headColor shape M r h with
    | none => simp [found] at present
    | some c =>
      let pattern := [(layout.vertex (P.vertex r), side), (layout.color c, side)]
      have hitEq : headHit P layout shape h side r = require pattern := by
        funext bits
        simp [headHit, require, pattern, found]
      change ((law prescribed).mass (headHit P layout shape h side r) : ℝ) = 1 / 4
      rw [hitEq, mass_require_free prescribed pattern
        (by simp [pattern, layout.vertex_ne_color (P.vertex r) c])
        (by intro p hp; simp [pattern] at hp; rcases hp with rfl | rfl; simpa using free; exact colorsFree c)]
      norm_num [pattern, remainingWeight]

end WeakTotalColoring.Rainbow.CutSampling
