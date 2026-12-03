import WeakTotalColoringMathlib.ComplementBlockPairing
import WeakTotalColoringMathlib.ComplementNarrowCounts
import WeakTotalColoringMathlib.NarrowCells

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [DecidableEq V] [DecidableEq C] [Fintype C] {G : Graph V}
variable (old : EdgeColoring G C)

def columnRows (T rows : Finset V) (c : C) : Finset V :=
  rows.filter (fun x => Raw old T x c)

def narrowColors (T : Finset V) (pairs : Finset (V×V)) (width : Nat) : Finset C :=
  Finset.univ.filter (fun c => (columnRows old T (unmatched T pairs) c).card < width)

def narrowLayout (blocks : B → Finset V) (pairs : B → Finset (V×V)) (width q : Nat)
    (distinct : ∀ ⦃b c⦄, b ≠ c → Disjoint (blocks b) (blocks c)) : NarrowCells.Layout B V C where
  block := blocks
  goodRows b := goodRows G (blocks b) (pairs b)
  narrowColors b := narrowColors old (blocks b) (pairs b) width
  omissionCount b := q - ((blocks b).card-(pairs b).card)
  rows_in_block _ := Finset.sdiff_subset.trans Finset.sdiff_subset
  blocks_disjoint := distinct

omit [DecidableEq C] in
theorem narrowLayout_raw (blocks : B → Finset V) (pairs : B → Finset (V×V)) (width q : Nat)
    (distinct : ∀ ⦃b c⦄, b ≠ c → Disjoint (blocks b) (blocks c)) (b : B) :
    (narrowLayout old blocks pairs width q distinct).raw old b =
      rawCells old (blocks b) (goodRows G (blocks b) (pairs b)) (narrowColors old (blocks b) (pairs b) width) := by
  ext e
  rw [NarrowCells.Layout.mem_raw,rawCells,Finset.mem_filter,Finset.mem_product]
  simp only [narrowLayout,NarrowCells.head_eq_some,Raw,and_assoc]

/-- Only a block requiring a narrow choice needs to expose good
singleton rows. The other blocks use their omission budget alone. -/
def activeNarrowLayout (blocks : B → Finset V) (pairs : B → Finset (V×V)) (width q : Nat)
    (distinct : ∀ ⦃b c⦄, b ≠ c → Disjoint (blocks b) (blocks c)) : NarrowCells.Layout B V C :=
  let L := narrowLayout old blocks pairs width q distinct
  { L with
    goodRows := fun b => if 0 < L.need b then L.goodRows b else ∅
    rows_in_block := fun b => by
      by_cases active : 0 < L.need b
      · simpa [active] using L.rows_in_block b
      · simp [active] }

theorem activeNarrowLayout_raw (blocks : B → Finset V) (pairs : B → Finset (V×V)) (width q : Nat)
    (distinct : ∀ ⦃b c⦄, b ≠ c → Disjoint (blocks b) (blocks c)) (b : B) :
    let L := activeNarrowLayout old blocks pairs width q distinct
    L.raw old b =
      if 0 < L.need b then rawCells old (blocks b) (goodRows G (blocks b) (pairs b))
        (narrowColors old (blocks b) (pairs b) width) else ∅ := by
  intro L
  by_cases active : 0 < L.need b
  · rw [if_pos active,← narrowLayout_raw old blocks pairs width q distinct b]
    unfold NarrowCells.Layout.raw
    have h : 0 < (narrowLayout old blocks pairs width q distinct).need b := active
    simp [L,activeNarrowLayout,h]
  · rw [if_neg active]
    unfold NarrowCells.Layout.raw
    have h : ¬ 0 < (narrowLayout old blocks pairs width q distinct).need b := active
    simp [L,activeNarrowLayout,h]

theorem narrowRaw_fiber_card_le (T : Finset V) (pairs : Finset (V×V)) (width : Nat) (c : C) :
    ((rawCells old T (goodRows G T pairs) (narrowColors old T pairs width)).filter (fun e => e.2=c)).card ≤ width := by
  let cols := narrowColors old T pairs width
  let fiber := (rawCells old T (goodRows G T pairs) cols).filter (fun e => e.2=c)
  by_cases selected : c ∈ cols
  · have bound : fiber.card ≤ (columnRows old T (unmatched T pairs) c).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro e he
        obtain ⟨present,label⟩ := Finset.mem_filter.mp he
        obtain ⟨atGrid,raw⟩ := Finset.mem_filter.mp present
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_product.mp atGrid).1).1,label ▸ raw⟩
      · intro e he f hf rows
        exact Prod.ext rows ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
    exact bound.trans (Nat.le_of_lt (Finset.mem_filter.mp selected).2)
  · have empty : fiber = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨present,label⟩ := Finset.mem_filter.mp he
      exact selected (label ▸ (Finset.mem_product.mp (Finset.mem_filter.mp present).1).2)
    change fiber.card ≤ width
    simp [empty]

theorem narrowRaw_card_le (T : Finset V) (pairs : Finset (V×V)) (width : Nat) :
    (rawCells old T (goodRows G T pairs) (narrowColors old T pairs width)).card ≤
      (narrowColors old T pairs width).card*width := by
  let columns := narrowColors old T pairs width
  let cells := rawCells old T (goodRows G T pairs) columns
  have equation := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := cells) (t := columns)
    (fun e h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2)
  change cells.card ≤ columns.card*width
  rw [equation]
  calc
    _ ≤ ∑ _ ∈ columns, width := by
      apply Finset.sum_le_sum
      intro c hc
      exact narrowRaw_fiber_card_le old T pairs width c
    _ = _ := by simp

omit [DecidableEq C] in
private theorem full_column_card_le (T : Finset V) (pairs : Finset (V×V)) (valid : Valid G T pairs)
    (width : Nat) {c : C} (narrow : c ∈ narrowColors old T pairs width) :
    (columnRows old T T c).card ≤ width+2*pairs.card := by
  have subset : columnRows old T T c ⊆ columnRows old T (unmatched T pairs) c ∪ used pairs := by
    intro x hx
    by_cases covered : x ∈ used pairs
    · exact Finset.mem_union_right _ covered
    · obtain ⟨inBlock,raw⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inBlock,covered⟩,raw⟩)
  have count := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  rw [used_card valid] at count
  have cut := (Finset.mem_filter.mp narrow).2
  omega

omit [Fintype C] in
/-- Every missing raw position comes from its row's old edge to
the exterior. Summing deficits over columns charges the boundary. -/
theorem column_deficits_sum_le_boundary (T : Finset V) (columns : Finset C) :
    (∑ c ∈ columns, (T.card-(columnRows old T T c).card)) ≤
      ∑ x ∈ T, (neighbors G x \ T).card := by
  let bad := (T ×ˢ columns).filter (fun e => ¬ Raw old T e.1 e.2)
  have byColor := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := bad) (t := columns)
    (fun e h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2)
  have byRow := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := bad) (t := T)
    (fun e h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1)
  have lower : (∑ c ∈ columns, (T.card-(columnRows old T T c).card)) ≤ bad.card := by
    rw [byColor]
    apply Finset.sum_le_sum
    intro c hc
    rw [← Finset.card_sdiff_of_subset (show columnRows old T T c ⊆ T from Finset.filter_subset _ _)]
    apply Finset.card_le_card_of_injOn (fun x => (x,c))
    · intro x hx
      obtain ⟨inBlock, badRow⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨inBlock,hc⟩,
          fun h => badRow (Finset.mem_filter.mpr ⟨inBlock,h⟩)⟩,rfl⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  refine lower.trans ?_
  rw [byRow]
  apply Finset.sum_le_sum
  intro x hx
  refine (show (bad.filter (fun e => e.1 = x)).card ≤
    (colorsAtBlockedHeads old x (neighbors G x \ T)).card from ?_).trans (blocked_colors_card_le old x _)
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨atBad,row⟩ := Finset.mem_filter.mp he
    have blocked := (Finset.mem_filter.mp atBad).2
    rw [raw_iff_not_blocked] at blocked
    exact row ▸ not_not.mp blocked
  · intro e he f hf cols
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) cols

/-- A narrow column omits all but its singleton threshold and the
matched rows. Summing these omissions uses only the actual boundary. -/
theorem narrowColors_card_mul_le_boundary (T : Finset V) (pairs : Finset (V×V))
    (valid : Valid G T pairs) (width : Nat) :
    (narrowColors old T pairs width).card*(T.card-(width+2*pairs.card)) ≤
      ∑ x ∈ T, (neighbors G x \ T).card := by
  let columns := narrowColors old T pairs width
  calc
    _ = ∑ _ ∈ columns, (T.card-(width+2*pairs.card)) := by simp [columns]
    _ ≤ ∑ c ∈ columns, (T.card-(columnRows old T T c).card) :=
      Finset.sum_le_sum fun c hc => Nat.sub_le_sub_left (full_column_card_le old T pairs valid width hc) _
    _ ≤ _ := column_deficits_sum_le_boundary old T columns

omit [DecidableEq C] [Fintype C] in
theorem singleton_exterior_le (T : Finset V) (pairs : Finset (V×V)) (cap : Nat)
    (covers : highExterior G T cap ⊆ used pairs) (x : V) (single : x ∈ unmatched T pairs) :
    (neighbors G x \ T).card ≤ cap := by
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨inside,free⟩ := Finset.mem_sdiff.mp single
  exact free (covers (Finset.mem_filter.mpr ⟨inside,high⟩))

end
end WeakTotalColoring.DenseAssignments.ComplementMatching
