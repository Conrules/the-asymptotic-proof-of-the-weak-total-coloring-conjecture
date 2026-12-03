import Mathlib.Data.Finset.Prod
import WeakTotalColoringMathlib.RainbowAugmentation

namespace WeakTotalColoring.Rainbow.PartialMatching

open scoped Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable {M reserve : Matrix Row Color Head} {matching : PartialMatching M}
variable {forbidden : Finset Head} {source : Row} {terminal : Color}

/-- The outer reserve edges reach two lists of matched cells, through
columns adjacent to the source and rows adjacent to the terminal. -/
structure ReserveEnds (matching : PartialMatching M) (reserve : Matrix Row Color Head)
    (forbidden : Finset Head) (source : Row) (terminal : Color) where
  first : Finset (Entry Row Color Head)
  last : Finset (Entry Row Color Head)
  first_subset : first ⊆ matching.entries
  last_subset : last ⊆ matching.entries
  first_edge : ∀ e ∈ first, ∃ h, reserve.Cell source e.column h ∧ h ∉ forbidden
  last_edge : ∀ e ∈ last, ∃ h, reserve.Cell e.row terminal h ∧ h ∉ forbidden

namespace ReserveEnds

variable (ends : ReserveEnds matching reserve forbidden source terminal)

abbrev Pair (Row : Type u) (Color : Type v) (Head : Type w) :=
  Entry Row Color Head × Entry Row Color Head

def middlePairs : Finset (Pair Row Color Head) :=
  (ends.first ×ˢ ends.last).filter fun pair => (reserve pair.1.row pair.2.column).isSome

def firstRows : Finset Row := ends.first.image Entry.row
def lastColumns : Finset Color := ends.last.image Entry.column

theorem firstRows_card : ends.firstRows.card = ends.first.card :=
  Finset.card_image_of_injOn (fun _ a _ b eq => matching.row_inj (ends.first_subset a) (ends.first_subset b) eq)

theorem lastColumns_card : ends.lastColumns.card = ends.last.card :=
  Finset.card_image_of_injOn (fun _ a _ b eq => matching.column_inj (ends.last_subset a) (ends.last_subset b) eq)

private theorem mem_middle (pair : Pair Row Color Head) :
    pair ∈ ends.middlePairs ↔ pair.1 ∈ ends.first ∧ pair.2 ∈ ends.last ∧
      (reserve pair.1.row pair.2.column).isSome := by
  simp [middlePairs, and_assoc]

/-- Every pair of outer matching entries identifies a unique possible
middle cell in the rectangular product of their surviving sides. -/
theorem middlePairs_card :
    ends.middlePairs.card = ((ends.firstRows ×ˢ ends.lastColumns).filter
      (fun rc => (reserve rc.1 rc.2).isSome)).card := by
  let site (p : Pair Row Color Head) : Row × Color := (p.1.row, p.2.column)
  have inj : Set.InjOn site (ends.middlePairs : Set (Pair Row Color Head)) := by
    intro p hp q hq eq
    obtain ⟨a, b, _⟩ := (ends.mem_middle p).mp hp
    obtain ⟨c, d, _⟩ := (ends.mem_middle q).mp hq
    exact Prod.ext (matching.row_inj (ends.first_subset a) (ends.first_subset c)
      (congrArg (fun rc : Row × Color => rc.1) eq))
      (matching.column_inj (ends.last_subset b) (ends.last_subset d) (congrArg (fun rc : Row × Color => rc.2) eq))
  rw [← Finset.card_image_of_injOn inj]
  congr 1
  ext rc
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨first, last, mid⟩ := (ends.mem_middle p).mp hp
    exact ⟨⟨Finset.mem_image_of_mem _ first, Finset.mem_image_of_mem _ last⟩, mid⟩
  · rintro ⟨⟨first, last⟩, mid⟩
    obtain ⟨a, ha, eqA⟩ := Finset.mem_image.mp first
    obtain ⟨b, hb, eqB⟩ := Finset.mem_image.mp last
    exact ⟨(a, b), (ends.mem_middle _).mpr ⟨ha, hb, by simpa [eqA, eqB] using mid⟩, Prod.ext eqA eqB⟩

private theorem card_filter_le_first (p : Pair Row Color Head → Prop) [DecidablePred p]
    (inj : Set.InjOn (fun pair : Pair Row Color Head => pair.1)
      ((ends.middlePairs.filter p : Finset (Pair Row Color Head)) : Set (Pair Row Color Head))) :
    (ends.middlePairs.filter p).card ≤ ends.first.card := by
  apply Finset.card_le_card_of_injOn Prod.fst _ inj
  intro pair hp
  exact ((ends.mem_middle pair).mp (Finset.mem_filter.mp hp).1).1

private theorem card_filter_le_last (p : Pair Row Color Head → Prop) [DecidablePred p]
    (inj : Set.InjOn (fun pair : Pair Row Color Head => pair.2)
      ((ends.middlePairs.filter p : Finset (Pair Row Color Head)) : Set (Pair Row Color Head))) :
    (ends.middlePairs.filter p).card ≤ ends.last.card := by
  apply Finset.card_le_card_of_injOn Prod.snd _ inj
  intro pair hp
  exact ((ends.mem_middle pair).mp (Finset.mem_filter.mp hp).1).2.1

private theorem union5_card_le {A : Type u} [DecidableEq A] (a b c d e : Finset A) :
    (a ∪ b ∪ c ∪ d ∪ e).card ≤ a.card + b.card + c.card + d.card + e.card := by
  have one := Finset.card_union_le a b
  have two := Finset.card_union_le (a ∪ b) c
  have three := Finset.card_union_le (a ∪ b ∪ c) d
  have four := Finset.card_union_le (a ∪ b ∪ c ∪ d) e
  omega

/-- A strict surplus over the bad-cell count forces an augmenting
path. Quasirandomness is needed only for this middle rectangle. -/
theorem exists_path (proper : reserve.Proper)
    (freeSource : matching.freeRow source) (freeTerminal : matching.freeColumn terminal)
    (coversUsed : ∀ e ∈ matching.entries, ∀ r c, reserve.Cell r c e.head → e.head ∈ forbidden)
    (surplus : 3 * ends.first.card + ends.last.card + ends.first.card * forbidden.card < ends.middlePairs.card) :
    Nonempty (matching.Path reserve) := by
  let Pair := Pair Row Color Head
  let all := ends.middlePairs
  let left (p : Pair) := reserve source p.1.column
  let middle (p : Pair) := reserve p.1.row p.2.column
  let right (p : Pair) := reserve p.2.row terminal
  let repeated := all.filter (fun p => p.1 = p.2)
  let outersEqual := all.filter (fun p => left p = right p)
  let firstTwoEqual := all.filter (fun p => left p = middle p)
  let lastTwoEqual := all.filter (fun p => middle p = right p)
  let usedMiddle := all.filter (fun p => ∃ h ∈ forbidden, middle p = some h)
  have repeatedBound : repeated.card ≤ ends.first.card := by
    apply ends.card_filter_le_first
    intro p hp q hq eq
    have a := (Finset.mem_filter.mp hp).2
    have b := (Finset.mem_filter.mp hq).2
    exact Prod.ext eq (a.symm.trans (eq.trans b))
  have outersBound : outersEqual.card ≤ ends.first.card := by
    apply ends.card_filter_le_first
    intro p hp q hq eq
    obtain ⟨pMem, pLast, _⟩ := (ends.mem_middle p).mp (Finset.mem_filter.mp hp).1
    have qLast := ((ends.mem_middle q).mp (Finset.mem_filter.mp hq).1).2.1
    obtain ⟨h, cell, _⟩ := ends.first_edge p.1 pMem
    have atP : left p = some h := cell
    have atQ : left q = some h := (congrArg (fun e => reserve source e.column) eq.symm).trans atP
    have pRight : reserve.Cell p.2.row terminal h := ((Finset.mem_filter.mp hp).2).symm.trans atP
    have qRight : reserve.Cell q.2.row terminal h := ((Finset.mem_filter.mp hq).2).symm.trans atQ
    exact Prod.ext eq (matching.row_inj (ends.last_subset pLast) (ends.last_subset qLast)
      (proper.2 _ _ _ _ pRight qRight))
  have firstTwoBound : firstTwoEqual.card ≤ ends.first.card := by
    apply ends.card_filter_le_first
    intro p hp q hq eq
    change p.1 = q.1 at eq
    obtain ⟨pMem, pLast, _⟩ := (ends.mem_middle p).mp (Finset.mem_filter.mp hp).1
    have qLast := ((ends.mem_middle q).mp (Finset.mem_filter.mp hq).1).2.1
    obtain ⟨h, cell, _⟩ := ends.first_edge p.1 pMem
    have atP : left p = some h := cell
    have atQ : left q = some h := (congrArg (fun e => reserve source e.column) eq.symm).trans atP
    have pMid : reserve.Cell p.1.row p.2.column h := ((Finset.mem_filter.mp hp).2).symm.trans atP
    have qMid : reserve.Cell p.1.row q.2.column h := by
      rw [eq]
      exact ((Finset.mem_filter.mp hq).2).symm.trans atQ
    exact Prod.ext eq (matching.column_inj (ends.last_subset pLast) (ends.last_subset qLast)
      (proper.1 _ _ _ _ pMid qMid))
  have lastTwoBound : lastTwoEqual.card ≤ ends.last.card := by
    apply ends.card_filter_le_last
    intro p hp q hq eq
    change p.2 = q.2 at eq
    obtain ⟨pFirst, pMem, _⟩ := (ends.mem_middle p).mp (Finset.mem_filter.mp hp).1
    have qFirst := ((ends.mem_middle q).mp (Finset.mem_filter.mp hq).1).1
    obtain ⟨h, cell, _⟩ := ends.last_edge p.2 pMem
    have atP : right p = some h := cell
    have atQ : right q = some h := (congrArg (fun e => reserve e.row terminal) eq.symm).trans atP
    have pMid : reserve.Cell p.1.row p.2.column h := ((Finset.mem_filter.mp hp).2).trans atP
    have qMid : reserve.Cell q.1.row p.2.column h := by
      rw [eq]
      exact ((Finset.mem_filter.mp hq).2).trans atQ
    exact Prod.ext (matching.row_inj (ends.first_subset pFirst) (ends.first_subset qFirst)
      (proper.2 _ _ _ _ pMid qMid)) eq
  have usedBound : usedMiddle.card ≤ ends.first.card * forbidden.card := by
    let identify (p : Pair) := (p.1, middle p)
    let target := ends.first ×ˢ forbidden.image some
    have maps : Set.MapsTo identify (usedMiddle : Set Pair) (target : Set _) := by
      intro p hp
      obtain ⟨mem, h, hMem, recolor⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨((ends.mem_middle p).mp mem).1,
        Finset.mem_image.mpr ⟨h, hMem, recolor.symm⟩⟩
    have inj : Set.InjOn identify (usedMiddle : Set Pair) := by
      intro p hp q hq eq
      have sameFirst : p.1 = q.1 := congrArg (fun x : Entry Row Color Head × Option Head => x.1) eq
      obtain ⟨pa, h, _, pMiddle⟩ := Finset.mem_filter.mp hp
      have qa := (Finset.mem_filter.mp hq).1
      have pMid : reserve.Cell p.1.row p.2.column h := pMiddle
      have qMid : reserve.Cell p.1.row q.2.column h := by
        rw [sameFirst]
        exact (congrArg (fun x : Entry Row Color Head × Option Head => x.2) eq).symm.trans pMiddle
      exact Prod.ext sameFirst (matching.column_inj (ends.last_subset ((ends.mem_middle p).mp pa).2.1)
        (ends.last_subset ((ends.mem_middle q).mp qa).2.1) (proper.1 _ _ _ _ pMid qMid))
    have cardLe := Finset.card_le_card_of_injOn identify maps inj
    change usedMiddle.card ≤ target.card at cardLe
    rw [Finset.card_product, Finset.card_image_of_injective _ (Option.some_injective Head)] at cardLe
    exact cardLe
  let bad := repeated ∪ outersEqual ∪ firstTwoEqual ∪ lastTwoEqual ∪ usedMiddle
  have badBound : bad.card ≤ 3 * ends.first.card + ends.last.card + ends.first.card * forbidden.card := by
    have cap : repeated.card + outersEqual.card + firstTwoEqual.card + lastTwoEqual.card + usedMiddle.card ≤
        3 * ends.first.card + ends.last.card + ends.first.card * forbidden.card := by omega
    exact (union5_card_le repeated outersEqual firstTwoEqual lastTwoEqual usedMiddle).trans cap
  have notSubset : ¬ all ⊆ bad := fun subset => (Nat.not_le_of_lt (Nat.lt_of_le_of_lt badBound surplus))
    (Finset.card_le_card subset)
  obtain ⟨pair, present, clean⟩ := Finset.not_subset.mp notSubset
  obtain ⟨first, last, hasMiddle⟩ := (ends.mem_middle pair).mp present
  obtain ⟨h₁, cell₁, allowed₁⟩ := ends.first_edge pair.1 first
  obtain ⟨h₃, cell₃, allowed₃⟩ := ends.last_edge pair.2 last
  obtain ⟨h₂, cell₂⟩ : ∃ h₂, reserve.Cell pair.1.row pair.2.column h₂ := by
    unfold Matrix.Cell
    cases center : reserve pair.1.row pair.2.column <;> simp_all
  have different : pair.1 ≠ pair.2 := by
    intro eq
    apply clean
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨present, eq⟩))))
  have allowed₂ : h₂ ∉ forbidden := fun banned =>
    clean (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨present, h₂, banned, cell₂⟩))
  have h₁₂ : h₁ ≠ h₂ := by
    intro eq
    apply clean
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨present, cell₁.trans (eq ▸ cell₂.symm)⟩)))
  have h₁₃ : h₁ ≠ h₃ := by
    intro eq
    apply clean
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨present, cell₁.trans (eq ▸ cell₃.symm)⟩))))
  have h₂₃ : h₂ ≠ h₃ := by
    intro eq
    apply clean
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨present, cell₂.trans (eq ▸ cell₃.symm)⟩))
  have fresh {r c h} (cell : reserve.Cell r c h) (allowed : h ∉ forbidden) : matching.freeHead h := by
    intro e mem eq
    exact allowed (eq ▸ coversUsed e mem r c (eq.symm ▸ cell))
  exact ⟨⟨source, terminal, pair.1, pair.2, ends.first_subset first, ends.last_subset last,
    different, freeSource, freeTerminal, h₁, h₂, h₃, cell₁, cell₂, cell₃, ⟨h₁₂, h₁₃, h₂₃⟩,
    fresh cell₁ allowed₁, fresh cell₂ allowed₂, fresh cell₃ allowed₃⟩⟩

end ReserveEnds
end
end WeakTotalColoring.Rainbow.PartialMatching
