import WeakTotalColoringMathlib.RainbowAugmentDegree

namespace WeakTotalColoring.Rainbow.PartialMatching

open scoped Classical
noncomputable section

universe u v w
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable {M reserve : Matrix Row Color Head}

variable (matching : PartialMatching M)

def forbiddenHeads (palette : Finset Head) : Finset Head := matching.heads ∩ palette

private theorem mem_forbidden_of_reserve (palette : Finset Head)
    (reservePalette : ∀ r c h, reserve.Cell r c h → h ∈ palette) :
    ∀ e ∈ matching.entries, ∀ r c, reserve.Cell r c e.head → e.head ∈ matching.forbiddenHeads palette := by
  intro e he r c hc
  exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ he, reservePalette _ _ _ hc⟩

private theorem Path.augment_forbidden_le (path : matching.Path reserve) (restricts : reserve.Restricts M)
    (palette : Finset Head) :
    ((path.augment restricts).forbiddenHeads palette).card ≤ (matching.forbiddenHeads palette).card + 3 := by
  let addedHeads := path.added.image Entry.head
  have subset : (path.augment restricts).forbiddenHeads palette ⊆ matching.forbiddenHeads palette ∪ addedHeads := by
    intro h hh
    obtain ⟨inHeads, inPalette⟩ := Finset.mem_inter.mp hh
    obtain ⟨entry, cell, eq⟩ := Finset.mem_image.mp inHeads
    change entry ∈ path.retained ∪ path.added at cell
    rcases Finset.mem_union.mp cell with saved | added
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨entry, (Finset.mem_sdiff.mp saved).1, eq⟩, inPalette⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨entry, added, eq⟩)
  have length : addedHeads.card ≤ 3 := by
    have bound := Finset.card_image_le (s := path.added) (f := Entry.head)
    have added : path.added.card ≤ 3 := by
      exact Finset.card_image_le.trans (by simp)
    exact bound.trans added
  exact (Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left length _))

variable [Fintype Row] [Fintype Color]

omit [Fintype Color] in
theorem exists_freeRow (more : matching.entries.card < Fintype.card Row) : ∃ r, matching.freeRow r := by
  have h : matching.rows.card < (Finset.univ : Finset Row).card := by simpa [matching.rows_card] using more
  obtain ⟨r, _, free⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨r, (matching.freeRow_iff r).mpr free⟩

omit [Fintype Row] in
theorem exists_freeColumn (more : matching.entries.card < Fintype.card Color) : ∃ c, matching.freeColumn c := by
  have h : matching.columns.card < (Finset.univ : Finset Color).card := by simpa [matching.columns_card] using more
  obtain ⟨c, _, free⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨c, (matching.freeColumn_iff c).mpr free⟩

def toPerfectWithEntries (rowsCovered : matching.entries.card = Fintype.card Row)
    (columnsCovered : matching.entries.card = Fintype.card Color) :
    {p : Matrix.PerfectMatching M // ∀ r, (r, p.color r, p.head r) ∈ matching.entries} := by
  have rows : matching.rows = (Finset.univ : Finset Row) :=
    matching.rows.eq_univ_of_card (matching.rows_card.trans rowsCovered)
  have columns : matching.columns = (Finset.univ : Finset Color) :=
    matching.columns.eq_univ_of_card (matching.columns_card.trans columnsCovered)
  have chooseRow (r : Row) : ∃ e ∈ matching.entries, e.row = r := by
    have h : r ∈ matching.rows := by rw [rows]; exact Finset.mem_univ _
    exact Finset.mem_image.mp h
  let entry (r : Row) := Classical.choose (chooseRow r)
  have present (r : Row) : entry r ∈ matching.entries := (Classical.choose_spec (chooseRow r)).1
  have rowEq (r : Row) : (entry r).row = r := (Classical.choose_spec (chooseRow r)).2
  refine ⟨⟨fun r => (entry r).column, fun r => (entry r).head, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r
    simpa only [rowEq r] using matching.cell (entry r) (present r)
  · intro c
    obtain ⟨e, he, eq⟩ := Finset.mem_image.mp (show c ∈ matching.columns by simp [columns])
    refine ⟨e.row, ?_⟩
    exact (congrArg Entry.column (matching.row_inj (present e.row) he (rowEq e.row))).trans eq
  · intro a b equal
    have eq := matching.column_inj (present a) (present b) equal
    exact (rowEq a).symm.trans ((congrArg Entry.row eq).trans (rowEq b))
  · intro a b equal
    have eq := matching.head_inj (present a) (present b) equal
    exact (rowEq a).symm.trans ((congrArg Entry.row eq).trans (rowEq b))
  · intro r
    change (r, (entry r).column, (entry r).head) ∈ matching.entries
    have simpEntry : (r, (entry r).column, (entry r).head) = entry r := Prod.ext (rowEq r).symm rfl
    rw [simpEntry]
    exact present r

abbrev toPerfect (rowsCovered : matching.entries.card = Fintype.card Row)
    (columnsCovered : matching.entries.card = Fintype.card Color) : Matrix.PerfectMatching M :=
  (matching.toPerfectWithEntries rowsCovered columnsCovered).val

/-- Finish an almost-perfect rainbow matching using a proper, disjoint
reserve palette. Starting with deficit t, each augmentation exposes
at most three additional reserve heads. -/
theorem exists_perfect_of_reserve_supported (initial : PartialMatching M)
    (restricts : reserve.Restricts M) (proper : reserve.Proper) (palette : Finset Head)
    (reservePalette : ∀ r c h, reserve.Cell r c h → h ∈ palette)
    (initialDisjoint : Disjoint initial.heads palette)
    {N t K : Nat} (rowCard : Fintype.card Row = N) (columnCard : Fintype.card Color = N)
    (initialSize : initial.entries.card + t = N)
    (minRows : ∀ r, K + 4 * t ≤ rowDegree reserve r)
    (minColumns : ∀ c, K + 4 * t ≤ columnDegree reserve c)
    (mixing : ∀ (A : Finset Row) (B : Finset Color), K ≤ A.card → K ≤ B.card →
      (4 + 3 * t) * N < rectangleCount reserve A B) :
    ∃ completed : Matrix.PerfectMatching M, ∀ r,
      (r, completed.color r, completed.head r) ∈ initial.entries ∨ reserve.Cell r (completed.color r) (completed.head r) := by
  have grow : ∀ i ≤ t, ∃ current : PartialMatching M,
      current.entries.card = initial.entries.card + i ∧ (current.forbiddenHeads palette).card ≤ 3 * i ∧
        ∀ entry ∈ current.entries, entry ∈ initial.entries ∨ reserve.Cell entry.row entry.column entry.head := by
    intro i
    induction i with
    | zero =>
      intro _
      have empty : initial.forbiddenHeads palette = ∅ := Finset.disjoint_iff_inter_eq_empty.mp initialDisjoint
      exact ⟨initial, by simp, by simp [empty], fun _ member => Or.inl member⟩
    | succ i ih =>
      intro step
      obtain ⟨current, size, banSize, support⟩ := ih (Nat.le_of_succ_le step)
      have notFull : current.entries.card < N := by omega
      obtain ⟨r, freeR⟩ := current.exists_freeRow (rowCard.symm ▸ notFull)
      obtain ⟨c, freeC⟩ := current.exists_freeColumn (columnCard.symm ▸ notFull)
      let ban := current.forbiddenHeads palette
      change ban.card ≤ 3 * i at banSize
      have ban_le : ban.card ≤ 3 * t := by omega
      have rowRoom : K + (Fintype.card Color - current.entries.card) + ban.card ≤ rowDegree reserve r := by
        rw [columnCard]
        have h := minRows r
        omega
      have columnRoom : K + (Fintype.card Row - current.entries.card) + ban.card ≤ columnDegree reserve c := by
        rw [rowCard]
        have h := minColumns c
        omega
      obtain ⟨path⟩ := current.exists_augmenting_path proper ban freeR freeC
        (current.mem_forbidden_of_reserve palette reservePalette)
        (le_of_eq rowCard) (le_of_eq columnCard) rowRoom columnRoom (fun A B ha hb =>
          (Nat.mul_le_mul_right N (Nat.add_le_add_left ban_le 4)).trans_lt (mixing A B ha hb))
      refine ⟨path.augment restricts, ?_, ?_, ?_⟩
      · rw [path.augment_card, size, Nat.add_assoc]
      · have h := path.augment_forbidden_le current restricts palette
        change ((path.augment restricts).forbiddenHeads palette).card ≤ ban.card + 3 at h
        omega
      · intro entry member
        change entry ∈ path.retained ∪ path.added at member
        rcases Finset.mem_union.mp member with kept | added
        · exact support entry (Finset.mem_sdiff.mp kept).1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp added
          exact Or.inr (path.new_cell j)
  obtain ⟨endMatch, size, _, support⟩ := grow t (Nat.le_refl _)
  have filled := size.trans initialSize
  let completed := endMatch.toPerfectWithEntries (filled.trans rowCard.symm) (filled.trans columnCard.symm)
  exact ⟨completed.val, fun r => support _ (completed.property r)⟩

theorem exists_perfect_of_reserve (initial : PartialMatching M)
    (restricts : reserve.Restricts M) (proper : reserve.Proper) (palette : Finset Head)
    (reservePalette : ∀ r c h, reserve.Cell r c h → h ∈ palette)
    (initialDisjoint : Disjoint initial.heads palette)
    {N t K : Nat} (rowCard : Fintype.card Row = N) (columnCard : Fintype.card Color = N)
    (initialSize : initial.entries.card + t = N)
    (minRows : ∀ r, K + 4 * t ≤ rowDegree reserve r)
    (minColumns : ∀ c, K + 4 * t ≤ columnDegree reserve c)
    (mixing : ∀ (A : Finset Row) (B : Finset Color), K ≤ A.card → K ≤ B.card →
      (4 + 3 * t) * N < rectangleCount reserve A B) :
    Nonempty (Matrix.PerfectMatching M) := by
  obtain ⟨completed, _⟩ := exists_perfect_of_reserve_supported initial restricts proper palette reservePalette
    initialDisjoint rowCard columnCard initialSize minRows minColumns mixing
  exact ⟨completed⟩

end
end WeakTotalColoring.Rainbow.PartialMatching
