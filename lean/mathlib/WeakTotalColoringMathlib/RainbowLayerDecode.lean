import WeakTotalColoring.CleanupTests
import WeakTotalColoring.CoverageRows
import WeakTotalColoringMathlib.RainbowLayerHost

namespace WeakTotalColoring.Rainbow.Layered

open ConflictCleanup
open scoped Classical
noncomputable section

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable [Fintype Row] [Fintype Color] [Fintype Head]
variable {M : Matrix Row Color Head} {Q : Nat}

private theorem selected_unique {S : Type u} {I : Type v} (H : MultiHypergraph S I)
    {chosen : List I} (matching : H.IsMatching chosen) {a b : I} (ha : a ∈ chosen) (hb : b ∈ chosen)
    (slot : S) (aHit : H.contains a slot = true) (bHit : H.contains b slot = true) : a = b := by
  induction chosen with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨disjoint, tail⟩ := List.pairwise_cons.mp matching
    rcases List.mem_cons.mp ha with rfl | pa <;> rcases List.mem_cons.mp hb with same | pb
    · exact same.symm
    · have h := disjoint b pb slot aHit
      simp [bHit] at h
    · subst b
      have h := disjoint a pa slot bHit
      simp [aHit] at h
    · exact ih tail pa pb

def entry (e : CellSite M) : Entry Row Color Head := (CellSite.row M e, CellSite.column M e, CellSite.head M e)

def layerItems (chosen : List (Item M Q)) (j : Fin Q) : Finset (Item M Q) :=
  chosen.toFinset.filter fun item => item.1 = j

omit [Fintype Row] [Fintype Color] [Fintype Head] in
private theorem mem_layerItems {chosen : List (Item M Q)} {j : Fin Q} {item : Item M Q} :
    item ∈ layerItems chosen j ↔ item ∈ chosen ∧ item.1 = j := by
  simp [layerItems, List.mem_toFinset]

private theorem layer_entries_injective {A : Type a} (project : Entry Row Color Head → A)
    (slot : Fin Q → A → Slot M Q)
    (hit : ∀ item, Hits item (slot item.1 (project (entry item.2))))
    (chosen : List (Item M Q)) (matching : (host M Q).IsMatching chosen) (j : Fin Q) :
    Set.InjOn project (((layerItems chosen j).image (fun item => entry item.2)) : Set (Entry Row Color Head)) := by
  intro e he f hf equal
  obtain ⟨x, inLayerX, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y, inLayerY, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨mx, lx⟩ := mem_layerItems.mp inLayerX
  obtain ⟨my, ly⟩ := mem_layerItems.mp inLayerY
  have xHit : Hits x (slot j (project (entry x.2))) := lx ▸ hit x
  have yHit : Hits y (slot j (project (entry x.2))) := by
    rw [equal, ← ly]
    exact hit y
  have same := selected_unique (host M Q) matching mx my (slot j (project (entry x.2)))
    (contains_true.mpr xHit) (contains_true.mpr yHit)
  rw [same]

def layerMatching (chosen : List (Item M Q)) (matching : (host M Q).IsMatching chosen) (j : Fin Q) :
    PartialMatching M where
  entries := (layerItems chosen j).image fun item => entry item.2
  cell e he := by
    obtain ⟨item, _, rfl⟩ := Finset.mem_image.mp he
    exact CellSite.cell M item.2
  row_inj := layer_entries_injective Entry.row Slot.row (fun i => ⟨rfl, rfl⟩) chosen matching j
  column_inj := layer_entries_injective Entry.column Slot.column (fun i => ⟨rfl, rfl⟩) chosen matching j
  head_inj := layer_entries_injective Entry.head Slot.head (fun i => ⟨rfl, rfl⟩) chosen matching j

theorem partial_disjoint (chosen : List (Item M Q)) (matching : (host M Q).IsMatching chosen)
    {i j : Fin Q} (different : i ≠ j) :
    Disjoint (layerMatching chosen matching i).entries (layerMatching chosen matching j).entries := by
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨x, xmem, eqX⟩ := Finset.mem_image.mp ha
  obtain ⟨y, ymem, eqY⟩ := Finset.mem_image.mp hb
  obtain ⟨mx, lx⟩ := mem_layerItems.mp xmem
  obtain ⟨my, ly⟩ := mem_layerItems.mp ymem
  have eq := eqX.trans eqY.symm
  have eEq : x.2 = y.2 := CellSite.eq_of_row_column M (congrArg Entry.row eq) (congrArg Entry.column eq)
  have same := selected_unique (host M Q) matching mx my (.site x.2)
    (contains_true.mpr rfl) (contains_true.mpr eEq.symm)
  exact different (lx.symm.trans ((congrArg Prod.fst same).trans ly))

def layerRow (M : Matrix Row Color Head) (j : Fin Q) : List (Slot M Q) :=
  (Finset.univ : Finset Row).toList.map (Slot.row j)

omit [Fintype Color] [Fintype Head] in
theorem layerRow_length (j : Fin Q) : (layerRow M j).length = Fintype.card Row := by
  simp [layerRow]

omit [Fintype Color] [Fintype Head] in
theorem layerRow_nodup (j : Fin Q) : (layerRow M j).Nodup := by
  unfold layerRow
  apply (Finset.nodup_toList _).map
  intro a b eq
  exact (Slot.row.inj eq).2

omit [Fintype Color] [Fintype Head] in
theorem mem_layerRow (j : Fin Q) (s : Slot M Q) :
    s ∈ layerRow M j ↔ ∃ r, Slot.row j r = s := by
  simp [layerRow]

omit [Fintype Color] [Fintype Head] in
theorem layerRow_multiplicity_le (s : Slot M Q) :
    (testsAtSlot (Finset.univ : Finset (Fin Q)).toList (layerRow M) s).length ≤ 1 := by
  unfold testsAtSlot
  rw [length_filter_toList]
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨r, eq⟩ := (mem_layerRow a s).mp (of_decide_eq_true (Finset.mem_filter.mp ha).2)
  obtain ⟨r', eq'⟩ := (mem_layerRow b s).mp (of_decide_eq_true (Finset.mem_filter.mp hb).2)
  exact (Slot.row.inj (eq.trans eq'.symm)).1

private theorem row_mem_iff_covered (chosen : List (Item M Q)) (matching : (host M Q).IsMatching chosen)
    (j : Fin Q) (r : Row) : r ∈ (layerMatching chosen matching j).rows ↔ (host M Q).Covers chosen (.row j r) := by
  constructor
  · intro inRows
    obtain ⟨e, inEntries, eq⟩ := Finset.mem_image.mp inRows
    obtain ⟨item, inLayer, rfl⟩ := Finset.mem_image.mp inEntries
    obtain ⟨selected, layerEq⟩ := mem_layerItems.mp inLayer
    exact ⟨item, selected, contains_true.mpr ⟨layerEq, eq⟩⟩
  · rintro ⟨item, selected, contains⟩
    obtain ⟨layerEq, rowEq⟩ := contains_true.mp contains
    have mem : item ∈ layerItems chosen j := mem_layerItems.mpr ⟨selected, layerEq⟩
    exact Finset.mem_image.mpr ⟨entry item.2, Finset.mem_image_of_mem _ mem, rowEq⟩

/-- Uncovered row slots are exactly the rows missing from the decoded
rainbow matching of the corresponding layer. -/
theorem layer_deficit (chosen : List (Item M Q)) (matching : (host M Q).IsMatching chosen) (j : Fin Q) :
    (host M Q).uncoveredIn chosen (layerRow M j) = Fintype.card Row - (layerMatching chosen matching j).entries.card := by
  unfold MultiHypergraph.uncoveredIn layerRow
  rw [List.filter_map, List.length_map, length_filter_toList]
  simp only [Function.comp_apply]
  let filled := (layerMatching chosen matching j).rows
  have setEq : Finset.univ.filter (fun r =>
      decide (¬ (host M Q).Covers chosen (.row j r)) = true) = Finset.univ \ filled := by
    ext r
    simp [Finset.mem_filter, filled, row_mem_iff_covered chosen matching]
  rw [setEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  exact congrArg (fun n => Fintype.card Row - n) (PartialMatching.rows_card _)

end
end WeakTotalColoring.Rainbow.Layered
