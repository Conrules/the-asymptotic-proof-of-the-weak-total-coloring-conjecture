import WeakTotalColoringMathlib.NarrowScoreGeometry
import WeakTotalColoringMathlib.SparseTrimmedLists

namespace WeakTotalColoring.NarrowCells.Layout.Result

noncomputable section
open scoped Classical BigOperators
open OptionTable PointChoices

universe u
variable {n q : ℕ} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}
    {B : Type u} [Fintype B] {L : Layout B (Fin n) (Fin q)} {early : Selection old}
    (result : L.Result old early) (A : OptionTable old)

def blocksColor (e : A.Id) : Prop :=
  ∃ j : L.Slot, G.Adj (A.source e) (result.choice j).1 ∧ A.color e = (result.choice j).2

def blocksHead (e : A.Id) : Prop :=
  ∃ j : L.Slot, head old (result.choice j) = some (A.head e)

theorem blocksColor_iff (e : A.Id) :
    result.blocksColor A e ↔ ∃ y, G.Adj y (A.source e) ∧ result.selection.colors.color y = some (A.color e) := by
  constructor
  · rintro ⟨j,hj,hc⟩
    exact ⟨(result.choice j).1,G.adj_symm hj,(result.selection_color _ _).mpr ⟨j,rfl,hc.symm⟩⟩
  · rintro ⟨y,hy,hc⟩
    obtain ⟨j,hj,he⟩ := (result.selection_color _ _).mp hc
    exact ⟨j,hj.symm ▸ G.adj_symm hy,he.symm⟩

theorem blocksHead_iff (e : A.Id) :
    result.blocksHead A e ↔ ∃ y, result.selection.head y = some (A.head e) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(result.choice j).1,(result.selection_head _ _).mpr ⟨j,rfl,hj⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨j,_,hHead⟩ := (result.selection_head _ _).mp hy
    exact ⟨j,hHead⟩

private theorem blockedColor_card_le (site : Fin n) (options : Finset A.Id) (rows : ∀ e ∈ options, A.source e = site)
    (missing : Fin n → Fin q) :
    (options.filter (result.blocksColor A)).card ≤ L.selectedScore old early missing (.blockedColor site) result := by
  let removed := options.filter (result.blocksColor A)
  let hit := (Finset.univ : Finset L.Slot).filter (fun j => G.Adj site (result.choice j).1)
  have touches (e : ↥removed) : ∃ j : L.Slot,
      G.Adj (A.source e.val) (result.choice j).1 ∧ A.color e.val = (result.choice j).2 :=
    (Finset.mem_filter.mp e.property).2
  let witness (e : ↥removed) := Classical.choose (touches e)
  have hMap : Set.MapsTo witness (removed.attach : Set ↥removed) hit := by
    intro e _
    have h := (Classical.choose_spec (touches e)).1
    change G.Adj (A.source e.val) (result.choice (witness e)).1 at h
    rw [rows e.val (Finset.mem_filter.mp e.property).1] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hInj : (removed.attach : Set ↥removed).InjOn witness := by
    intro e _ f _ same
    apply Subtype.ext
    have hE := (Classical.choose_spec (touches e)).2
    have hF := (Classical.choose_spec (touches f)).2
    change A.color e.val = (result.choice (witness e)).2 at hE
    change A.color f.val = (result.choice (witness f)).2 at hF
    rw [same] at hE
    exact A.eq_of_source_color ((rows e.val (Finset.mem_filter.mp e.property).1).trans
      (rows f.val (Finset.mem_filter.mp f.property).1).symm) (hE.trans hF.symm)
  calc
    _ = removed.attach.card := Finset.card_attach.symm
    _ ≤ hit.card := Finset.card_le_card_of_injOn witness hMap hInj
    _ = _ := by
      unfold hit selectedScore cellScore
      simp only
      rw [Finset.card_filter]

private theorem blockedHead_card_le (site : Fin n) (options : Finset A.Id) (rows : ∀ e ∈ options, A.source e = site)
    (missing : Fin n → Fin q) :
    (options.filter (result.blocksHead A)).card ≤ L.selectedScore old early missing (.occupiedHead site) result := by
  let removed := options.filter (result.blocksHead A)
  let hit := (Finset.univ : Finset L.Slot).filter
    (fun j => ∃ h, head old (result.choice j) = some h ∧ G.Adj site h)
  have touches (e : ↥removed) : ∃ j : L.Slot, head old (result.choice j) = some (A.head e.val) :=
    (Finset.mem_filter.mp e.property).2
  let witness (e : ↥removed) := Classical.choose (touches e)
  have hMap : Set.MapsTo witness (removed.attach : Set ↥removed) hit := by
    intro e _
    have adj := (A.headCell e.val).1
    rw [rows e.val (Finset.mem_filter.mp e.property).1] at adj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.head e.val,Classical.choose_spec (touches e),adj⟩
  have hInj : (removed.attach : Set ↥removed).InjOn witness := by
    intro e _ f _ same
    apply Subtype.ext
    have hE := Classical.choose_spec (touches e)
    have hF := Classical.choose_spec (touches f)
    change head old (result.choice (witness e)) = some (A.head e.val) at hE
    change head old (result.choice (witness f)) = some (A.head f.val) at hF
    rw [same] at hE
    exact A.eq_of_source_head ((rows e.val (Finset.mem_filter.mp e.property).1).trans
      (rows f.val (Finset.mem_filter.mp f.property).1).symm) (Option.some.inj (hE.symm.trans hF))
  calc
    _ = removed.attach.card := Finset.card_attach.symm
    _ ≤ hit.card := Finset.card_le_card_of_injOn witness hMap hInj
    _ = _ := by
      unfold hit selectedScore cellScore
      simp only
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : ∃ y, head old (result.choice j) = some y ∧ G.Adj site y
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]

/-- Each adjacent narrow row excludes at most one color at the sparse
source, and each adjacent occupied head excludes at most one more option. -/
theorem sparse_options_loss_le (site : Fin n) (options : Finset A.Id) (rows : ∀ e ∈ options, A.source e = site)
    (missing : Fin n → Fin q) :
    options.card ≤ (options.filter (fun e => ¬ result.blocksColor A e ∧ ¬ result.blocksHead A e)).card +
      L.selectedScore old early missing (.blockedColor site) result +
      L.selectedScore old early missing (.occupiedHead site) result := by
  let removedColors := options.filter (result.blocksColor A)
  let removedHeads := options.filter (result.blocksHead A)
  let left := options.filter (fun e => ¬ result.blocksColor A e ∧ ¬ result.blocksHead A e)
  have hCover : options ⊆ left ∪ removedColors ∪ removedHeads := by
    intro e he
    by_cases hc : result.blocksColor A e
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hc⟩))
    · by_cases hh : result.blocksHead A e
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hh⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hc,hh⟩))
  exact (Finset.card_le_card hCover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (result.blockedColor_card_le A site options rows missing) _))
      (result.blockedHead_card_le A site options rows missing)))

end
end WeakTotalColoring.NarrowCells.Layout.Result
