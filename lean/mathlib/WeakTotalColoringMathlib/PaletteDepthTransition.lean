import WeakTotalColoringMathlib.PaletteDepthLayout

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical

variable {k : ℕ} (groups : PaletteGroups k) (d : ℕ)

def sideOf (c : Fin k) : Bool := decide (c ∈ groups.childPalette d (groups.parentOf d c) true)

theorem mem_own_child (c : Fin k) : c ∈ groups.childPalette d (groups.parentOf d c) (groups.sideOf d c) := by
  let p := groups.parentOf d c
  by_cases h : c ∈ groups.childPalette d p true
  · have he : groups.sideOf d c = true := decide_eq_true h
    rw [he]
    exact h
  · have he : groups.sideOf d c = false := decide_eq_false h
    rw [he]
    have hUnion : c ∈ groups.childPalette d p false ∪ groups.childPalette d p true := by
      rw [groups.childPalettes_union]
      exact groups.mem_parentOf d c
    exact (Finset.mem_union.mp hUnion).resolve_right h

theorem mem_child_iff_side (c : Fin k) (b : Bool) :
    c ∈ groups.childPalette d (groups.parentOf d c) b ↔ groups.sideOf d c = b := by
  let p := groups.parentOf d c
  cases b
  · constructor
    · intro h
      exact decide_eq_false (fun other => (Finset.disjoint_left.mp (groups.childPalettes_disjoint d p)) h other)
    · intro he
      simpa only [he] using groups.mem_own_child d c
  · exact (@decide_eq_true_iff (c ∈ groups.childPalette d p true) _).symm

theorem next_block_eq_child (c : Fin k) :
    (groups.parentOf (d+1) c).val = groups.childBlock d (groups.parentOf d c) (groups.sideOf d c) := by
  let p := groups.parentOf d c
  let b := groups.sideOf d c
  let child := groups.childBlock d p b
  have h : groups.groupOf c ∈ child := (groups.mem_blockColors _ _).mp (groups.mem_own_child d c)
  let p' : groups.Parent (d+1) := ⟨child,
    Finset.mem_filter.mpr ⟨groups.childBlock_mem_next d p b,⟨_,h⟩⟩⟩
  have hc : c ∈ groups.parentPalette (d+1) p' := (groups.mem_blockColors _ _).mpr h
  exact congrArg Subtype.val ((groups.mem_parentPalette (d+1) p' c).mp hc)

theorem next_palette_eq_child (c : Fin k) :
    groups.parentPalette (d+1) (groups.parentOf (d+1) c) =
      groups.childPalette d (groups.parentOf d c) (groups.sideOf d c) :=
  congrArg groups.blockColors (groups.next_block_eq_child d c)

theorem next_group_eq_iff (c e : Fin k) :
    groups.parentOf (d+1) c = groups.parentOf (d+1) e ↔
      groups.parentOf d c = groups.parentOf d e ∧ groups.sideOf d c = groups.sideOf d e := by
  constructor
  · intro h
    have hOther : c ∈ groups.childPalette d (groups.parentOf d e) (groups.sideOf d e) := by
      rw [← groups.next_palette_eq_child, ← h]
      exact groups.mem_parentOf (d+1) c
    have hParent := (groups.mem_parentPalette d _ _).mp (groups.childPalette_subset d _ _ hOther)
    refine ⟨hParent, ?_⟩
    rw [← hParent] at hOther
    exact (groups.mem_child_iff_side d _ _).mp hOther
  · rintro ⟨hParent,hSide⟩
    apply Subtype.ext
    rw [groups.next_block_eq_child, groups.next_block_eq_child, hParent, hSide]

theorem inactive_child_same (p : groups.Parent d) (inactive : ¬ groups.parentActive d p) (c : Fin k)
    (h : groups.parentOf d c = p) :
    groups.sideOf d c = true ∧ groups.parentPalette (d+1) (groups.parentOf (d+1) c) = groups.parentPalette d p := by
  have pSize : p.val.card = 1 := by
    have hc : 0 < p.val.card := Finset.card_pos.mpr (Finset.mem_filter.mp p.property).2
    have ha : ¬ 2 ≤ p.val.card := inactive
    omega
  have hEmpty : groups.leftChild p.val = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [groups.leftChild_card, pSize]
  have hRight : groups.rightChild p.val = p.val := by
    have he := groups.children_union p.val
    simpa only [hEmpty, Finset.empty_union] using he
  have hOwn : c ∈ groups.childPalette d p true := by
    change c ∈ groups.blockColors (groups.rightChild p.val)
    rw [hRight]
    exact (groups.mem_parentPalette d p c).mpr h
  have hSide : groups.sideOf d c = true := (groups.mem_child_iff_side d c true).mp (h.symm ▸ hOwn)
  refine ⟨hSide, ?_⟩
  rw [groups.next_palette_eq_child, h, hSide]
  change groups.blockColors (groups.rightChild p.val) = groups.blockColors p.val
  rw [hRight]

end
end WeakTotalColoring.PaletteGroups
