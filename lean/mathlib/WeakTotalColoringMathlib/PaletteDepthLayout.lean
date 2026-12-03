import WeakTotalColoringMathlib.PaletteGroupSplits

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators

variable {k : ℕ} (groups : PaletteGroups k) (d : ℕ)

def parentBlocks : Finset groups.Block :=
  (groups.blocksAtDepth d).filter Finset.Nonempty

abbrev Parent := ↥(groups.parentBlocks d)

def parentPalette (p : groups.Parent d) : Finset (Fin k) := groups.blockColors p.val

private theorem color_parent_exists (c : Fin k) : ∃ p : groups.Parent d, c ∈ groups.parentPalette d p := by
  obtain ⟨block,hBlock,hColor⟩ := groups.group_mem_at_depth d (groups.groupOf c)
  exact ⟨⟨block,Finset.mem_filter.mpr ⟨hBlock,⟨_,hColor⟩⟩⟩,(groups.mem_blockColors block c).mpr hColor⟩

def parentOf (c : Fin k) : groups.Parent d := Classical.choose (groups.color_parent_exists d c)

theorem mem_parentOf (c : Fin k) : c ∈ groups.parentPalette d (groups.parentOf d c) :=
  Classical.choose_spec (groups.color_parent_exists d c)

theorem mem_parentPalette (p : groups.Parent d) (c : Fin k) :
    c ∈ groups.parentPalette d p ↔ groups.parentOf d c = p := by
  constructor
  · intro h
    apply Subtype.ext
    by_contra ne
    have hLeft := (Finset.mem_filter.mp (groups.parentOf d c).property).1
    have hRight := (Finset.mem_filter.mp p.property).1
    have hDisjoint := groups.blocks_disjoint_at_depth d hLeft hRight ne
    exact (Finset.disjoint_left.mp hDisjoint)
      ((groups.mem_blockColors _ _).mp (groups.mem_parentOf d c)) ((groups.mem_blockColors _ _).mp h)
  · rintro rfl
    exact groups.mem_parentOf d c

def childBlock (p : groups.Parent d) (b : Bool) : groups.Block :=
  if b then groups.rightChild p.val else groups.leftChild p.val

def childPalette (p : groups.Parent d) (b : Bool) : Finset (Fin k) := groups.blockColors (groups.childBlock d p b)

theorem childBlock_subset (p : groups.Parent d) (b : Bool) : groups.childBlock d p b ⊆ p.val := by
  cases b
  · exact groups.leftChild_subset _
  · exact groups.rightChild_subset _

theorem childBlock_mem_next (p : groups.Parent d) (b : Bool) : groups.childBlock d p b ∈ groups.blocksAtDepth (d+1) := by
  apply groups.mem_succ_blocks.mpr
  refine ⟨p.val,(Finset.mem_filter.mp p.property).1,?_⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem childPalette_subset (p : groups.Parent d) (b : Bool) :
    groups.childPalette d p b ⊆ groups.parentPalette d p := by
  intro c hc
  exact (groups.mem_blockColors _ _).mpr (groups.childBlock_subset d p b ((groups.mem_blockColors _ _).mp hc))

theorem childPalettes_union (p : groups.Parent d) :
    groups.childPalette d p false ∪ groups.childPalette d p true = groups.parentPalette d p := by
  ext c
  simp only [Finset.mem_union, childPalette, parentPalette, groups.mem_blockColors]
  rw [← Finset.mem_union, show groups.childBlock d p false ∪ groups.childBlock d p true = p.val from groups.children_union _]

theorem childPalettes_disjoint (p : groups.Parent d) :
    Disjoint (groups.childPalette d p false) (groups.childPalette d p true) := by
  apply Finset.disjoint_left.mpr
  intro c hF hT
  exact (Finset.disjoint_left.mp (groups.children_disjoint p.val)) ((groups.mem_blockColors _ _).mp hF)
    ((groups.mem_blockColors _ _).mp hT)

def parentActive (p : groups.Parent d) : Prop := 2 ≤ p.val.card

def activeSizes : Finset ℕ :=
  ((groups.parentBlocks d).filter (fun p => 2 ≤ p.card)).image groups.blockSize

theorem mem_activeSizes_iff (s : ℕ) :
    s ∈ groups.activeSizes d ↔ ∃ p : groups.Parent d, groups.parentActive d p ∧
      (groups.parentPalette d p).card = s := by
  constructor
  · intro hs
    obtain ⟨block,hBlock,hSize⟩ := Finset.mem_image.mp hs
    obtain ⟨hParent,hAct⟩ := Finset.mem_filter.mp hBlock
    exact ⟨⟨block,hParent⟩,hAct,(groups.blockColors_card _).trans hSize⟩
  · rintro ⟨p,hAct,hSize⟩
    exact Finset.mem_image.mpr ⟨p.val,Finset.mem_filter.mpr ⟨p.property,hAct⟩,
      (groups.blockColors_card _).symm.trans hSize⟩

theorem active_parent_size_bounds (S : ℕ) (pos : 1 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1)
    (s : ℕ) (hs : s ∈ groups.activeSizes d) (smallest : ∀ a ∈ groups.activeSizes d, s ≤ a)
    (p : groups.Parent d) (hAct : groups.parentActive d p) :
    S ≤ s ∧ s ≤ (groups.parentPalette d p).card ∧ (groups.parentPalette d p).card ≤ 3 * s := by
  obtain ⟨q,hQ,hSize⟩ := (groups.mem_activeSizes_iff d s).mp hs
  rw [parentPalette, groups.blockColors_card] at hSize
  refine ⟨?_, smallest _ ((groups.mem_activeSizes_iff d _).mpr ⟨p,hAct,rfl⟩), ?_⟩
  · have hb : S * q.val.card ≤ s := hSize ▸ (groups.blockSize_bounds S sizes q.val).1
    exact (Nat.le_mul_of_pos_right _ (show 1 ≤ q.val.card from by
      have h : 2 ≤ q.val.card := hQ
      omega)).trans hb
  · rw [parentPalette, groups.blockColors_card, ← hSize]
    exact groups.blocksAtDepth_size_ratio S pos sizes d (Finset.mem_filter.mp p.property).1
      (Finset.mem_filter.mp q.property).1 hQ

theorem active_child_quarter (S : ℕ) (pos : 3 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1)
    (p : groups.Parent d) (hAct : groups.parentActive d p) (b : Bool) :
    (groups.parentPalette d p).card ≤ 4 * (groups.childPalette d p b).card ∧
      4 * (groups.childPalette d p b).card ≤ 3 * (groups.parentPalette d p).card := by
  have h := groups.children_color_bounds S pos sizes p.val hAct
  simp only [parentPalette, childPalette, groups.blockColors_card, childBlock]
  cases b
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.2.1,h.2.2.2⟩

end
end WeakTotalColoring.PaletteGroups
