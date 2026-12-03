import WeakTotalColoringMathlib.PaletteGroups

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators

variable {k : ℕ} (groups : PaletteGroups k)

abbrev Block := Finset (Fin groups.count)

def blockColors (block : groups.Block) : Finset (Fin k) := block.biUnion groups.palette

theorem mem_blockColors (block : groups.Block) (c : Fin k) :
    c ∈ groups.blockColors block ↔ groups.groupOf c ∈ block := by
  simp [blockColors, Finset.mem_biUnion, groups.mem_palette]

theorem blockColors_card (block : groups.Block) :
    (groups.blockColors block).card = groups.blockSize block := by
  unfold blockColors blockSize
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => groups.palette_card i)
  · intro i _ j _ h
    exact groups.palettes_disjoint h

private theorem exists_left (block : groups.Block) :
    ∃ left ⊆ block, left.card = block.card / 2 :=
  Finset.exists_subset_card_eq (Nat.div_le_self _ _)

def leftChild (block : groups.Block) : groups.Block :=
  Classical.choose (groups.exists_left block)

def rightChild (block : groups.Block) : groups.Block :=
  block \ groups.leftChild block

theorem leftChild_subset (block : groups.Block) : groups.leftChild block ⊆ block :=
  (Classical.choose_spec (groups.exists_left block)).1

theorem leftChild_card (block : groups.Block) : (groups.leftChild block).card = block.card / 2 :=
  (Classical.choose_spec (groups.exists_left block)).2

theorem rightChild_card (block : groups.Block) : (groups.rightChild block).card = (block.card + 1) / 2 := by
  unfold rightChild
  rw [Finset.card_sdiff_of_subset (groups.leftChild_subset block), groups.leftChild_card]
  omega

theorem children_disjoint (block : groups.Block) : Disjoint (groups.leftChild block) (groups.rightChild block) :=
  Finset.disjoint_sdiff

theorem children_union (block : groups.Block) : groups.leftChild block ∪ groups.rightChild block = block := by
  exact Finset.union_sdiff_of_subset (groups.leftChild_subset block)

theorem rightChild_subset (block : groups.Block) : groups.rightChild block ⊆ block := Finset.sdiff_subset

theorem children_blockSize (block : groups.Block) :
    groups.blockSize (groups.leftChild block) + groups.blockSize (groups.rightChild block) =
      groups.blockSize block := by
  unfold blockSize
  rw [← Finset.sum_union (groups.children_disjoint block), groups.children_union]

theorem blockSize_le_four_childSize (S : ℕ) (hS : 3 ≤ S)
    (bounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1)
    (block : groups.Block) (child : groups.Block) (two : 2 ≤ block.card)
    (oneHalf : block.card / 2 ≤ child.card) :
    groups.blockSize block ≤ 4 * groups.blockSize child := by
  have hCount : block.card ≤ 3 * child.card := by omega
  have hCoef : 3 * (S + 1) ≤ 4 * S := by omega
  calc
    _ ≤ (S + 1) * block.card := (groups.blockSize_bounds S bounds block).2
    _ ≤ (S + 1) * (3 * child.card) := Nat.mul_le_mul_left _ hCount
    _ = (3 * (S + 1)) * child.card := by ac_rfl
    _ ≤ (4 * S) * child.card := Nat.mul_le_mul_right _ hCoef
    _ = 4 * (S * child.card) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (groups.blockSize_bounds S bounds child).1

/-- A split of the final-group indices into halves supplies two children
with one quarter to three quarters of the parent colors. -/
theorem children_color_bounds (S : ℕ) (hS : 3 ≤ S)
    (bounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1) (block : groups.Block)
    (active : 2 ≤ block.card) :
    let n := groups.blockSize block
    let left := groups.blockSize (groups.leftChild block)
    let right := groups.blockSize (groups.rightChild block)
    n ≤ 4 * left ∧ 4 * left ≤ 3 * n ∧ n ≤ 4 * right ∧ 4 * right ≤ 3 * n := by
  have left := groups.blockSize_le_four_childSize S hS bounds block (groups.leftChild block) active
    (groups.leftChild_card block).ge
  have right := groups.blockSize_le_four_childSize S hS bounds block (groups.rightChild block) active (by
    rw [groups.rightChild_card]
    omega)
  have ht := groups.children_blockSize block
  dsimp only
  omega

def blocksAtDepth (groups : PaletteGroups k) : ℕ → Finset groups.Block
  | 0 => {Finset.univ}
  | d + 1 => (blocksAtDepth groups d).biUnion (fun parent => {groups.leftChild parent, groups.rightChild parent})

theorem mem_succ_blocks {d : ℕ} {block : groups.Block} :
    block ∈ groups.blocksAtDepth (d + 1) ↔ ∃ parent ∈ groups.blocksAtDepth d,
      block = groups.leftChild parent ∨ block = groups.rightChild parent := by
  simp only [blocksAtDepth, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

theorem child_subset_and_card {d : ℕ} {block : groups.Block} (h : block ∈ groups.blocksAtDepth (d + 1)) :
    ∃ parent ∈ groups.blocksAtDepth d, block ⊆ parent ∧ 2 * block.card ≤ parent.card + 1 := by
  obtain ⟨parent, hMem, hChild⟩ := groups.mem_succ_blocks.mp h
  refine ⟨parent, hMem, ?_⟩
  rcases hChild with rfl | rfl
  · exact ⟨groups.leftChild_subset _, by rw [groups.leftChild_card]; omega⟩
  · exact ⟨groups.rightChild_subset _, by rw [groups.rightChild_card]; omega⟩

theorem group_mem_at_depth (d : ℕ) (i : Fin groups.count) :
    ∃ block ∈ groups.blocksAtDepth d, i ∈ block := by
  induction d with
  | zero => exact ⟨Finset.univ, Finset.mem_singleton.mpr rfl, Finset.mem_univ _⟩
  | succ d ih =>
    obtain ⟨block,hMem,hi⟩ := ih
    have hab : i ∈ groups.leftChild block ∪ groups.rightChild block := by
      rw [groups.children_union]
      exact hi
    rcases Finset.mem_union.mp hab with h | h
    · exact ⟨_, groups.mem_succ_blocks.mpr ⟨block,hMem,Or.inl rfl⟩, h⟩
    · exact ⟨_, groups.mem_succ_blocks.mpr ⟨block,hMem,Or.inr rfl⟩, h⟩

theorem blocks_disjoint_at_depth (d : ℕ) {a b : groups.Block}
    (ha : a ∈ groups.blocksAtDepth d) (hb : b ∈ groups.blocksAtDepth d) (distinct : a ≠ b) :
    Disjoint a b := by
  induction d generalizing a b with
  | zero =>
    exact (distinct ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  | succ d ih =>
    obtain ⟨A,hA,hFirst⟩ := groups.mem_succ_blocks.mp ha
    obtain ⟨B,hB,hSecond⟩ := groups.mem_succ_blocks.mp hb
    by_cases he : A = B
    · subst B
      rcases hFirst with rfl | rfl <;> rcases hSecond with rfl | rfl
      · exact (distinct rfl).elim
      · exact groups.children_disjoint A
      · exact (groups.children_disjoint A).symm
      · exact (distinct rfl).elim
    · have h₁ : a ⊆ A := hFirst.elim (fun h => h ▸ groups.leftChild_subset A)
        (fun h => h ▸ groups.rightChild_subset A)
      have h₂ : b ⊆ B := hSecond.elim (fun h => h ▸ groups.leftChild_subset B)
        (fun h => h ▸ groups.rightChild_subset B)
      exact (ih hA hB he).mono h₁ h₂

theorem ancestor_at_depth (d steps : ℕ) {block : groups.Block} (h : block ∈ groups.blocksAtDepth (d + steps)) :
    ∃ ancestor ∈ groups.blocksAtDepth d, block ⊆ ancestor := by
  induction steps generalizing block with
  | zero => exact ⟨block,h,fun _ hm => hm⟩
  | succ steps ih =>
    obtain ⟨parent,hParent,hSub,_⟩ := groups.child_subset_and_card h
    obtain ⟨ancestor,hAncestor,hUp⟩ := ih hParent
    exact ⟨ancestor,hAncestor,hSub.trans hUp⟩

theorem ancestor_four_levels (d : ℕ) {block : groups.Block} (h : block ∈ groups.blocksAtDepth (d + 4)) :
    ∃ ancestor ∈ groups.blocksAtDepth d, 16 * block.card ≤ ancestor.card + 15 := by
  obtain ⟨b₃,h₃,_,e₃⟩ := groups.child_subset_and_card h
  obtain ⟨b₂,h₂,_,e₂⟩ := groups.child_subset_and_card h₃
  obtain ⟨b₁,h₁,_,e₁⟩ := groups.child_subset_and_card h₂
  obtain ⟨b₀,h₀,_,e₀⟩ := groups.child_subset_and_card h₁
  exact ⟨b₀,h₀,by omega⟩

theorem blocksAtDepth_card_spread (d : ℕ) {a b : groups.Block}
    (ha : a ∈ groups.blocksAtDepth d) (hb : b ∈ groups.blocksAtDepth d) :
    a.card ≤ b.card + 1 := by
  induction d generalizing a b with
  | zero =>
    have h : a = b := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    subst b
    omega
  | succ d ih =>
    obtain ⟨A, hA, hLeft⟩ := groups.mem_succ_blocks.mp ha
    obtain ⟨B, hB, hRight⟩ := groups.mem_succ_blocks.mp hb
    have hAB := ih hA hB
    rcases hLeft with rfl | rfl <;> rcases hRight with rfl | rfl <;>
      simp only [groups.leftChild_card, groups.rightChild_card] <;> omega

theorem blocksAtDepth_size_ratio (S : ℕ) (positive : 1 ≤ S)
    (bounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1)
    (d : ℕ) {a b : groups.Block} (ha : a ∈ groups.blocksAtDepth d) (hb : b ∈ groups.blocksAtDepth d)
    (active : 2 ≤ b.card) :
    groups.blockSize a ≤ 3 * groups.blockSize b := by
  have hs := groups.blocksAtDepth_card_spread d ha hb
  have hSize : 2 * a.card ≤ 3 * b.card := by omega
  have hCoef : S + 1 ≤ 2 * S := by omega
  calc
    _ ≤ (S + 1) * a.card := (groups.blockSize_bounds S bounds a).2
    _ ≤ (2 * S) * a.card := Nat.mul_le_mul_right _ hCoef
    _ = S * (2 * a.card) := by ac_rfl
    _ ≤ S * (3 * b.card) := Nat.mul_le_mul_left _ hSize
    _ = 3 * (S * b.card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (groups.blockSize_bounds S bounds b).1

theorem blockSize_mono {a b : groups.Block} (h : a ⊆ b) : groups.blockSize a ≤ groups.blockSize b := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

/-- After four further levels, an active block has at most one quarter
as many colors as any earlier active block. -/
theorem active_size_after_four_levels (S : ℕ) (positive : 1 ≤ S)
    (bounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1) (d steps : ℕ)
    {a b : groups.Block} (ha : a ∈ groups.blocksAtDepth d)
    (hb : b ∈ groups.blocksAtDepth (d + 4 + steps)) (active : 2 ≤ b.card) :
    4 * groups.blockSize b ≤ groups.blockSize a := by
  obtain ⟨intermediate,hIntermediate,hbSub⟩ := groups.ancestor_at_depth (d + 4) steps hb
  obtain ⟨ancestor,hAncestor,hCard⟩ := groups.ancestor_four_levels d hIntermediate
  have hDiff := groups.blocksAtDepth_card_spread d hAncestor ha
  have hu := Finset.card_le_card hbSub
  have hCount : 8 * intermediate.card ≤ a.card := by omega
  have hCoef : S + 1 ≤ 2 * S := by omega
  calc
    _ ≤ 4 * groups.blockSize intermediate := Nat.mul_le_mul_left _ (groups.blockSize_mono hbSub)
    _ ≤ 4 * ((S + 1) * intermediate.card) := Nat.mul_le_mul_left _ (groups.blockSize_bounds S bounds _).2
    _ ≤ 4 * ((2 * S) * intermediate.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCoef)
    _ = S * (8 * intermediate.card) := by rw [show 8 = 4 * 2 by decide]; ac_rfl
    _ ≤ S * a.card := Nat.mul_le_mul_left _ hCount
    _ ≤ _ := (groups.blockSize_bounds S bounds _).1

end
end WeakTotalColoring.PaletteGroups
