import WeakTotalColoringMathlib.PaletteDepthLayout
import WeakTotalColoringMathlib.PaletteSplitScales

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open PaletteAveraging

variable {k : ℕ} (groups : PaletteGroups k)

def minimumActiveSize (d : ℕ) : ℕ :=
  if h : (groups.activeSizes d).Nonempty then (groups.activeSizes d).min' h else 0

theorem minimumActiveSize_mem {d : ℕ} (h : (groups.activeSizes d).Nonempty) :
    groups.minimumActiveSize d ∈ groups.activeSizes d := by
  rw [minimumActiveSize, dif_pos h]
  exact Finset.min'_mem _ _

theorem minimumActiveSize_le {d a : ℕ} (h : a ∈ groups.activeSizes d) :
    groups.minimumActiveSize d ≤ a := by
  rw [minimumActiveSize, dif_pos ⟨a,h⟩]
  exact Finset.min'_le _ _ h

theorem minimumActiveSize_bounds (S : ℕ) (pos : 1 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1)
    {d : ℕ} (h : (groups.activeSizes d).Nonempty) :
    S ≤ groups.minimumActiveSize d ∧ groups.minimumActiveSize d ≤ k := by
  have hm := groups.minimumActiveSize_mem h
  obtain ⟨p,hp,hCard⟩ := (groups.mem_activeSizes_iff d _).mp hm
  refine ⟨(groups.active_parent_size_bounds d S pos sizes _ hm
    (fun _ h => groups.minimumActiveSize_le h) p hp).1, ?_⟩
  rw [← hCard]
  exact (groups.parentPalette d p).card_le_univ.trans_eq (Fintype.card_fin _)

def activeBand (d : ℕ) : ℕ := (groups.minimumActiveSize d).log2 - 160

def depthBudget (d : ℕ) : ℝ :=
  if (groups.activeSizes d).Nonempty then splitDepthBudget (groups.activeBand d) else 0

theorem depthBudget_nonneg (d : ℕ) : 0 ≤ groups.depthBudget d := by
  unfold depthBudget
  split
  · exact splitDepthBudget_nonneg _
  · exact le_rfl

theorem activeBand_bounds {d : ℕ} (large : 2^160 ≤ groups.minimumActiveSize d) :
    2^(160+groups.activeBand d) ≤ groups.minimumActiveSize d ∧
      groups.minimumActiveSize d < 2^(161+groups.activeBand d) := by
  let s := groups.minimumActiveSize d
  have hPos : s ≠ 0 := Nat.ne_of_gt ((by decide : 0 < 2^160).trans_le large)
  have hLog : 160 ≤ s.log2 := (Nat.le_log2 hPos).mpr large
  have hEq : 160+groups.activeBand d = s.log2 := by
    change 160+(s.log2-160) = s.log2
    omega
  refine ⟨hEq ▸ Nat.log2_self_le hPos, ?_⟩
  have hEq' : 161+groups.activeBand d = s.log2+1 := by omega
  rw [hEq']
  exact Nat.lt_log2_self

/-- Each dyadic size band is used by at most four consecutive depth slots. -/
private theorem activeBand_separation (S : ℕ) (large : 2^160 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1)
    {a b : ℕ} (ha : (groups.activeSizes a).Nonempty) (hb : (groups.activeSizes b).Nonempty)
    (hBand : groups.activeBand a = groups.activeBand b) : b < a+4 := by
  by_contra! hGe
  have hS : 1 ≤ S := (by decide : 1 ≤ 2^160).trans large
  obtain ⟨p,_,hp⟩ := (groups.mem_activeSizes_iff a _).mp (groups.minimumActiveSize_mem ha)
  obtain ⟨q,hqActive,hq⟩ := (groups.mem_activeSizes_iff b _).mp (groups.minimumActiveSize_mem hb)
  rw [parentPalette, groups.blockColors_card] at hp hq
  have qMem : q.val ∈ groups.blocksAtDepth (a+4+(b-(a+4))) := by
    rw [show a+4+(b-(a+4)) = b by omega]
    exact (Finset.mem_filter.mp q.property).1
  have hSmall := groups.active_size_after_four_levels S hS sizes a (b-(a+4))
    (Finset.mem_filter.mp p.property).1 qMem hqActive
  rw [hp,hq] at hSmall
  have hA := groups.activeBand_bounds (large.trans (groups.minimumActiveSize_bounds S hS sizes ha).1)
  have hB := groups.activeBand_bounds (large.trans (groups.minimumActiveSize_bounds S hS sizes hb).1)
  rw [← hBand] at hB
  rw [show 161+groups.activeBand a = (160+groups.activeBand a)+1 by omega, pow_succ] at hA
  omega

theorem sum_depthBudget_le (S : ℕ) (large : 2^160 ≤ S)
    (sizes : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S+1) (n : ℕ) :
    (∑ d ∈ Finset.range n, groups.depthBudget d) ≤ (4 : ℝ) / 1000000000 := by
  let active := (Finset.range n).filter (fun d => (groups.activeSizes d).Nonempty)
  let bands := active.image groups.activeBand
  have hFiber (j : ℕ) : (active.filter (fun d => groups.activeBand d = j)).card ≤ 4 := by
    let fiber := active.filter (fun d => groups.activeBand d = j)
    by_cases h : fiber.Nonempty
    · let first := fiber.min' h
      have hIn : first ∈ fiber := Finset.min'_mem _ _
      have hActive : (groups.activeSizes first).Nonempty :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hIn).1).2
      have hMap (d : ℕ) (hd : d ∈ fiber) : d-first ∈ Finset.range 4 := by
        have hDActive : (groups.activeSizes d).Nonempty :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
        have hSame := (Finset.mem_filter.mp hIn).2.trans (Finset.mem_filter.mp hd).2.symm
        have hRange := groups.activeBand_separation S large sizes hActive hDActive hSame
        exact Finset.mem_range.mpr (by omega)
      have hInj : (fiber : Set ℕ).InjOn (fun d => d-first) := by
        intro a ha b hb hEq
        have ha' : first ≤ a := Finset.min'_le _ _ ha
        have hb' : first ≤ b := Finset.min'_le _ _ hb
        change a-first = b-first at hEq
        omega
      simpa only [Finset.card_range] using
        (Finset.card_le_card_of_injOn (fun d => d-first) hMap hInj)
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      change fiber.card ≤ 4
      rw [hEmpty, Finset.card_empty]
      omega
  have hBandBound : bands ⊆ Finset.range (k.log2+1) := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hj
    have hS : 1 ≤ S := (by decide : 1 ≤ 2^160).trans large
    have hActive := (Finset.mem_filter.mp hd).2
    have hSize := groups.minimumActiveSize_bounds S hS sizes hActive
    have hPos : groups.minimumActiveSize d ≠ 0 := by omega
    have hK : k ≠ 0 := by omega
    have hLog := (Nat.le_log2 hK).mpr ((Nat.log2_self_le hPos).trans hSize.2)
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Nat.lt_succ_of_le hLog))
  calc
    _ = ∑ d ∈ active, splitDepthBudget (groups.activeBand d) := by
      unfold depthBudget active
      rw [Finset.sum_filter]
    _ = ∑ j ∈ bands, ∑ _d ∈ active with groups.activeBand _d = j, splitDepthBudget j :=
      (Finset.sum_fiberwise_of_maps_to' (fun _ hd => Finset.mem_image_of_mem _ hd) _).symm
    _ ≤ ∑ j ∈ bands, 4 * splitDepthBudget j := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFiber j) (splitDepthBudget_nonneg j)
    _ ≤ ∑ j ∈ Finset.range (k.log2+1), 4 * splitDepthBudget j :=
      Finset.sum_le_sum_of_subset_of_nonneg hBandBound (fun j _ _ => by
        exact mul_nonneg (by norm_num) (splitDepthBudget_nonneg j))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [sum_splitDepthBudget_le (k.log2+1)]

/-- Taking as many binary split depths as there are requested groups
suffices to reach individual groups. -/
theorem block_card_le (d : ℕ) {block : groups.Block} (h : block ∈ groups.blocksAtDepth d) :
    block.card ≤ max 1 (groups.count-d) := by
  induction d generalizing block with
  | zero =>
    rw [Nat.sub_zero]
    exact block.card_le_univ.trans (by simp)
  | succ d ih =>
    obtain ⟨p,hp,_,hChild⟩ := groups.child_subset_and_card h
    have hParent := ih hp
    omega

theorem terminal_card (p : groups.Parent groups.count) : p.val.card = 1 := by
  obtain ⟨hBlock,hNonempty⟩ := Finset.mem_filter.mp p.property
  have h := groups.block_card_le groups.count hBlock
  have hPos := Finset.card_pos.mpr hNonempty
  simp only [Nat.sub_self, max_eq_left (Nat.zero_le 1)] at h
  omega

end
end WeakTotalColoring.PaletteGroups
