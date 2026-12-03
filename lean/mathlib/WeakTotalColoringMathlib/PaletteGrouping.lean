import WeakTotalColoringMathlib.PaletteDepthStep

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open PaletteAveraging

universe u

variable {k : ℕ} (groups : PaletteGroups k)

theorem colorFiber_parentOf {D : ℕ} (palettes : PaletteGroups (D+1)) (d : ℕ) (p : palettes.Parent d) :
    colorFiber (palettes.parentOf d) p = palettes.parentPalette d p := by
  ext c
  rw [mem_colorFiber, palettes.mem_parentPalette]

theorem parentPalette_zero (p : groups.Parent 0) : groups.parentPalette 0 p = Finset.univ := by
  have h : p.val = Finset.univ := Finset.mem_singleton.mp (Finset.mem_filter.mp p.property).1
  ext c
  rw [parentPalette, groups.mem_blockColors, h]
  simp

theorem sizeAt_zero {D : ℕ} (palettes : PaletteGroups (D+1)) (p : palettes.Parent 0) :
    parentSizeAt palettes 0 p = ((D+1 : ℕ) : ℝ) := by
  rw [parentSizeAt, palettes.parentPalette_zero]
  simp

private theorem terminal_singleton_mem (g : Fin groups.count) :
    {g} ∈ groups.parentBlocks groups.count := by
  obtain ⟨b,hb,hg⟩ := groups.group_mem_at_depth groups.count g
  let p : groups.Parent groups.count := ⟨b,Finset.mem_filter.mpr ⟨hb,⟨g,hg⟩⟩⟩
  have h : b.card = 1 := groups.terminal_card p
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have hEq : g = i := Finset.mem_singleton.mp (hi ▸ hg)
  simpa only [hEq, ← hi] using p.property

def terminalParent : Fin groups.count ≃ groups.Parent groups.count :=
  Equiv.ofBijective (fun g => ⟨{g},groups.terminal_singleton_mem g⟩) (by
    constructor
    · intro a b h
      have hEq : ({a} : groups.Block) = {b} := congrArg Subtype.val h
      exact Finset.mem_singleton.mp (hEq ▸ Finset.mem_singleton_self a)
    · intro p
      obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (groups.terminal_card p)
      exact ⟨g, Subtype.ext hg.symm⟩)

theorem parentPalette_terminal (g : Fin groups.count) :
    groups.parentPalette groups.count (groups.terminalParent g) = groups.palette g := by
  ext c
  rw [parentPalette, groups.mem_blockColors, groups.mem_palette]
  exact Finset.mem_singleton

theorem parentOf_terminal (c : Fin k) :
    groups.parentOf groups.count c = groups.terminalParent (groups.groupOf c) := by
  refine (groups.mem_parentPalette _ _ _).mp ?_
  exact (groups.parentPalette_terminal _).symm ▸ (groups.mem_palette _ _).mpr rfl

variable {V : Type u} {G : Graph V} [DecidableEq V] {D : ℕ}
    (regular : G.Regular D) (palettes : PaletteGroups (D+1))
    (current : EdgeColoring G (Fin (D+1)))

private theorem normalizedLinear_eq (d : ℕ) (b : Bool) (x : V) :
    let p := palettes.parentOf d (current.missingColor regular x)
    let colors := palettes.parentPalette d p
    normalizedLinearAt regular palettes current d b x =
      if b then (neighborCount current regular colors x : ℝ) / parentSizeAt palettes d p
      else (codegreeSum current regular colors x : ℝ) / ((D : ℝ)*parentSizeAt palettes d p) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, normalizedLinearAt, DepthAverages.normalizedLinearBefore,
      splitWeights, codegreeWeight_mass_eq, palettes.colorFiber_parentOf, div_div]
    rfl
  · simp only [if_true, normalizedLinearAt, DepthAverages.normalizedLinearBefore,
      splitWeights, adjacencyWeight_mass_eq, palettes.colorFiber_parentOf]
    rfl

private theorem normalizedPairs_eq (d : ℕ) (x : V) :
    normalizedPairsAt regular palettes current d x =
      ∑ p : palettes.Parent d, ((orderedLeafPairs current regular (palettes.parentPalette d p) x).card : ℝ) /
        ((D : ℝ)*parentSizeAt palettes d p) := by
  unfold normalizedPairsAt
  rw [parentPairMass_eq_group_sum]
  simp [palettes.colorFiber_parentOf]

private theorem initial_bounds (large : 20000000 ≤ D) :
    DepthBounds regular palettes current 0 (1/(10000000:ℝ)) := by
  have hD : 1 ≤ D := by omega
  have hDr : (20000000 : ℝ) ≤ D := by exact_mod_cast large
  have hPos : 0 < (D : ℝ) := by linarith only [hDr]
  have hD1 : 0 < (D : ℝ)+1 := by positivity
  let base := palettes.parentOf 0 (0 : Fin (D+1))
  have hBase (p : palettes.Parent 0) : p = base := by
    apply Subtype.ext
    exact (Finset.mem_singleton.mp (Finset.mem_filter.mp p.property).1).trans
      (Finset.mem_singleton.mp (Finset.mem_filter.mp base.property).1).symm
  let _ : Unique (palettes.Parent 0) := ⟨⟨base⟩, hBase⟩
  have hCodeg (x : V) : normalizedLinearAt regular palettes current 0 false x =
      ((D : ℝ)-1)/((D : ℝ)+1) := by
    rw [normalizedLinear_eq]
    simp only [Bool.false_eq_true, if_false, palettes.parentPalette_zero, sizeAt_zero,
      codegreeSum_univ, Nat.cast_mul, Nat.cast_sub hD, Nat.cast_one, Nat.cast_add]
    field_simp
  have hNeigh (x : V) : normalizedLinearAt regular palettes current 0 true x =
      (D : ℝ)/((D : ℝ)+1) := by
    rw [normalizedLinear_eq]
    simp [palettes.parentPalette_zero, sizeAt_zero, neighborCount_univ]
  have hPair (x : V) : normalizedPairsAt regular palettes current 0 x =
      ((D : ℝ)-1)/((D : ℝ)+1) := by
    rw [normalizedPairs_eq, Fintype.sum_unique]
    simp only [palettes.parentPalette_zero, sizeAt_zero, orderedLeafPairs_card,
      neighborCount_univ, Nat.cast_mul, Nat.cast_sub hD, Nat.cast_one, Nat.cast_add]
    field_simp
  have hLow : 1 - 1/(10000000:ℝ) ≤ ((D : ℝ)-1)/((D : ℝ)+1) := by
    apply (le_div_iff₀ hD1).mpr
    linarith only [hDr]
  have hHigh₁ : ((D : ℝ)-1)/((D : ℝ)+1) ≤ 1+1/(10000000:ℝ) := by
    apply (div_le_iff₀ hD1).mpr
    linarith only [hDr]
  have hHigh₂ : (D : ℝ)/((D : ℝ)+1) ≤ 1+1/(10000000:ℝ) := by
    apply (div_le_iff₀ hD1).mpr
    linarith only [hDr]
  exact ⟨fun x => by rw [hCodeg]; exact hLow,
    fun b x => by cases b <;> [rw [hCodeg]; rw [hNeigh]] <;> assumption,
    fun x => by rw [hPair]; exact hHigh₁⟩

include current in
private theorem exists_coloring_at_depth (S : ℕ) (large : 2^160 ≤ S)
    (sizes : ∀ i, S ≤ palettes.size i ∧ palettes.size i ≤ S+1) (hD : 20000000 ≤ D) (d : ℕ) :
    ∃ final : EdgeColoring G (Fin (D+1)),
      DepthBounds regular palettes final d (1/(10000000:ℝ) + ∑ t ∈ Finset.range d, palettes.depthBudget t) := by
  induction d with
  | zero =>
    refine ⟨current, ?_⟩
    simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using initial_bounds regular palettes current hD
  | succ d ih =>
    obtain ⟨mid,hMid⟩ := ih
    have hErr := palettes.sum_depthBudget_le S large sizes d
    have hBound : 1/(10000000:ℝ) + ∑ t ∈ Finset.range d, palettes.depthBudget t ≤ 1 := by
      linarith only [hErr]
    obtain ⟨final,hFinal⟩ := exists_depth_step regular palettes S large sizes (by omega) d mid _ hBound hMid
    refine ⟨final, ?_⟩
    rwa [Finset.sum_range_succ, ← add_assoc]

/-- The fixed-size color groups can be balanced simultaneously for the
three statistics used in the subsequent within-group construction. -/
structure GroupedColoringBounds (error : ℝ) : Prop where
  codegree_lower : ∀ g x, palettes.groupOf (current.missingColor regular x) = g →
    (1-error) * (palettes.size g : ℝ) * D ≤ (codegreeSum current regular (palettes.palette g) x : ℝ)
  codegree_upper : ∀ g x, palettes.groupOf (current.missingColor regular x) = g →
    (codegreeSum current regular (palettes.palette g) x : ℝ) ≤ (1+error) * (palettes.size g : ℝ) * D
  neighbor_upper : ∀ g x, palettes.groupOf (current.missingColor regular x) = g →
    (neighborCount current regular (palettes.palette g) x : ℝ) ≤ (1+error) * (palettes.size g : ℝ)
  pairs_upper : ∀ x, (∑ g : Fin palettes.count,
    ((orderedLeafPairs current regular (palettes.palette g) x).card : ℝ) / (palettes.size g : ℝ)) ≤
      (1+error) * D

private theorem normalized_terminal (b : Bool) (g : Fin palettes.count) (x : V)
    (h : palettes.groupOf (current.missingColor regular x) = g) :
    normalizedLinearAt regular palettes current palettes.count b x =
      if b then (neighborCount current regular (palettes.palette g) x : ℝ) / (palettes.size g : ℝ)
      else (codegreeSum current regular (palettes.palette g) x : ℝ) / ((D : ℝ)*(palettes.size g : ℝ)) := by
  rw [normalizedLinear_eq]
  simp only [palettes.parentOf_terminal, h, palettes.parentPalette_terminal, parentSizeAt, palettes.palette_card]

private theorem normalized_pairs_terminal (x : V) :
    normalizedPairsAt regular palettes current palettes.count x =
      (∑ g : Fin palettes.count, ((orderedLeafPairs current regular (palettes.palette g) x).card : ℝ) /
        (palettes.size g : ℝ)) / (D : ℝ) := by
  rw [normalizedPairs_eq, ← Equiv.sum_comp palettes.terminalParent]
  simp only [palettes.parentPalette_terminal, parentSizeAt, palettes.palette_card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_inv_rev, mul_assoc]

include current in
/-- The bounds of the color-group lemma used by the subsequent construction.
The specified groups may have either size `S` or `S+1`. -/
theorem exists_grouped_coloring (S : ℕ) (large : 2^160 ≤ S)
    (sizes : ∀ i, S ≤ palettes.size i ∧ palettes.size i ≤ S+1) (hD : 20000000 ≤ D) :
    ∃ final : EdgeColoring G (Fin (D+1)),
      GroupedColoringBounds regular palettes final (1/(100000:ℝ)) := by
  obtain ⟨final, hFinal⟩ := exists_coloring_at_depth regular palettes current S large sizes hD palettes.count
  let e := 1/(10000000:ℝ) + ∑ t ∈ Finset.range palettes.count, palettes.depthBudget t
  have hSmall : e ≤ 1/(100000:ℝ) := by
    unfold e
    linarith only [palettes.sum_depthBudget_le S large sizes palettes.count]
  have dPos : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have sizePos (g : Fin palettes.count) : 0 < (palettes.size g : ℝ) := by
    exact_mod_cast (show 0 < palettes.size g from (by decide : 0 < 2^160).trans_le (large.trans (sizes g).1))
  refine ⟨final, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro g x hg
    have h := hFinal.codegree_lower x
    rw [normalized_terminal regular palettes final false g x hg] at h
    simp only [Bool.false_eq_true, if_false] at h
    have h' := (le_div_iff₀ (mul_pos dPos (sizePos g))).mp
      ((show 1 - 1/(100000:ℝ) ≤ 1 - e by linarith only [hSmall]).trans h)
    simpa only [mul_comm (D : ℝ) (palettes.size g : ℝ), ← mul_assoc] using h'
  · intro g x hg
    have h := hFinal.linear_upper false x
    rw [normalized_terminal regular palettes final false g x hg] at h
    simp only [Bool.false_eq_true, if_false] at h
    have h' := (div_le_iff₀ (mul_pos dPos (sizePos g))).mp
      (h.trans (show 1 + e ≤ 1 + 1/(100000:ℝ) by linarith only [hSmall]))
    simpa only [mul_comm (D : ℝ) (palettes.size g : ℝ), ← mul_assoc] using h'
  · intro g x hg
    have h := hFinal.linear_upper true x
    rw [normalized_terminal regular palettes final true g x hg] at h
    simp only [if_true] at h
    exact (div_le_iff₀ (sizePos g)).mp
      (h.trans (show 1 + e ≤ 1 + 1/(100000:ℝ) by linarith only [hSmall]))
  · intro x
    have h := hFinal.pairs_upper x
    rw [normalized_pairs_terminal] at h
    exact (div_le_iff₀ dPos).mp
      (h.trans (show 1 + e ≤ 1 + 1/(100000:ℝ) by linarith only [hSmall]))

include current in
/-- Produce the balanced palette as well as the coloring when the group
sizes have not been specified in advance. -/
theorem exists_balanced_grouped_coloring (S : ℕ) (large : 2^160 ≤ S)
    (room : S ≤ (D+1)/S) (hD : 20000000 ≤ D) :
    ∃ groups : PaletteGroups (D+1), ∃ final : EdgeColoring G (Fin (D+1)),
      groups.count = (D+1)/S ∧
      (∀ i, groups.size i = S ∨ groups.size i = S+1) ∧
      (Finset.univ.filter (fun i => groups.size i = S+1)).card < S ∧
      GroupedColoringBounds regular groups final (1/(100000:ℝ)) := by
  have hS : 0 < S := (by decide : 0 < 2^160).trans_le large
  obtain ⟨groups,hCount,hSize,hExtras⟩ := exists_balanced (D+1) S hS room
  have sizes (i : Fin groups.count) : S ≤ groups.size i ∧ groups.size i ≤ S+1 := by
    rcases hSize i with h | h <;> omega
  obtain ⟨final,hFinal⟩ := exists_grouped_coloring regular groups current S large sizes hD
  exact ⟨groups,final,hCount,hSize,hExtras,hFinal⟩

end
end WeakTotalColoring.PaletteGroups
