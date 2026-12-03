import WeakTotalColoring.KempeComponents
import WeakTotalColoringMathlib.StarReserveOccurrences

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical BigOperators
open StarCandidateSlots StarTrialLayout

namespace EdgeColoring

variable {V : Type u} {C : Type v} {G : Graph V} (old : EdgeColoring G C)
    (missing : V → C) (palette : Finset C)

def paletteNeighbors (x : V) : Finset V :=
  G.vertices.toFinset.filter (fun v => ∃ h : G.Adj v x, old.color v x h ∈ palette)

theorem mem_paletteNeighbors (x v : V) :
    v ∈ old.paletteNeighbors palette x ↔ ∃ h : G.Adj v x, old.color v x h ∈ palette := by
  simp [paletteNeighbors, G.mem_vertices]

def reserveCenters (cap : ℕ) (x : V) : Finset V :=
  (old.paletteNeighbors palette x).filter (fun v => missing v ≠ missing x ∧
    (ReserveTargetTests.missingRow (G := G) missing v (missing x)).length ≤ cap)

theorem mem_reserveCenters (cap : ℕ) (x v : V) :
    v ∈ old.reserveCenters missing palette cap x ↔
      (∃ h : G.Adj v x, old.color v x h ∈ palette) ∧ missing v ≠ missing x ∧
        (ReserveTargetTests.missingRow (G := G) missing v (missing x)).length ≤ cap := by
  simp only [reserveCenters, Finset.mem_filter, old.mem_paletteNeighbors]

private def centerIndex (cap : ℕ) (x : V) :
    {v // v ∈ old.reserveCenters missing palette cap x} ≃ Fin (old.reserveCenters missing palette cap x).card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

private def centerAt (cap : ℕ) (x : V) (i : Fin (old.reserveCenters missing palette cap x).card) : V :=
  ((old.centerIndex missing palette cap x).symm i).val

private theorem centerAt_mem (cap : ℕ) (x : V) (i : Fin (old.reserveCenters missing palette cap x).card) :
    old.centerAt missing palette cap x i ∈ old.reserveCenters missing palette cap x :=
  ((old.centerIndex missing palette cap x).symm i).property

private theorem target_adj_at (cap : ℕ) (x : V) (i : Fin (old.reserveCenters missing palette cap x).card) :
    G.Adj (old.centerAt missing palette cap x i) x :=
  Classical.choose ((old.mem_reserveCenters missing palette cap x _).mp (old.centerAt_mem missing palette cap x i)).1

private theorem eligible_terminal_exists (cap : ℕ)
    (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c)
    (x : V) (i : Fin (old.reserveCenters missing palette cap x).card) :
    ∃ y, ∃ h : G.Adj (old.centerAt missing palette cap x i) y,
      old.color (old.centerAt missing palette cap x i) y h = missing x := by
  have he := ((old.mem_reserveCenters missing palette cap x _).mp (old.centerAt_mem missing palette cap x i)).2.1
  obtain ⟨y, hy, hC, _⟩ := old.unique_neighbor_of_not_missing (present _ _ he.symm)
  exact ⟨y, hy, hC⟩

/-- Enumerate all the reserve centers satisfying the palette and local
missing-color conditions, and use the unique shifted-color edge. -/
def reservePool (cap : ℕ) (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c) :
    ReserveGeometry old missing G.vertices.length where
  count i := (old.reserveCenters missing palette cap (G.vertexIndex.symm i)).card
  target := G.vertexIndex.symm
  center i j := old.centerAt missing palette cap (G.vertexIndex.symm i) j
  terminal i j := Classical.choose (old.eligible_terminal_exists missing palette cap present (G.vertexIndex.symm i) j)
  target_adj i j := old.target_adj_at missing palette cap (G.vertexIndex.symm i) j
  terminal_adj i j := Classical.choose
    (Classical.choose_spec (old.eligible_terminal_exists missing palette cap present (G.vertexIndex.symm i) j))
  shifted i j := Classical.choose_spec
    (Classical.choose_spec (old.eligible_terminal_exists missing palette cap present (G.vertexIndex.symm i) j))
  center_injective := by
    intro i j l he
    apply (old.centerIndex missing palette cap (G.vertexIndex.symm i)).symm.injective
    exact Subtype.ext he

theorem reservePool_target_bijective (cap : ℕ) (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c) :
    Function.Bijective (old.reservePool missing palette cap present).target := G.vertexIndex.symm.bijective

theorem reservePool_smallMissing (cap : ℕ) (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c)
    (o : (old.reservePool missing palette cap present).options.Choice) :
    let base := old.reservePool missing palette cap present
    (ReserveTargetTests.missingRow (G := G) missing (base.center o.1 o.2) (missing (base.target o.1))).length ≤ cap :=
  ((old.mem_reserveCenters missing palette cap _ _).mp (old.centerAt_mem missing palette cap _ _)).2.2

theorem reservePool_color_in_palette (cap : ℕ) (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c)
    (t : Fin G.vertices.length) (i : Fin ((old.reservePool missing palette cap present).count t)) :
    (old.reservePool missing palette cap present).options.color t i ∈ palette := by
  obtain ⟨h, hColor⟩ := ((old.mem_reserveCenters missing palette cap _ _).mp
    (old.centerAt_mem missing palette cap (G.vertexIndex.symm t) i)).1
  exact hColor

/-- Every color of the reserve palette present at the target supplies
a distinct neighboring center. -/
theorem paletteNeighbors_card_ge (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c) (x : V) :
    palette.card ≤ (old.paletteNeighbors palette x).card + 1 := by
  let neighbor (c : C) :=
    if h : c ≠ missing x then Classical.choose (old.unique_neighbor_of_not_missing (present x c h)) else x
  have neighbor_spec (c : C) (h : c ≠ missing x) :
      ∃ a : G.Adj x (neighbor c), old.color x (neighbor c) a = c := by
    unfold neighbor
    rw [dif_pos h]
    obtain ⟨a, hc, _⟩ := Classical.choose_spec (old.unique_neighbor_of_not_missing (present x c h))
    exact ⟨a, hc⟩
  have hCount : (palette.erase (missing x)).card ≤ (old.paletteNeighbors palette x).card := by
    apply Finset.card_le_card_of_injOn neighbor
    · intro c hc
      obtain ⟨h, hPal⟩ := Finset.mem_erase.mp hc
      obtain ⟨a, ha⟩ := neighbor_spec c h
      apply (old.mem_paletteNeighbors palette x _).mpr
      refine ⟨G.adj_symm a, ?_⟩
      rwa [← old.symm _ _ a, ha]
    · intro c hc b hb eq
      obtain ⟨ac, hC⟩ := neighbor_spec c (Finset.mem_erase.mp hc).1
      obtain ⟨ab, hB⟩ := neighbor_spec b (Finset.mem_erase.mp hb).1
      have hColor {y z : V} (e : y = z) (a : G.Adj x y) (b : G.Adj x z) :
          old.color x y a = old.color x z b := by
        subst z
        rfl
      exact hC.symm.trans ((hColor eq ac ab).trans hB)
  have hCover : palette ⊆ insert (missing x) (palette.erase (missing x)) := by
    intro c hc
    by_cases h : c = missing x
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h,hc⟩))
  exact ((Finset.card_le_card hCover).trans (Finset.card_insert_le _ _)).trans
    (Nat.add_le_add_right hCount 1)

private def crowdedNeighbors (cap : ℕ) (x : V) : Finset V :=
  (neighbors G x).filter (fun v => cap < (ReserveTargetTests.missingRow (G := G) missing v (missing x)).length)

theorem crowdedNeighbors_count_le (cap : ℕ) (x : V) :
    ((crowdedNeighbors (G := G) missing cap x).card : ℝ) * cap ≤
      ∑ v ∈ neighbors G x, (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : ℕ) : ℝ) := by
  let S := crowdedNeighbors (G := G) missing cap x
  let f (v : V) : ℝ := (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : ℕ) : ℝ)
  change (S.card : ℝ) * cap ≤ ∑ v ∈ neighbors G x, f v
  calc
    _ = ∑ _ ∈ S, (cap : ℝ) := by simp [Finset.sum_const]
    _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum (fun v hv => by
      have h : cap < (ReserveTargetTests.missingRow (G := G) missing v (missing x)).length :=
        (Finset.mem_filter.mp hv).2
      change (cap : ℝ) ≤ (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : ℕ) : ℝ)
      exact_mod_cast (show cap ≤ (ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 by omega))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => Nat.cast_nonneg _)

/-- The palette condition loses at most one absent color. Excluding centers
with the same missing color and centers with too many targets gives the
reserve-row lower bound stated in §11. -/
theorem reserveCenters_card_ge (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c)
    (D : ℝ) (hPalette : D / 10000 ≤ (palette.card : ℝ) + 1) (x : V)
    (hSame : ((ReserveTargetTests.missingRow (G := G) missing x (missing x)).length : ℝ) + 2 ≤ D / 40000)
    (hLoad : (∑ v ∈ neighbors G x,
      (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length - 1 : ℕ) : ℝ)) ≤ (1001 / 1000) * D) :
    D / 20000 ≤ ((old.reserveCenters missing palette 80000 x).card : ℝ) := by
  let S := old.reserveCenters missing palette 80000 x
  let A := (ReserveTargetTests.missingRow (G := G) missing x (missing x)).toFinset
  let B := crowdedNeighbors (G := G) missing 80000 x
  have hCover : old.paletteNeighbors palette x ⊆ S ∪ A ∪ B := by
    intro v hv
    have hOld := (old.mem_paletteNeighbors palette x v).mp hv
    obtain ⟨adj, _⟩ := hOld
    by_cases hMissing : missing v = missing x
    · apply Finset.mem_union_left B
      apply Finset.mem_union_right S
      exact List.mem_toFinset.mpr ((ReserveTargetTests.mem_missingRow missing x (missing x) v).mpr
        ⟨G.adj_symm adj,hMissing⟩)
    · by_cases hSmall : (ReserveTargetTests.missingRow (G := G) missing v (missing x)).length ≤ 80000
      · exact Finset.mem_union_left B (Finset.mem_union_left A
          (Finset.mem_filter.mpr ⟨hv,hMissing,hSmall⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨(mem_neighbors G x v).mpr (G.adj_symm adj), Nat.lt_of_not_ge hSmall⟩)
  have hCount : (old.paletteNeighbors palette x).card ≤ S.card + A.card + B.card := by
    exact ((Finset.card_le_card hCover).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hCountR : ((old.paletteNeighbors palette x).card : ℝ) ≤ (S.card : ℝ) + A.card + B.card := by
    exact_mod_cast hCount
  have hPalR : (palette.card : ℝ) ≤ ((old.paletteNeighbors palette x).card : ℝ) + 1 := by
    exact_mod_cast old.paletteNeighbors_card_ge missing palette present x
  have hAR : (A.card : ℝ) ≤ ((ReserveTargetTests.missingRow (G := G) missing x (missing x)).length : ℝ) := by
    exact_mod_cast List.toFinset_card_le (ReserveTargetTests.missingRow (G := G) missing x (missing x))
  have hBR := (crowdedNeighbors_count_le (G := G) missing 80000 x).trans hLoad
  change (B.card : ℝ) * 80000 ≤ _ at hBR
  change D / 20000 ≤ (S.card : ℝ)
  linarith only [hPalette, hSame, hCountR, hPalR, hAR, hBR]

end EdgeColoring
end
end WeakTotalColoring
