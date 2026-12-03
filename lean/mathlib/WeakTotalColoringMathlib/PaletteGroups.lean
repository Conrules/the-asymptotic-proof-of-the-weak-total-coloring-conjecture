import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators

/-- A partition of a finite color palette, with each group indexed
internally by its size. -/
structure PaletteGroups (k : ℕ) where
  count : ℕ
  size : Fin count → ℕ
  color : (Σ i : Fin count, Fin (size i)) ≃ Fin k

namespace PaletteGroups

variable {k : ℕ} (groups : PaletteGroups k)

def groupOf (c : Fin k) : Fin groups.count := (groups.color.symm c).fst

def palette (i : Fin groups.count) : Finset (Fin k) :=
  Finset.univ.image (fun j : Fin (groups.size i) => groups.color ⟨i,j⟩)

theorem palette_card (i : Fin groups.count) : (groups.palette i).card = groups.size i := by
  have h : Function.Injective (fun j : Fin (groups.size i) => groups.color ⟨i,j⟩) := by
    intro a b hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp (groups.color.injective hab)).2
  rw [palette, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

theorem mem_palette (i : Fin groups.count) (c : Fin k) : c ∈ groups.palette i ↔ groups.groupOf c = i := by
  constructor
  · intro hc
    rw [palette] at hc
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
    rw [← hj, groupOf, Equiv.symm_apply_apply]
  · intro hc
    rcases h : groups.color.symm c with ⟨j,b⟩
    unfold groupOf at hc
    rw [h] at hc
    have hj : j = i := hc
    subst j
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
      (congrArg groups.color h.symm).trans (groups.color.apply_symm_apply c)⟩

theorem palettes_disjoint {i j : Fin groups.count} (hne : i ≠ j) : Disjoint (groups.palette i) (groups.palette j) := by
  apply Finset.disjoint_left.mpr
  intro c hi hj
  exact hne (((groups.mem_palette i c).mp hi).symm.trans ((groups.mem_palette j c).mp hj))

def blockSize (block : Finset (Fin groups.count)) : ℕ := ∑ i ∈ block, groups.size i

theorem blockSize_bounds (S : ℕ) (bounds : ∀ i, S ≤ groups.size i ∧ groups.size i ≤ S + 1)
    (block : Finset (Fin groups.count)) :
    S * block.card ≤ groups.blockSize block ∧ groups.blockSize block ≤ (S + 1) * block.card := by
  constructor
  · calc
      S * block.card = ∑ _ ∈ block, S := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (bounds i).1)
  · calc
      _ ≤ ∑ _ ∈ block, (S + 1) := Finset.sum_le_sum (fun i _ => (bounds i).2)
      _ = _ := by simp [Finset.sum_const, Nat.mul_comm]

private theorem sum_balanced_sizes {q S : ℕ} (large : Finset (Fin q)) :
    (∑ i : Fin q, (S + (if i ∈ large then 1 else 0))) = q * S + large.card := by
  rw [Finset.sum_add_distrib]
  have h : (∑ i : Fin q, (if i ∈ large then 1 else 0 : ℕ)) = large.card := by
    rw [← Finset.sum_filter]
    simp
  rw [h]
  simp [Finset.sum_const]

/-- Choose in advance the groups that receive one extra color. -/
def balanced (k S : ℕ) (large : Finset (Fin (k / S))) (count : large.card = k % S) : PaletteGroups k where
  count := k / S
  size i := S + if i ∈ large then 1 else 0
  color := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [sum_balanced_sizes large, count, Nat.mul_comm, Nat.div_add_mod])

theorem balanced_size (k S : ℕ) (large : Finset (Fin (k / S))) (count : large.card = k % S)
    (i : Fin (k / S)) :
    (balanced k S large count).size i = S ∨ (balanced k S large count).size i = S + 1 := by
  by_cases h : i ∈ large <;> simp [balanced, h]

theorem balanced_extra_count (k S : ℕ) (large : Finset (Fin (k / S))) (count : large.card = k % S) :
    ((Finset.univ : Finset (Fin (k / S))).filter (fun i => (balanced k S large count).size i = S + 1)).card = k % S := by
  have hEq : (Finset.univ : Finset (Fin (k / S))).filter (fun i => (balanced k S large count).size i = S + 1) = large := by
    ext i
    simp [balanced]
  rw [hEq]
  exact count

theorem exists_balanced (k S : ℕ) (positive : 0 < S) (large : S ≤ k / S) :
    ∃ groups : PaletteGroups k, groups.count = k / S ∧
      (∀ i, groups.size i = S ∨ groups.size i = S + 1) ∧
      (Finset.univ.filter (fun i => groups.size i = S + 1)).card < S := by
  have hCount : k % S ≤ (Finset.univ : Finset (Fin (k / S))).card := by
    simpa using (Nat.mod_lt k positive).le.trans large
  obtain ⟨extras, _, card⟩ := Finset.exists_subset_card_eq hCount
  refine ⟨balanced k S extras card, rfl, balanced_size k S extras card, ?_⟩
  exact (balanced_extra_count k S extras card).trans_lt (Nat.mod_lt _ positive)

end PaletteGroups
end
end WeakTotalColoring
