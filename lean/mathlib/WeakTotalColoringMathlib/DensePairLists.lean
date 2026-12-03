import WeakTotalColoringMathlib.GraphFinsets
import WeakTotalColoring.KempeComponents
import WeakTotalColoring.Rainbow
import Mathlib.Data.Fintype.Card

namespace WeakTotalColoring.DenseAssignments

open GraphFinsets
open scoped Classical
noncomputable section

universe u v
variable {V : Type u} {G : Graph V} [DecidableEq V] {C : Type v} [DecidableEq C]

/-- Old colors whose proper edge from `x` has a blocked head. -/
def colorsAtBlockedHeads (old : EdgeColoring G C) (x : V) (blocked : Finset V) : Finset C :=
  ((neighbors G x ∩ blocked).attach).image fun y =>
    old.color x y.1 ((mem_neighbors G x y.1).mp (Finset.mem_inter.mp y.2).1)

theorem mem_colorsAtBlockedHeads (old : EdgeColoring G C) (x : V) (blocked : Finset V) (c : C) :
    c ∈ colorsAtBlockedHeads old x blocked ↔ ∃ y ∈ blocked, old.HeadCell x c y := by
  constructor
  · intro hc
    obtain ⟨y, _, color⟩ := Finset.mem_image.mp hc
    obtain ⟨inNeighbors, blocked⟩ := Finset.mem_inter.mp y.2
    exact ⟨y, blocked, (mem_neighbors G x y).mp inNeighbors, color⟩
  · rintro ⟨y, inBlocked, edge, color⟩
    let atHead : ↥(neighbors G x ∩ blocked) :=
      ⟨y, Finset.mem_inter.mpr ⟨(mem_neighbors G x y).mpr edge, inBlocked⟩⟩
    exact Finset.mem_image.mpr ⟨atHead, Finset.mem_attach _ _, color⟩

theorem blocked_colors_card_le (old : EdgeColoring G C) (x : V) (blocked : Finset V) :
    (colorsAtBlockedHeads old x blocked).card ≤ blocked.card := by
  unfold colorsAtBlockedHeads
  exact Finset.card_image_le.trans (by
    rw [Finset.card_attach]
    exact Finset.card_le_card Finset.inter_subset_right)

variable {D : Nat} (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)

def pairSourceBans (T blocked : Finset V) (x : V) : Finset (Fin (D+1)) :=
  insert (old.missingColor regular x) (colorsAtBlockedHeads old x ((neighbors G x \ T) ∪ blocked))

def pairCandidates (T blocked : Finset V) (x y : V) (forbidden : Finset (Fin (D+1))) :
    Finset (Fin (D+1)) :=
  Finset.univ \ (forbidden ∪ (pairSourceBans old regular T blocked x ∪ pairSourceBans old regular T blocked y))

theorem pairSourceBans_card (T blocked : Finset V) (x : V) :
    (pairSourceBans old regular T blocked x).card ≤ (neighbors G x \ T).card + blocked.card + 1 := by
  unfold pairSourceBans
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right ((blocked_colors_card_le _ _ _).trans (Finset.card_union_le _ _)) 1

theorem pairCandidate_card (T blocked : Finset V) (x y : V) (forbidden : Finset (Fin (D+1))) :
    D + 1 ≤ (pairCandidates old regular T blocked x y forbidden).card + forbidden.card +
      (neighbors G x \ T).card + (neighbors G y \ T).card + 2*(blocked.card+1) := by
  let bans := forbidden ∪ (pairSourceBans old regular T blocked x ∪ pairSourceBans old regular T blocked y)
  have size : (pairCandidates old regular T blocked x y forbidden).card + bans.card = D+1 := by
    unfold pairCandidates
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bans)).trans (by simp)
  have blockedTotal := (Finset.card_union_le forbidden _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (pairSourceBans_card old regular T blocked x)
        (pairSourceBans_card old regular T blocked y))) _)
  change bans.card ≤ _ at blockedTotal
  omega

theorem head_of_not_banned (T blocked : Finset V) (x : V) (c : Fin (D+1))
    (allowed : c ∉ pairSourceBans old regular T blocked x) :
    ∃ head ∈ T, head ∉ blocked ∧ old.HeadCell x c head := by
  have present : ¬old.IsMissing x c := by
    intro absent
    exact allowed (Finset.mem_insert.mpr (.inl (old.eq_missingColor_of_isMissing regular absent)))
  obtain ⟨head, edge, color, _⟩ := old.unique_neighbor_of_not_missing present
  have good : head ∉ (neighbors G x \ T) ∪ blocked := by
    intro hb
    exact allowed (Finset.mem_insert_of_mem ((mem_colorsAtBlockedHeads old x _ c).mpr ⟨head,hb,edge,color⟩))
  have inBlock : head ∈ T := by
    by_contra missing
    exact good (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(mem_neighbors G x head).mpr edge,missing⟩))
  exact ⟨head,inBlock,fun hb => good (Finset.mem_union_right _ hb),edge,color⟩

/-- Each remaining pair color produces two distinct usable internal heads. -/
theorem pairCandidate_heads (T blocked : Finset V) (x y : V) (different : x ≠ y)
    (forbidden : Finset (Fin (D+1))) {c : Fin (D+1)}
    (candidate : c ∈ pairCandidates old regular T blocked x y forbidden) :
    c ∉ forbidden ∧ ∃ h k, h ∈ T ∧ k ∈ T ∧ h ∉ blocked ∧ k ∉ blocked ∧
      h ≠ k ∧ old.HeadCell x c h ∧ old.HeadCell y c k := by
  have good := (Finset.mem_sdiff.mp candidate).2
  obtain ⟨h, hT, hClear, hx⟩ := head_of_not_banned old regular T blocked x c
    (fun blocked => good (Finset.mem_union_right _ (Finset.mem_union_left _ blocked)))
  obtain ⟨k, kT, kClear, hy⟩ := head_of_not_banned old regular T blocked y c
    (fun blocked => good (Finset.mem_union_right _ (Finset.mem_union_right _ blocked)))
  exact ⟨fun bad => good (Finset.mem_union_left _ bad), h,k,hT,kT,hClear,kClear,
    fun eq => different (old.headCell_unique_row hx (eq ▸ hy)), hx,hy⟩

end
end WeakTotalColoring.DenseAssignments
