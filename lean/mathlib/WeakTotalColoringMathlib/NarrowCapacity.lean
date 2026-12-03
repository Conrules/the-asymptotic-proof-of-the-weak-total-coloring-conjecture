import WeakTotalColoringMathlib.NarrowCells
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

omit [DecidableEq C] [DecidableEq B] in
theorem eligible_color_mem {b : B} {c : Cell V C} (h : c ∈ L.eligible old early b) :
    c.2 ∈ L.narrowColors b :=
  ((L.mem_raw old b c).mp ((L.mem_eligible old early b c).mp h).1).2.1

omit [DecidableEq C] [DecidableEq B] in
theorem row_filter_card_le (b : B) (x : V) :
    ((L.eligible old early b).filter (fun c => c.1 = x)).card ≤ (L.narrowColors b).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro c hc
    exact L.eligible_color_mem old early (Finset.mem_filter.mp hc).1
  · intro a ha c hc eq
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm) eq

omit [DecidableEq C] [DecidableEq B] in
theorem head_filter_card_le (b : B) (x : V) :
    ((L.eligible old early b).filter (fun c => head old c = some x)).card ≤ (L.narrowColors b).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro c hc
    exact L.eligible_color_mem old early (Finset.mem_filter.mp hc).1
  · intro a ha c hc eq
    have first := (head_eq_some old a x).mp (Finset.mem_filter.mp ha).2
    have second := (head_eq_some old c x).mp (Finset.mem_filter.mp hc).2
    exact Prod.ext (old.headCell_unique_row (eq ▸ first) second) eq

omit [DecidableEq B] in
theorem endpoint_filter_card_le (b : B) (x : V) :
    ((L.eligible old early b).filter (fun c => x ∈ endpoints old c)).card ≤ 2*(L.narrowColors b).card := by
  have eq : (L.eligible old early b).filter (fun c => x ∈ endpoints old c) =
      ((L.eligible old early b).filter (fun c => c.1 = x)) ∪
        ((L.eligible old early b).filter (fun c => head old c = some x)) := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_union,mem_endpoints]
    constructor
    · rintro ⟨listed,row | he⟩
      · exact .inl ⟨listed,row.symm⟩
      · exact .inr ⟨listed,he⟩
    · rintro (⟨listed,row⟩ | ⟨listed,he⟩)
      · exact ⟨listed,.inl row.symm⟩
      · exact ⟨listed,.inr he⟩
  rw [eq]
  have bound := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (L.row_filter_card_le old early b x) (L.head_filter_card_le old early b x))
  omega

omit [DecidableEq B] in
/-- One fixed narrow cell excludes at most one column of choices and
at most two row/head incidences per vertex it uses. -/
theorem incompatible_card_le (b : B) (fixed : Cell V C) {width : ℕ}
    (column : ((L.eligible old early b).filter (fun c => c.2 = fixed.2)).card ≤ width) :
    ((L.eligible old early b).filter (fun c => ¬ Compatible old c fixed)).card ≤
      width + 4*(L.narrowColors b).card := by
  let sameColor := (L.eligible old early b).filter (fun c => c.2 = fixed.2)
  let hit (x : V) := (L.eligible old early b).filter (fun c => x ∈ endpoints old c)
  have subset : (L.eligible old early b).filter (fun c => ¬ Compatible old c fixed) ⊆
      sameColor ∪ (endpoints old fixed).biUnion hit := by
    intro c hc
    obtain ⟨listed,blocked⟩ := Finset.mem_filter.mp hc
    by_cases color : c.2 = fixed.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨listed,color⟩)
    · have overlap : ¬ Disjoint (endpoints old c) (endpoints old fixed) :=
        fun h => blocked ⟨color,h⟩
      obtain ⟨x,hc,hf⟩ := Finset.not_disjoint_iff.mp overlap
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hf,Finset.mem_filter.mpr ⟨listed,hc⟩⟩)
  have hHits : ((endpoints old fixed).biUnion hit).card ≤ 4*(L.narrowColors b).card := by
    calc
      _ ≤ ∑ x ∈ endpoints old fixed, (hit x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ endpoints old fixed, 2*(L.narrowColors b).card :=
        Finset.sum_le_sum (fun x _ => L.endpoint_filter_card_le old early b x)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        change (endpoints old fixed).card * (2*(L.narrowColors b).card) ≤ _
        exact (Nat.mul_le_mul_right _ (endpoints_card_le_two old fixed)).trans_eq (by omega)
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add column hHits))

structure Capacity where
  width : B → ℕ
  minimum : B → ℕ
  positive : ∀ b, 0 < L.need b → 0 < minimum b
  column : ∀ b d, ((L.eligible old early b).filter (fun c => c.2 = d)).card ≤ width b
  ample : ∀ b, 0 < L.need b →
    minimum b + L.need b * (width b + 4*(L.narrowColors b).card) ≤ (L.eligible old early b).card

def availableAt (picked : Finset L.Slot) (choice : L.Slot → Cell V C) (j : L.Slot) : Finset (Cell V C) :=
  (L.eligible old early j.1).filter (fun c => ∀ k ∈ picked, k.1 = j.1 → Compatible old c (choice k))

omit [DecidableEq C] in
theorem mem_availableAt (picked : Finset L.Slot) (choice : L.Slot → Cell V C) (j : L.Slot) (c : Cell V C) :
    c ∈ L.availableAt old early picked choice j ↔ c ∈ L.eligible old early j.1 ∧
      ∀ k ∈ picked, k.1 = j.1 → Compatible old c (choice k) := Finset.mem_filter

omit [DecidableEq V] [DecidableEq C] in
private theorem card_slots_at_le (picked : Finset L.Slot) (b : B) :
    (picked.filter (fun j => j.1 = b)).card ≤ L.need b := by
  rw [← Finset.card_range (L.need b)]
  apply Finset.card_le_card_of_injOn (fun j : L.Slot => j.2.val)
  · intro j hj
    have hEq := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (hEq ▸ j.2.isLt)
  · intro j hj k hk eq
    obtain ⟨b₁,i⟩ := j
    obtain ⟨b₂,j⟩ := k
    have h₁ : b₁ = b := (Finset.mem_filter.mp hj).2
    have h₂ : b₂ = b := (Finset.mem_filter.mp hk).2
    subst b₁
    subst b₂
    exact congrArg (Sigma.mk b) (Fin.ext eq)

theorem availableAt_card_ge (cap : L.Capacity old early) (picked : Finset L.Slot)
    (choice : L.Slot → Cell V C) (j : L.Slot) :
    cap.minimum j.1 ≤ (L.availableAt old early picked choice j).card := by
  let localSlots := picked.filter (fun k => k.1 = j.1)
  let allowed := L.eligible old early j.1
  let good (c : Cell V C) := ∀ k ∈ picked, k.1 = j.1 → Compatible old c (choice k)
  let blocked (k : L.Slot) := allowed.filter (fun c => ¬ Compatible old c (choice k))
  have hSub : allowed.filter (fun c => ¬ good c) ⊆ localSlots.biUnion blocked := by
    intro c hc
    obtain ⟨listed,bad⟩ := Finset.mem_filter.mp hc
    by_contra hNo
    exact bad (fun k hk eq => by
      by_contra wrong
      exact hNo (Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,eq⟩,Finset.mem_filter.mpr ⟨listed,wrong⟩⟩))
  have hBad : (allowed.filter (fun c => ¬ good c)).card ≤
      L.need j.1 * (cap.width j.1 + 4*(L.narrowColors j.1).card) := by
    calc
      _ ≤ ∑ k ∈ localSlots, (blocked k).card :=
        (Finset.card_le_card hSub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ localSlots, (cap.width j.1 + 4*(L.narrowColors j.1).card) := by
        apply Finset.sum_le_sum
        intro k _
        exact L.incompatible_card_le old early j.1 (choice k) (cap.column j.1 (choice k).2)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (L.card_slots_at_le picked j.1)
  have hSize := cap.ample j.1 (Nat.zero_lt_of_lt j.2.isLt)
  change cap.minimum j.1 + L.need j.1 * (cap.width j.1 + 4*(L.narrowColors j.1).card) ≤ allowed.card at hSize
  have hEq := Finset.card_filter_add_card_filter_not (s := allowed) good
  change cap.minimum j.1 ≤ (allowed.filter good).card
  omega

end
end WeakTotalColoring.NarrowCells.Layout
