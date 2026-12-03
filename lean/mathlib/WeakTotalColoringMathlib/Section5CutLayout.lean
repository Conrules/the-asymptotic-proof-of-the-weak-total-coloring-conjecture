import WeakTotalColoring.NibbleLocality
import WeakTotalColoring.KempeComponents
import WeakTotalColoring.CoordinateRoundSelection
import WeakTotalColoringMathlib.Section5CutConcentration

namespace WeakTotalColoring.ColorCut

open FiniteProbability
open scoped Classical

noncomputable section

universe u

variable {n D : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag]

/-- The graph neighborhood with no repetitions. -/
def cutNeighbors (G : Graph (Fin n)) (v : Fin n) : List (Fin n) :=
  G.vertices.filter (G.adj v)

omit [DecidableEq Tag] in
theorem mem_cutNeighbors (G : Graph (Fin n)) (v x : Fin n) :
    x ∈ cutNeighbors G v ↔ G.Adj v x := by
  simp [cutNeighbors, Graph.Adj, G.mem_vertices]

/-- A tag selects a block or the sparse set. No tag selects the full neighborhood. -/
def cutSubset (G : Graph (Fin n)) (tag : Fin n → Tag) (v : Fin n) :
    Option Tag → List (Fin n)
  | none => cutNeighbors G v
  | some s => (cutNeighbors G v).filter fun x => decide (tag x = s)

theorem cutSubset_sublist (tag : Fin n → Tag) (v : Fin n) (piece : Option Tag) :
    (cutSubset G tag v piece).Sublist (cutNeighbors G v) := by
  cases piece <;> first | exact List.Sublist.refl _ | exact List.filter_sublist

theorem cutSubset_nodup (tag : Fin n → Tag) (v : Fin n) (piece : Option Tag) :
    (cutSubset G tag v piece).Nodup :=
  (cutSubset_sublist tag v piece).nodup (G.vertices_nodup.filter _)

theorem cutSubset_length_le (regular : G.Regular D) (tag : Fin n → Tag) (v : Fin n) (piece : Option Tag) :
    (cutSubset G tag v piece).length ≤ D :=
  (cutSubset_sublist tag v piece).length_le.trans (le_of_eq (regular v))

theorem cutSubset_eq_nil_of_absent (tag : Fin n → Tag) (v : Fin n) (s : Tag)
    (absent : s ∉ (cutNeighbors G v).map tag) :
    cutSubset G tag v (some s) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact absent (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩)

section Missing

variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)

/-- The sites in a list that miss this old color. -/
def cutMissingSites (xs : List (Fin n)) (c : Fin (D + 1)) : List (Fin n) :=
  xs.filter fun x => decide (old.missingColor regular x = c)

theorem cutMissingSites_le_of_sublist {xs ys : List (Fin n)} (subset : xs.Sublist ys)
    (c : Fin (D + 1)) :
    (cutMissingSites old regular xs c).length ≤ (cutMissingSites old regular ys c).length :=
  (subset.filter _).length_le

theorem testedSites_length_add_missing (xs : List (Fin n)) (c : Fin (D + 1)) :
    (testedSites old c xs).length + (cutMissingSites old regular xs c).length = xs.length := by
  classical
  have partition := (List.filter_append_perm (fun x => decide (HasColor old c x)) xs).length_eq
  rw [List.length_append] at partition
  have sites := congrArg List.length (testedSites_vertices old c xs)
  rw [List.length_map] at sites
  have miss : (xs.filter (fun x => !(decide (HasColor old c x)))) = cutMissingSites old regular xs c := by
    apply List.filter_congr
    intro x _
    by_cases eq : old.missingColor regular x = c
    · have absent : old.IsMissing x c := eq ▸ old.missingColor_isMissing regular x
      simp [eq, hasColor_iff_not_missing, absent]
    · have has : HasColor old c x := (hasColor_iff_not_missing old c x).mpr
        (fun absent => eq (old.eq_missingColor_of_isMissing regular absent).symm)
      simp [eq, has]
  rw [← sites, miss] at partition
  exact partition

/-- The neighbors whose missing color is present at the center. -/
def cutMissingAvailable (v : Fin n) : List (Fin n) :=
  (cutNeighbors G v).filter fun x => decide (old.missingColor regular x ≠ old.missingColor regular v)

private def headOfColor (v : Fin n) (c : Fin (D + 1)) : Fin n :=
  if h : HasColor old c v then Classical.choose h else v

private theorem cell_headOfColor {v : Fin n} {c : Fin (D + 1)} (present : HasColor old c v) :
    old.HeadCell v c (headOfColor old v c) := by
  rw [headOfColor, dif_pos present]
  exact Classical.choose_spec present

private theorem cell_of_available {v x : Fin n} (active : x ∈ cutMissingAvailable old regular v) :
    old.HeadCell v (old.missingColor regular x) (headOfColor old v (old.missingColor regular x)) := by
  apply cell_headOfColor
  exact (hasColor_iff_not_missing old _ v).mpr (fun no => (of_decide_eq_true (List.mem_filter.mp active).2 :
    old.missingColor regular x ≠ old.missingColor regular v) (old.eq_missingColor_of_isMissing regular no))

/-- Map each site to the head of its missing color at the center.
Repeated heads account for repeated colors, and colors absent at the
center contribute no site. -/
def cutMissingEnds (v : Fin n) : List (Fin n) :=
  (cutMissingAvailable old regular v).map fun x => headOfColor old v (old.missingColor regular x)

theorem cutMissingEnds_length_le (v : Fin n) : (cutMissingEnds old regular v).length ≤ D := by
  rw [cutMissingEnds, List.length_map]
  exact List.filter_sublist.length_le.trans (le_of_eq (regular v))

theorem cutMissingEnds_adj (v j : Fin n) (h : j ∈ cutMissingEnds old regular v) : G.Adj v j := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact (cell_of_available old regular hx).choose

theorem cutMissingEnds_count_le (K : Nat)
    (bound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    (v j : Fin n) : ((cutMissingEnds old regular v).filter (fun y => decide (y = j))).length ≤ K := by
  let f := fun x => headOfColor old v (old.missingColor regular x)
  let row := (cutMissingAvailable old regular v).filter fun x => decide (f x = j)
  change (((cutMissingAvailable old regular v).map f).filter (fun y => decide (y = j))).length ≤ K
  rw [List.filter_map, List.length_map]
  change row.length ≤ K
  by_cases empty : row = []
  · simp [empty]
  obtain ⟨x, hx⟩ : ∃ x, x ∈ row := by
    cases eq : row with
    | nil => exact False.elim (empty eq)
    | cons y ys => exact ⟨y, by exact List.mem_cons_self⟩
  have hxActive := (List.mem_filter.mp hx).1
  have hxHead : f x = j := of_decide_eq_true (List.mem_filter.mp hx).2
  have subset : row ⊆ cutMissingSites old regular (cutNeighbors G v) (old.missingColor regular x) := by
    intro y hy
    have hyActive := (List.mem_filter.mp hy).1
    have hyHead : f y = j := of_decide_eq_true (List.mem_filter.mp hy).2
    have ax : old.HeadCell v (old.missingColor regular x) j := hxHead ▸ cell_of_available old regular hxActive
    have ay : old.HeadCell v (old.missingColor regular y) j := hyHead ▸ cell_of_available old regular hyActive
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hyActive).1, decide_eq_true (old.headCell_unique_color ay ax)⟩
  have hn : row.Nodup := ((G.vertices_nodup.filter _).filter _).filter _
  exact (hn.length_le_of_subset subset).trans (bound _ _)

theorem cutMissingEnds_length_add_missing (v : Fin n) :
    (cutMissingEnds old regular v).length +
      (cutMissingSites old regular (cutNeighbors G v) (old.missingColor regular v)).length = D := by
  have perm := List.filter_append_perm (fun x => decide (old.missingColor regular x = old.missingColor regular v))
    (cutNeighbors G v)
  have parts := perm.length_eq
  rw [List.length_append] at parts
  have next : (cutNeighbors G v).filter (fun x => !(decide (old.missingColor regular x = old.missingColor regular v))) =
      cutMissingAvailable old regular v := by
    apply List.filter_congr
    intro x _
    by_cases eq : old.missingColor regular x = old.missingColor regular v <;> simp [eq]
  rw [next, show (cutNeighbors G v).length = D from regular v] at parts
  rw [cutMissingEnds, List.length_map, Nat.add_comm]
  exact parts

theorem starCount_cutMissingEnds_eq (v : Fin n) (bits : Fin n → Bool) :
    starCount v (cutMissingEnds old regular v) bits =
      ((cutNeighbors G v).filter (fun x => decide (∃ y, old.HeadCell v (old.missingColor regular x) y ∧
        bits v ≠ bits y))).length := by
  classical
  unfold starCount cutMissingEnds
  rw [List.filter_map, List.length_map]
  unfold cutMissingAvailable
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  by_cases present : old.missingColor regular x = old.missingColor regular v
  · have blocked : ¬ ∃ y, old.HeadCell v (old.missingColor regular x) y ∧ bits v ≠ bits y := by
      rintro ⟨y, ⟨h, eq⟩, _⟩
      exact old.missingColor_isMissing regular v y h (eq.trans present)
    rw [decide_eq_false blocked]
    simp [present]
  · have active : x ∈ cutMissingAvailable old regular v := List.mem_filter.mpr ⟨hx, decide_eq_true present⟩
    have cell := cell_of_available old regular active
    have iff : (∃ y, old.HeadCell v (old.missingColor regular x) y ∧ bits v ≠ bits y) ↔
        bits v ≠ bits (headOfColor old v (old.missingColor regular x)) := by
      constructor
      · rintro ⟨y, hy, hb⟩
        rw [← old.headCell_unique_head hy cell]
        exact hb
      · intro hb
        exact ⟨_, cell, hb⟩
    simp only [decide_not, present, decide_false, Bool.not_false, Bool.and_true, Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    simpa only [bne_iff_ne, decide_eq_true_eq] using iff.symm

end Missing

/-- A test is located at a vertex. Its kind is the missing-color star,
the crossing count for a tagged neighborhood, or its fixed-color count. -/
abbrev CutTest (n D : Nat) (Tag : Type u) := Fin n × Option (Option Tag × Option (Fin (D + 1)))

private def pieces (G : Graph (Fin n)) (tag : Fin n → Tag) (v : Fin n) : List (Option Tag) :=
  none :: ((cutNeighbors G v).map tag).toFinset.toList.map some

private def cutKinds (G : Graph (Fin n)) (D : Nat) (tag : Fin n → Tag) (v : Fin n) :
    List (Option (Option Tag × Option (Fin (D + 1)))) :=
  none :: (pieces G tag v).flatMap (fun a => (none :: (List.finRange (D + 1)).map some).map
    (fun c => some (a,c)))

def testsAt (G : Graph (Fin n)) (D : Nat) (tag : Fin n → Tag) (v : Fin n) :
    List (CutTest n D Tag) :=
  (cutKinds G D tag v).map (v, ·)

def section5Tests (G : Graph (Fin n)) (D : Nat) (tag : Fin n → Tag) :
    List (CutTest n D Tag) :=
  G.vertices.flatMap (testsAt G D tag)

theorem testsAt_length (regular : G.Regular D) (tag : Fin n → Tag) (v : Fin n) :
    (testsAt G D tag v).length ≤ 1 + (D + 1) * (D + 2) := by
  have len : (pieces G tag v).length ≤ D + 1 := by
    unfold pieces
    simp only [List.length_cons, List.length_map, Finset.length_toList]
    have h := List.toFinset_card_le ((cutNeighbors G v).map tag)
    rw [List.length_map, show (cutNeighbors G v).length = D from regular v] at h
    omega
  have cap := Nibble.flatMap_length_le (pieces G tag v)
    (fun a => (none :: (List.finRange (D + 1)).map some).map (fun c => some (a,c))) (D + 2)
    (fun _ _ => by simp)
  unfold testsAt cutKinds
  rw [List.length_map, List.length_cons]
  simpa only [Nat.add_comm] using Nat.add_le_add_left (cap.trans (Nat.mul_le_mul_right _ len)) 1

private theorem nodup_none_some {A : Type _} (xs : List A) (nd : xs.Nodup) :
    (none :: xs.map some).Nodup := by
  simp only [List.nodup_cons]
  refine ⟨by simp, List.pairwise_map.mpr (nd.imp fun neq eq => neq (Option.some.inj eq))⟩

private theorem pieces_nodup (tag : Fin n → Tag) (v : Fin n) : (pieces G tag v).Nodup :=
  nodup_none_some _ (Finset.nodup_toList _)

private theorem cutKinds_nodup (tag : Fin n → Tag) (v : Fin n) : (cutKinds G D tag v).Nodup := by
  have cols := nodup_none_some (List.finRange (D + 1)) (List.nodup_finRange _)
  have nd : ((pieces G tag v).flatMap (fun a => (none :: (List.finRange (D + 1)).map some).map (a, ·))).Nodup :=
    CoordinateKempeMixing.flatMap_pairs_nodup _ _ (pieces_nodup tag v) cols
  simpa only [cutKinds, List.map_flatMap, List.map_map, Function.comp_def] using nodup_none_some _ nd

theorem section5Tests_nodup (tag : Fin n → Tag) : (section5Tests G D tag).Nodup := by
  have go (vertices : List (Fin n)) (nd : vertices.Nodup) :
      (vertices.flatMap (testsAt G D tag)).Nodup := by
    induction vertices with
    | nil => simp
    | cons v vs ih =>
      have h := List.nodup_cons.mp nd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨List.pairwise_map.mpr ((cutKinds_nodup (D := D) tag v).imp
        (fun ne eq => ne (congrArg Prod.snd eq))), ih h.2, ?_⟩
      intro a ha b hb eq
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨l, _, equal⟩ := List.mem_map.mp hb
      have equalRoot : w = v := congrArg Prod.fst (equal.trans eq.symm)
      exact h.1 (equalRoot ▸ hw)
  exact go G.vertices G.vertices_nodup

theorem mem_testsAt_of_mem_section5Tests (tag : Fin n → Tag) {t : CutTest n D Tag}
    (ht : t ∈ section5Tests G D tag) : t ∈ testsAt G D tag t.1 := by
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp ht
  obtain ⟨l, _, equal⟩ := List.mem_map.mp hw
  exact (congrArg Prod.fst equal) ▸ hw

theorem missingTest_mem (tag : Fin n → Tag) (v : Fin n) :
    (v, none) ∈ section5Tests G D tag := by
  apply List.mem_flatMap.mpr
  exact ⟨v, G.mem_vertices v, List.mem_map.mpr ⟨none, List.mem_cons_self, rfl⟩⟩

theorem regularTest_mem (tag : Fin n → Tag) (v : Fin n) (piece : Option Tag) (c : Option (Fin (D + 1)))
    (present : ∀ s, piece = some s → s ∈ (cutNeighbors G v).map tag) :
    (v, some (piece,c)) ∈ section5Tests G D tag := by
  have hp : piece ∈ pieces G tag v := by
    cases piece with
    | none => exact List.mem_cons_self
    | some s =>
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (List.mem_toFinset.mpr (present s rfl)), rfl⟩
  have hc : c ∈ none :: (List.finRange (D + 1)).map some := by
    cases c <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨v, G.mem_vertices v, List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ ?_, rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨piece, hp, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

end

end WeakTotalColoring.ColorCut

