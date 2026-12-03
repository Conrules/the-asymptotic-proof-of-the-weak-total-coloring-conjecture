import WeakTotalColoringMathlib.StarChainCounts
import Mathlib.Data.Finset.Image

namespace WeakTotalColoring.StarSegmentation

open OrderedLeaves

/-- A segment is identified by its ordered leaf indices. Equal segments
arising from different cuts are the same operation. -/
def intervalLeaves {n : Nat} (I : LeafInterval n) : List (Fin n) := List.ofFn I.index

theorem pathPieceIndex_le_leaf {n L : Nat} (offset : Fin L) (i : Fin n) :
    pathPieceIndex n L offset i.val ≤ i.val := by
  by_cases short : n ≤ L
  · simp [pathPieceIndex, short]
  · have h₁ : i.val ≤ i.val*L := by simpa using Nat.mul_le_mul_left i.val offset.pos
    have small : L-1-offset.val < L := by have := offset.isLt; omega
    simp only [pathPieceIndex, if_neg short]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul offset.pos).mpr
    calc
      _ < i.val+L := Nat.add_lt_add_left small _
      _ ≤ i.val*L+L := Nat.add_le_add_right h₁ _
      _ = _ := (Nat.succ_mul _ _).symm

theorem mem_intervalLeaves {n : Nat} (I : LeafInterval n) (v : Fin n) :
    v ∈ intervalLeaves I ↔ ∃ j, I.index j = v := by
  rw [intervalLeaves]
  exact List.mem_ofFn

theorem intervalLeaves_chain {n : Nat} (I : LeafInterval n) :
    IsArcChain (pathSuccessor (m := n)) (intervalLeaves I) := by
  intro j hj
  have last : j+1 < I.length := by simpa [intervalLeaves] using hj
  have first : j < I.length := by omega
  rw [List.getElem?_eq_getElem (by omega : j < (intervalLeaves I).length), List.getElem?_eq_getElem hj]
  simp only [intervalLeaves, List.getElem_ofFn, Option.bind_some]
  exact (pathSuccessor_eq_some (I.index ⟨j, first⟩) (I.index ⟨j+1, last⟩)).mpr
    (I.index_next ⟨j, first⟩ last)

theorem openedIntervalLeaves_chain {n : Nat} (opening : Fin n) (I : LeafInterval n) :
    IsArcChain (fun i => some (cycleNext i)) ((intervalLeaves I).map (restoreIndex opening)) := by
  intro j hj
  have last : j+1 < I.length := by simpa [intervalLeaves] using hj
  have first : j < I.length := by omega
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]
  simp only [List.getElem_map, intervalLeaves, List.getElem_ofFn, Option.bind_some, Option.some.injEq]
  have next := I.index_next ⟨j, first⟩ last
  have inside : (I.index ⟨j, first⟩).val+1 < n := next ▸ (I.index ⟨j+1, last⟩).isLt
  rw [cycleNext_restoreIndex opening _ inside]
  exact congrArg _ (Fin.ext next.symm)

def pathPieceLists (n L : Nat) (offset : Fin L) : Finset (List (Fin n)) :=
  ((Finset.range n).image (fun j => intervalLeaves (pathInterval n L offset j))).erase []

theorem mem_pathPieceLists {n L : Nat} (offset : Fin L) (xs : List (Fin n)) :
    xs ∈ pathPieceLists n L offset ↔ xs ≠ [] ∧
      ∃ j < n, intervalLeaves (pathInterval n L offset j) = xs := by
  simp only [pathPieceLists, Finset.mem_erase, Finset.mem_image, Finset.mem_range]

theorem pathPieceLists_length {n L : Nat} (offset : Fin L) (xs : List (Fin n))
    (piece : xs ∈ pathPieceLists n L offset) : xs.length ≤ L := by
  obtain ⟨_, j, _, rfl⟩ := (mem_pathPieceLists offset xs).mp piece
  simpa [intervalLeaves] using pathInterval_length_le n L offset j

theorem pathPieceLists_chain {n L : Nat} (offset : Fin L) (xs : List (Fin n))
    (piece : xs ∈ pathPieceLists n L offset) : IsArcChain pathSuccessor xs := by
  obtain ⟨_, j, _, rfl⟩ := (mem_pathPieceLists offset xs).mp piece
  exact intervalLeaves_chain _

theorem pathPieceLists_unique {n L : Nat} (offset : Fin L) (i : Fin n) :
    ∃! xs, xs ∈ pathPieceLists n L offset ∧ i ∈ xs := by
  let key := pathPieceIndex n L offset i.val
  let xs := intervalLeaves (pathInterval n L offset key)
  have keyLt : key < n := (pathPieceIndex_le_leaf offset i).trans_lt i.isLt
  have leaf : i ∈ xs := (mem_intervalLeaves _ i).mpr ((mem_pathInterval_iff offset key i).mpr rfl)
  have positive : xs ≠ [] := by intro eq; rw [eq] at leaf; exact List.not_mem_nil leaf
  refine ⟨xs, ⟨(mem_pathPieceLists offset xs).mpr ⟨positive, key, keyLt, rfl⟩, leaf⟩, ?_⟩
  intro ys hy
  obtain ⟨_, j, _, rfl⟩ := (mem_pathPieceLists offset ys).mp hy.1
  have eq := (mem_pathInterval_iff offset j i).mp ((mem_intervalLeaves _ i).mp hy.2)
  rw [← eq]

def cyclePieceLists {n L : Nat} (opening : Fin n) (offset : Fin L) : Finset (List (Fin n)) :=
  if n ≤ L then {List.finRange n} else
    (pathPieceLists n L offset).image (fun xs => xs.map (restoreIndex opening))

theorem cyclePieceLists_length {n L : Nat} (opening : Fin n) (offset : Fin L) (xs : List (Fin n))
    (piece : xs ∈ cyclePieceLists opening offset) : xs.length ≤ L := by
  by_cases short : n ≤ L
  · have eq : xs = List.finRange n := by simpa [cyclePieceLists, short] using piece
    simpa [eq] using short
  · obtain ⟨ys, before, rfl⟩ := Finset.mem_image.mp (by simpa [cyclePieceLists, short] using piece)
    simpa using pathPieceLists_length offset ys before

theorem cyclePieceLists_chain {n L : Nat} (opening : Fin n) (offset : Fin L) (xs : List (Fin n))
    (piece : xs ∈ cyclePieceLists opening offset) : IsArcChain (fun i => some (cycleNext i)) xs := by
  by_cases short : n ≤ L
  · have eq : xs = List.finRange n := by simpa [cyclePieceLists, short] using piece
    subst xs
    intro j hj
    have last : j+1 < n := by simpa using hj
    have first : j < n := by omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]
    simp only [List.getElem_finRange, Option.bind_some, Option.some.injEq]
    change cycleNext (⟨j, first⟩ : Fin n) = ⟨j+1, last⟩
    simp [cycleNext, last]
  · obtain ⟨ys, before, rfl⟩ := Finset.mem_image.mp (by simpa [cyclePieceLists, short] using piece)
    obtain ⟨_, j, _, rfl⟩ := (mem_pathPieceLists offset ys).mp before
    exact openedIntervalLeaves_chain opening _

theorem mem_restoreIndex_map {n : Nat} (opening x : Fin n) (xs : List (Fin n)) :
    x ∈ xs.map (restoreIndex opening) ↔ ⟨openedIndex opening x, openedIndex_lt opening x⟩ ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, atList, eq⟩
    have value := congrArg (openedIndex opening) eq
    rw [openedIndex_restoreIndex] at value
    have id : j = ⟨openedIndex opening x, openedIndex_lt opening x⟩ := Fin.ext value
    exact id ▸ atList
  · intro atList
    exact ⟨_, atList, restoreIndex_openedIndex opening x⟩

theorem cyclePieceLists_unique {n L : Nat} (opening : Fin n) (offset : Fin L) (i : Fin n) :
    ∃! xs, xs ∈ cyclePieceLists opening offset ∧ i ∈ xs := by
  by_cases short : n ≤ L
  · refine ⟨List.finRange n, ⟨by simp [cyclePieceLists, short], List.mem_finRange i⟩, ?_⟩
    intro ys hy
    simpa [cyclePieceLists, short] using hy.1
  · let j : Fin n := ⟨openedIndex opening i, openedIndex_lt opening i⟩
    obtain ⟨xs, ⟨piece, leaf⟩, unique⟩ := pathPieceLists_unique offset j
    refine ⟨xs.map (restoreIndex opening), ⟨?_, (mem_restoreIndex_map opening i xs).mpr leaf⟩, ?_⟩
    · rw [cyclePieceLists, if_neg short]
      exact Finset.mem_image.mpr ⟨xs, piece, rfl⟩
    · intro ys hy
      obtain ⟨before, old, rfl⟩ := Finset.mem_image.mp (by simpa [cyclePieceLists, short] using hy.1)
      rw [unique before ⟨old, (mem_restoreIndex_map opening i before).mp hy.2⟩]

theorem path_leaf_pair_in_piece_iff {n L : Nat} (offset : Fin L) (x y : Fin n) :
    (∃ xs ∈ pathPieceLists n L offset, x ∈ xs ∧ y ∈ xs) ↔
      pathPieceIndex n L offset y.val = pathPieceIndex n L offset x.val := by
  constructor
  · rintro ⟨xs, atPieces, atX, atY⟩
    obtain ⟨_, piece, _, rfl⟩ := (mem_pathPieceLists offset xs).mp atPieces
    exact ((mem_pathInterval_iff offset piece y).mp ((mem_intervalLeaves _ y).mp atY)).trans
      ((mem_pathInterval_iff offset piece x).mp ((mem_intervalLeaves _ x).mp atX)).symm
  · intro same
    obtain ⟨xs, ⟨atPieces, atX⟩, _⟩ := pathPieceLists_unique offset x
    obtain ⟨_, piece, j, rfl⟩ := (mem_pathPieceLists offset xs).mp atPieces
    refine ⟨_, atPieces, atX, (mem_intervalLeaves _ y).mpr ((mem_pathInterval_iff offset piece y).mpr ?_)⟩
    exact same.trans ((mem_pathInterval_iff offset piece x).mp ((mem_intervalLeaves _ x).mp atX))

theorem cycle_leaf_pair_in_piece_iff {n L : Nat} (opening : Fin n) (offset : Fin L) (x y : Fin n) :
    (∃ xs ∈ cyclePieceLists opening offset, x ∈ xs ∧ y ∈ xs) ↔
      cyclePieceIndex opening offset y = cyclePieceIndex opening offset x := by
  by_cases short : n ≤ L
  · simp only [cyclePieceIndex, pathPieceIndex, if_pos short, cyclePieceLists]
    exact ⟨fun _ => trivial, fun _ => ⟨List.finRange n, Finset.mem_singleton_self _, List.mem_finRange x, List.mem_finRange y⟩⟩
  · let x' : Fin n := ⟨openedIndex opening x, openedIndex_lt opening x⟩
    let y' : Fin n := ⟨openedIndex opening y, openedIndex_lt opening y⟩
    change _ ↔ pathPieceIndex n L offset y'.val = pathPieceIndex n L offset x'.val
    rw [cyclePieceLists, if_neg short, ← path_leaf_pair_in_piece_iff offset x' y']
    constructor
    · rintro ⟨xs, atPieces, atX, atY⟩
      obtain ⟨ys, piece, rfl⟩ := Finset.mem_image.mp atPieces
      exact ⟨ys, piece, (mem_restoreIndex_map opening x ys).mp atX, (mem_restoreIndex_map opening y ys).mp atY⟩
    · rintro ⟨ys, piece, atX, atY⟩
      exact ⟨_, Finset.mem_image.mpr ⟨ys, piece, rfl⟩, (mem_restoreIndex_map opening x ys).mpr atX,
        (mem_restoreIndex_map opening y ys).mpr atY⟩

end WeakTotalColoring.StarSegmentation
