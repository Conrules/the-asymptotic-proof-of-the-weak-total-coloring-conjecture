import WeakTotalColoring.StarSegmentation

namespace WeakTotalColoring.StarSegmentation

/-- An interval of leaf indices for a piece of an ordered path. -/
structure LeafInterval (n : Nat) where
  start : Nat
  stop : Nat
  start_le_stop : start ≤ stop
  stop_le : stop ≤ n

namespace LeafInterval

variable {n : Nat} (I : LeafInterval n)

def length : Nat := I.stop - I.start

def index (i : Fin I.length) : Fin n :=
  ⟨I.start+i.val, by have := I.start_le_stop; have := I.stop_le; have := i.isLt; unfold length at *; omega⟩

theorem index_injective {a b : Fin I.length} (same : I.index a = I.index b) : a = b :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val same))

theorem exists_index_iff (i : Fin n) :
    (∃ j, I.index j = i) ↔ I.start ≤ i.val ∧ i.val < I.stop := by
  constructor
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    have hI := I.start_le_stop
    unfold length at hj
    exact ⟨Nat.le_add_right _ _, by change I.start+j.val < I.stop; omega⟩
  · rintro ⟨lower, upper⟩
    let j : Fin I.length := ⟨i.val-I.start, by unfold length; omega⟩
    refine ⟨j, Fin.ext ?_⟩
    change I.start+(i.val-I.start) = i.val
    omega

theorem index_next (i : Fin I.length) (hi : i.val+1 < I.length) :
    (I.index ⟨i.val+1, hi⟩).val = (I.index i).val+1 := by simp [index, Nat.add_assoc]

end LeafInterval

/-- The interval whose leaves have the given residue-cut piece number.
For short paths only piece zero is used. -/
def pathInterval (n L : Nat) (offset : Fin L) (piece : Nat) : LeafInterval n :=
  if n ≤ L then
    ⟨0, if piece = 0 then n else 0, Nat.zero_le _, by split <;> omega⟩
  else
    let shift := L-1-offset.val
    ⟨min n (piece*L-shift), min n ((piece+1)*L-shift),
      by
        have hProd : piece*L ≤ (piece+1)*L := Nat.mul_le_mul_right L (Nat.le_succ piece)
        have h := Nat.sub_le_sub_right hProd shift
        omega,
      Nat.min_le_left _ _⟩

theorem mem_pathInterval_iff {n L : Nat} (offset : Fin L) (piece : Nat) (i : Fin n) :
    (∃ j, (pathInterval n L offset piece).index j = i) ↔ pathPieceIndex n L offset i.val = piece := by
  rw [LeafInterval.exists_index_iff]
  by_cases short : n ≤ L
  · by_cases isZero : piece = 0
    · simp [pathInterval, pathPieceIndex, short, isZero, i.isLt]
    · simp [pathInterval, pathPieceIndex, short, isZero, Ne.symm isZero]
  · let shift := L-1-offset.val
    have shiftL : shift < L := by have := offset.isLt; dsimp [shift]; omega
    have upperL : L ≤ (piece+1)*L := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have iLt := i.isLt
    simp only [pathInterval, pathPieceIndex, if_neg short]
    change (min n (piece*L-shift) ≤ i.val ∧ i.val < min n ((piece+1)*L-shift)) ↔ (i.val+shift)/L = piece
    rw [show (i.val+shift)/L = piece ↔ piece ≤ (i.val+shift)/L ∧ (i.val+shift)/L < piece+1 by omega,
      Nat.div_lt_iff_lt_mul offset.pos, Nat.le_div_iff_mul_le offset.pos]
    omega

theorem pathInterval_length_le (n L : Nat) (offset : Fin L) (piece : Nat) :
    (pathInterval n L offset piece).length ≤ L := by
  by_cases short : n ≤ L
  · unfold LeafInterval.length
    simp only [pathInterval, if_pos short, Nat.sub_zero]
    split <;> omega
  · let shift := L-1-offset.val
    have width : (piece+1)*L-shift ≤ (piece*L-shift)+L := by rw [Nat.succ_mul]; omega
    unfold LeafInterval.length
    simp only [pathInterval, if_neg short]
    change min n ((piece+1)*L-shift) - min n (piece*L-shift) ≤ L
    omega

theorem pathInterval_length_pos_of_pieceIndex {n L : Nat} (offset : Fin L) (i : Fin n) :
    0 < (pathInterval n L offset (pathPieceIndex n L offset i.val)).length := by
  obtain ⟨j, _⟩ := (mem_pathInterval_iff offset (pathPieceIndex n L offset i.val) i).mpr rfl
  exact Nat.zero_lt_of_lt j.isLt

theorem pathInterval_adjacent_iff {n L : Nat} (offset : Fin L) (piece : Nat) (arc : Fin (n-1)) :
    (∃ (j : Fin (pathInterval n L offset piece).length) (_hj : j.val+1 < (pathInterval n L offset piece).length),
      ((pathInterval n L offset piece).index j).val = arc.val) ↔
    pathPieceIndex n L offset arc.val = piece ∧ pathCut n L offset arc = false := by
  let I := pathInterval n L offset piece
  let x : Fin n := ⟨arc.val, by have := arc.isLt; omega⟩
  let y : Fin n := ⟨arc.val+1, by have := arc.isLt; omega⟩
  have pair : x.val+1 = y.val := rfl
  have leads : (∃ (j : Fin I.length) (hj : j.val+1 < I.length), (I.index j).val = arc.val) ↔
      ((∃ j, I.index j = x) ∧ (∃ j, I.index j = y)) := by
    constructor
    · rintro ⟨j, hj, eq⟩
      exact ⟨⟨j, Fin.ext eq⟩, ⟨⟨j.val+1,hj⟩, Fin.ext ((I.index_next j hj).trans (congrArg (·+1) eq))⟩⟩
    · rintro ⟨⟨j, first⟩, ⟨j', second⟩⟩
      have h₁ : I.start+j.val = x.val := congrArg Fin.val first
      have h₂ : I.start+j'.val = y.val := congrArg Fin.val second
      exact ⟨j, by have := j'.isLt; omega, h₁⟩
  rw [leads, mem_pathInterval_iff, mem_pathInterval_iff]
  change (pathPieceIndex n L offset arc.val = piece ∧ pathPieceIndex n L offset (arc.val+1) = piece) ↔ _
  have uncut : pathCut n L offset arc = false ↔
      pathPieceIndex n L offset (arc.val+1) = pathPieceIndex n L offset arc.val := by
    exact Bool.eq_false_iff.trans
      ((not_congr (pathCut_iff_piece_change n L offset arc)).trans Classical.not_not)
  rw [uncut]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a, b.trans a.symm⟩
  · rintro ⟨a,b⟩
    exact ⟨a, b.trans a⟩

end WeakTotalColoring.StarSegmentation
