import WeakTotalColoring.Recoloring
import WeakTotalColoring.StarIntervals

namespace WeakTotalColoring.StarSegmentation

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}
variable {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop} {n : Nat}

/-- Leaf order and color equations of one component of the directed star. -/
structure OrderedLeaves (old : EdgeColoring G C) (missing : V → C) (ordinary : C → Prop) (n : Nat) where
  center : V
  leaf : Fin n → V
  adjacent : ∀ i, G.Adj center (leaf i)
  distinct : ∀ {i j}, leaf i = leaf j → i = j

namespace OrderedLeaves

variable (s : OrderedLeaves old missing ordinary n)

def positionColor (i : Fin n) : C :=
  old.color s.center (s.leaf i) (s.adjacent i)

def AllowsArc (i j : Fin n) : Prop :=
  s.positionColor j = missing (s.leaf i) ∧ ordinary (s.positionColor i)

def IsPath : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n), s.AllowsArc i ⟨i.val+1, hi⟩

def IsCycle : Prop :=
  ∀ i, s.AllowsArc i (cycleNext i)

private theorem cycleNext_val (i : Fin n) :
    (cycleNext i).val = if i.val+1 < n then i.val+1 else 0 := by
  unfold cycleNext
  split <;> rfl

theorem cycleNext_injective {i j : Fin n} (eq : cycleNext i = cycleNext j) : i = j := by
  apply Fin.ext
  have eq' := congrArg Fin.val eq
  rw [cycleNext_val, cycleNext_val] at eq'
  have iLt := i.isLt
  have jLt := j.isLt
  split at eq' <;> split at eq' <;> omega

def openCycle (opening : Fin n) : OrderedLeaves old missing ordinary n where
  center := s.center
  leaf i := s.leaf (restoreIndex opening i)
  adjacent i := s.adjacent (restoreIndex opening i)
  distinct same := restoreIndex_injective opening (s.distinct same)

theorem openCycle_isPath (opening : Fin n) (valid : s.IsCycle) : (s.openCycle opening).IsPath := by
  intro i h
  have atArc := valid (restoreIndex opening i)
  rw [cycleNext_restoreIndex opening i h] at atArc
  exact atArc

def pathSuccessor {m : Nat} (i : Fin m) : Option (Fin m) :=
  if hi : i.val+1 < m then some ⟨i.val+1, hi⟩ else none

theorem pathSuccessor_eq_none {m : Nat} (i : Fin m) : pathSuccessor i = none ↔ i.val+1 = m := by
  unfold pathSuccessor
  have iLt := i.isLt
  split <;> simp_all <;> omega

theorem pathSuccessor_eq_some {m : Nat} (i j : Fin m) : pathSuccessor i = some j ↔ j.val = i.val+1 := by
  unfold pathSuccessor
  have jLt := j.isLt
  split
  · simp only [Option.some.injEq, Fin.ext_iff]
    exact eq_comm
  · simp
    omega

/-- Build a path operation from a contiguous interval of an actual arc
component. Ordinary leaves are its targets. -/
noncomputable def intervalOperation (path : s.IsPath) (I : LeafInterval n) : StarOperation old missing where
  center := s.center
  size := I.length
  leaf i := s.leaf (I.index i)
  leaf_adj i := s.adjacent _
  leaf_injective same := I.index_injective (s.distinct same)
  next := pathSuccessor
  next_injective := by
    intro i j k hi hj
    have eqA := (pathSuccessor_eq_some i k).mp hi
    have eqB := (pathSuccessor_eq_some j k).mp hj
    exact Fin.ext (by omega)
  isTarget i := ordinary (s.positionColor (I.index i))
  internal_target := by
    intro i j hit
    have edge := (pathSuccessor_eq_some i j).mp hit
    have eq : (I.index j).val = (I.index i).val+1 := by
      change I.start+j.val = I.start+i.val+1
      omega
    have bound : (I.index i).val+1 < n := eq ▸ (I.index j).isLt
    exact (path (I.index i) bound).2
  shifted_color := by
    intro i j hit
    have edge := (pathSuccessor_eq_some i j).mp hit
    have eq : (I.index j).val = (I.index i).val+1 := by
      change I.start+j.val = I.start+i.val+1
      omega
    have bound : (I.index i).val+1 < n := eq ▸ (I.index j).isLt
    have target : I.index j = (⟨(I.index i).val+1, bound⟩ : Fin n) := Fin.ext eq
    refine (congrArg s.positionColor target).trans ?_
    exact (path (I.index i) bound).1

theorem intervalOperation_one_terminal (path : s.IsPath) (I : LeafInterval n)
    (a b : Fin (s.intervalOperation path I).size)
    (an : (s.intervalOperation path I).next a = none) (bn : (s.intervalOperation path I).next b = none) :
    a = b := by
  have lastA := (pathSuccessor_eq_none a).mp an
  have lastB := (pathSuccessor_eq_none b).mp bn
  exact Fin.ext (by omega)

/-- A short cycle stays intact and every leaf is an internal target. -/
noncomputable def cycleOperation (valid : s.IsCycle) : StarOperation old missing where
  center := s.center
  size := n
  leaf := s.leaf
  leaf_adj := s.adjacent
  leaf_injective := s.distinct
  next i := some (cycleNext i)
  next_injective ha hb := cycleNext_injective (Option.some.inj (ha.trans hb.symm))
  isTarget i := ordinary (s.positionColor i)
  internal_target := fun {i _} _ => (valid i).2
  shifted_color := by
    intro i j hit
    have eq : cycleNext i = j := Option.some.inj hit
    exact (congrArg s.positionColor eq.symm).trans (valid i).1

theorem path_piece_operation_size_le (path : s.IsPath) {L : Nat} (offset : Fin L) (piece : Nat) :
    (s.intervalOperation path (pathInterval n L offset piece)).size ≤ L :=
  pathInterval_length_le n L offset piece

theorem path_piece_operation_leaf_iff (path : s.IsPath) {L : Nat} (offset : Fin L) (piece : Nat) (i : Fin n) :
    (∃ j, (s.intervalOperation path (pathInterval n L offset piece)).leaf j = s.leaf i) ↔
      pathPieceIndex n L offset i.val = piece := by
  rw [← mem_pathInterval_iff]
  constructor
  · rintro ⟨j, eq⟩
    exact ⟨j, s.distinct eq⟩
  · rintro ⟨j, eq⟩
    exact ⟨j, congrArg s.leaf eq⟩

theorem cycle_piece_operation_leaf_iff (valid : s.IsCycle) {L : Nat}
    (opening : Fin n) (offset : Fin L) (piece : Nat) (i : Fin n) :
    (∃ j, ((s.openCycle opening).intervalOperation (s.openCycle_isPath opening valid)
      (pathInterval n L offset piece)).leaf j = s.leaf i) ↔ cyclePieceIndex opening offset i = piece := by
  let idx : Fin n := ⟨openedIndex opening i, openedIndex_lt opening i⟩
  have h := (s.openCycle opening).path_piece_operation_leaf_iff
    (s.openCycle_isPath opening valid) offset piece idx
  have leaf : (s.openCycle opening).leaf idx = s.leaf i := by
    exact congrArg s.leaf (restoreIndex_openedIndex opening i)
  rw [leaf] at h
  exact h

end OrderedLeaves
end WeakTotalColoring.StarSegmentation
