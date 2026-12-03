import WeakTotalColoringMathlib.StarComponentOperations

namespace WeakTotalColoring.StarSegmentation

universe u
variable {X : Type u}

def Consecutive (xs : List X) (x y : X) : Prop :=
  ∃ j, xs[j]? = some x ∧ xs[j+1]? = some y

theorem Consecutive.map {Y : Type _} {xs : List X} {x y : X} (pair : Consecutive xs x y) (f : X → Y) :
    Consecutive (xs.map f) (f x) (f y) := by
  obtain ⟨i, a, b⟩ := pair
  exact ⟨i, by simp [a], by simp [b]⟩

theorem intervalLeaves_consecutive {n : Nat} (I : LeafInterval n)
    {x y : Fin n} (hx : x ∈ intervalLeaves I) (hy : y ∈ intervalLeaves I) (step : y.val=x.val+1) :
    Consecutive (intervalLeaves I) x y := by
  obtain ⟨i, first⟩ := (mem_intervalLeaves I x).mp hx
  obtain ⟨j, second⟩ := (mem_intervalLeaves I y).mp hy
  have iEq : I.start+i.val = x.val := congrArg Fin.val first
  have jEq : I.start+j.val = y.val := congrArg Fin.val second
  have offset : j.val = i.val+1 := by omega
  have iLt : i.val < (intervalLeaves I).length := by simp [intervalLeaves]
  have jLt : j.val < (intervalLeaves I).length := by simp [intervalLeaves]
  refine ⟨i.val, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem iLt]
    simpa [intervalLeaves, List.getElem_ofFn] using first
  · rw [← offset, List.getElem?_eq_getElem jLt]
    simpa [intervalLeaves, List.getElem_ofFn] using second

theorem open_piece_consecutive {n L : Nat} (cyclic : Bool) (draw : Fin n × Fin L)
    {xs : List (Fin n)} (piece : xs ∈ componentPieces n L cyclic draw)
    (openPiece : ¬(cyclic = true ∧ n ≤ L))
    {x y : Fin n} (first : x ∈ xs) (second : y ∈ xs) (arc : componentSuccessor cyclic x = some y) :
    Consecutive xs x y := by
  cases cyclic
  · obtain ⟨_, j, _, rfl⟩ := (mem_pathPieceLists draw.2 xs).mp piece
    exact intervalLeaves_consecutive _ first second ((OrderedLeaves.pathSuccessor_eq_some x y).mp arc)
  · have long : ¬ n ≤ L := fun h => openPiece ⟨rfl,h⟩
    have pair := (cycle_leaf_pair_in_piece_iff draw.1 draw.2 x y).mp ⟨xs, piece, first, second⟩
    have yNext : y = cycleNext x := (Option.some.inj arc).symm
    subst y
    have intact : cycleCut draw.1 draw.2 x = false :=
      Bool.eq_false_iff.mpr (fun cut => (cycleCut_iff_piece_change draw.1 draw.2 x).mp cut pair)
    have away : draw.1 ≠ x := by
      intro eq
      simp [cycleCut, long, eq] at intact
    obtain ⟨ys, listed, rfl⟩ : ∃ ys ∈ pathPieceLists n L draw.2, ys.map (restoreIndex draw.1) = xs := by
      simpa [componentPieces, cyclePieceLists, long] using piece
    obtain ⟨_, j, _, rfl⟩ := (mem_pathPieceLists draw.2 ys).mp listed
    have pair' := intervalLeaves_consecutive (pathInterval n L draw.2 j)
      ((mem_restoreIndex_map draw.1 x _).mp first) ((mem_restoreIndex_map draw.1 (cycleNext x) _).mp second)
      (openedIndex_next draw.1 x away)
    simpa only [restoreIndex_openedIndex] using pair'.map (restoreIndex draw.1)

namespace OrderedLeaves

universe v w
variable {V : Type v} {C : Type w} {G : Graph V}
variable {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop} {n L : Nat}
variable (s : OrderedLeaves old missing ordinary n)

def KeepsArc (op : StarOperation old missing) (x y : V) : Prop :=
  ∃ i j, op.leaf i = x ∧ op.leaf j = y ∧ op.next i = some j

private theorem wholePath_keepsArc_of_consecutive (path : s.IsPath) {x y : V}
    (adjacent : Consecutive (List.ofFn s.leaf) x y) : KeepsArc (s.wholePath path) x y := by
  rw [← s.wholePath_leafList path] at adjacent
  let op := s.wholePath path
  obtain ⟨i, a, b⟩ := adjacent
  obtain ⟨iLt, left⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨jLt, right⟩ := List.getElem?_eq_some_iff.mp b
  let k : Fin op.size := ⟨i, by simpa using iLt⟩
  let j : Fin op.size := ⟨i+1, by simpa using jLt⟩
  have first : op.leaf k = x := by simpa [op, k] using left
  have second : op.leaf j = y := by simpa [op, j] using right
  refine ⟨k, j, first, second, ?_⟩
  exact (pathSuccessor_eq_some k j).mpr rfl

theorem pieceOperation_keepsArc (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) {x y : Fin n}
    (first : x ∈ xs) (second : y ∈ xs) (arc : componentSuccessor cyclic x = some y) :
    KeepsArc (s.pieceOperation cyclic valid xs member) (s.leaf x) (s.leaf y) := by
  by_cases complete : cyclic = true ∧ n ≤ L
  · simp only [pieceOperation, dif_pos complete]
    have h : cycleNext x = y := Option.some.inj (by simpa [componentSuccessor, complete.1] using arc)
    exact ⟨x, y, rfl, rfl, congrArg some h⟩
  · obtain ⟨draw, proof⟩ := (mem_pieceFamily _ _).mp member
    have segment := (open_piece_consecutive cyclic draw proof complete first second arc).map s.leaf
    simp only [pieceOperation, dif_neg complete]
    apply wholePath_keepsArc_of_consecutive
    have lists : List.ofFn ((s.reindex xs (componentPieces_distinct cyclic draw proof).1).leaf) =
        xs.map s.leaf := by
      apply List.ext_getElem (by simp)
      intro i first second
      simp [reindex]
    rwa [lists]

end OrderedLeaves

end WeakTotalColoring.StarSegmentation
