import WeakTotalColoringMathlib.StarComponentWeights

namespace WeakTotalColoring.StarSegmentation.OrderedLeaves

universe u v
variable {V : Type u} {C : Type v} {G : Graph V}
variable {old : EdgeColoring G C} {missing : V → C} {ordinary : C → Prop} {n L : Nat}

noncomputable section

variable (s : OrderedLeaves old missing ordinary n)

theorem allowsArc_of_componentSuccessor (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    {i j : Fin n} (arc : componentSuccessor cyclic i = some j) : s.AllowsArc i j := by
  cases cyclic
  · have path : s.IsPath := valid
    have eq := (pathSuccessor_eq_some i j).mp arc
    have advance : i.val+1 < n := eq ▸ j.isLt
    have same : j = (⟨i.val+1, advance⟩ : Fin n) := Fin.ext eq
    rw [same]
    exact path i advance
  · have cycle : s.IsCycle := valid
    have eq : cycleNext i = j := Option.some.inj arc
    rw [← eq]
    exact cycle i

/-- Read a bounded piece by its original leaf indices and follow those
arcs that survive inside the piece. -/
def reindex (xs : List (Fin n)) (distinct : xs.Nodup) : OrderedLeaves old missing ordinary xs.length where
  center := s.center
  leaf i := s.leaf (xs.get i)
  adjacent i := s.adjacent (xs.get i)
  distinct h := Fin.ext ((List.getElem_inj distinct).mp (s.distinct h))

theorem reindex_isPath (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    {xs : List (Fin n)} (distinct : xs.Nodup) (chain : IsArcChain (componentSuccessor cyclic) xs) :
    (s.reindex xs distinct).IsPath := by
  intro i advance
  have arc := chain i.val advance
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem advance, Option.bind_some] at arc
  exact s.allowsArc_of_componentSuccessor cyclic valid arc

def wholePath (valid : s.IsPath) : StarOperation old missing :=
  s.intervalOperation valid ⟨0, n, Nat.zero_le n, le_rfl⟩

theorem wholePath_size (valid : s.IsPath) : (s.wholePath valid).size = n := by
  simp [wholePath, intervalOperation, LeafInterval.length]

theorem wholePath_one_terminal (valid : s.IsPath)
    (i j : Fin (s.wholePath valid).size) (a : (s.wholePath valid).next i = none)
    (b : (s.wholePath valid).next j = none) : i = j :=
  s.intervalOperation_one_terminal valid _ i j a b

def pieceOperation (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    StarOperation old missing := by
  by_cases h : cyclic = true ∧ n ≤ L
  · exact s.cycleOperation (by simpa [h.1] using valid)
  · have good : xs.Nodup ∧ IsArcChain (componentSuccessor cyclic) xs := by
      obtain ⟨draw, proof⟩ := (mem_pieceFamily _ _).mp member
      exact ⟨(componentPieces_distinct cyclic draw proof).1, componentPieces_chain cyclic draw proof⟩
    exact (s.reindex xs good.1).wholePath (s.reindex_isPath cyclic valid good.1 good.2)

theorem pieceOperation_size (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    (s.pieceOperation cyclic valid xs member).size = xs.length := by
  obtain ⟨draw, proof⟩ := (mem_pieceFamily _ _).mp member
  by_cases h : cyclic = true ∧ n ≤ L
  · have eq : xs = List.finRange n := by simpa [componentPieces, cyclePieceLists, h.1, h.2] using proof
    simp [pieceOperation, h, cycleOperation, eq]
  · simp [pieceOperation, h, wholePath_size]

theorem pieceOperation_size_bounds (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    0 < (s.pieceOperation cyclic valid xs member).size ∧ (s.pieceOperation cyclic valid xs member).size ≤ L := by
  obtain ⟨draw, proof⟩ := (mem_pieceFamily _ _).mp member
  rw [s.pieceOperation_size]
  exact ⟨(componentPieces_distinct cyclic draw proof).2, componentPieces_bounded cyclic draw proof⟩

private def oneTerminal (op : StarOperation old missing) : Prop :=
  ∀ (i j : Fin op.size), op.next i = none → op.next j = none → i = j

theorem pieceOperation_one_terminal (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    ∀ i j, (s.pieceOperation cyclic valid xs member).next i = none →
      (s.pieceOperation cyclic valid xs member).next j = none → i = j := by
  change oneTerminal _
  by_cases complete : cyclic = true ∧ n ≤ L
  · simp only [pieceOperation, dif_pos complete]
    intro _ _ impossible _
    cases impossible
  · simp only [pieceOperation, dif_neg complete]
    exact (s.reindex xs _).wholePath_one_terminal _

theorem pieceOperation_center (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    (s.pieceOperation cyclic valid xs member).center = s.center := by
  by_cases complete : cyclic = true ∧ n ≤ L
  · simp [pieceOperation, complete, cycleOperation]
  · simp [pieceOperation, complete, wholePath, intervalOperation, reindex]

theorem wholePath_leafList (valid : s.IsPath) :
    List.ofFn (s.wholePath valid).leaf = List.ofFn s.leaf := by
  apply List.ext_getElem (by simp [wholePath_size])
  intro i first second
  simp [wholePath, intervalOperation, LeafInterval.index]

def operationLeafList (op : StarOperation old missing) : List V := List.ofFn op.leaf

theorem pieceOperation_leafList (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    operationLeafList (s.pieceOperation cyclic valid xs member) = xs.map s.leaf := by
  by_cases complete : cyclic = true ∧ n ≤ L
  · obtain ⟨draw, proof⟩ := (mem_pieceFamily _ _).mp member
    have eq : xs = List.finRange n := by
      simpa [componentPieces, cyclePieceLists, complete.1, complete.2] using proof
    simp only [pieceOperation, dif_pos complete]
    simp [operationLeafList, cycleOperation, eq, List.finRange, List.map_ofFn, Function.comp_def]
  · simp only [pieceOperation, dif_neg complete]
    simp only [operationLeafList, wholePath_leafList]
    apply List.ext_getElem (by simp)
    intro i first second
    simp [reindex]

theorem pieceOperation_has_leaf_iff (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) (i : Fin n) :
    (∃ j, (s.pieceOperation cyclic valid xs member).leaf j = s.leaf i) ↔ i ∈ xs := by
  have eq := s.pieceOperation_leafList cyclic valid xs member
  unfold operationLeafList at eq
  rw [← List.mem_ofFn, eq, List.mem_map]
  constructor
  · rintro ⟨j, hit, same⟩
    exact s.distinct same ▸ hit
  · intro hit
    exact ⟨i, hit, rfl⟩

private def targetIsOrdinary (ordinary : C → Prop) (op : StarOperation old missing) : Prop :=
  ∀ j, op.isTarget j ↔ ordinary (old.color op.center (op.leaf j) (op.leaf_adj j))

theorem pieceOperation_target_iff_ordinary (cyclic : Bool) (valid : if cyclic then s.IsCycle else s.IsPath)
    (xs : List (Fin n)) (member : xs ∈ pieceFamily (componentPieces n L cyclic)) :
    let op := s.pieceOperation cyclic valid xs member
    ∀ j, op.isTarget j ↔ ordinary (old.color op.center (op.leaf j) (op.leaf_adj j)) := by
  change targetIsOrdinary ordinary _
  by_cases complete : cyclic = true ∧ n ≤ L
  · simp only [pieceOperation, dif_pos complete]
    exact fun _ => Iff.rfl
  · simp only [pieceOperation, dif_neg complete]
    exact fun _ => Iff.rfl

end
end WeakTotalColoring.StarSegmentation.OrderedLeaves
