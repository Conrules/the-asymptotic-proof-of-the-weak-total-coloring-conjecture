import WeakTotalColoringMathlib.PartialArcOrbits
import WeakTotalColoringMathlib.StarComponentWeights

namespace WeakTotalColoring.StarSegmentation

open OrderedLeaves

universe u
variable {X : Type u}

/-- One entire component of a partial injective digraph. A leaf has
exactly its component successor, and predecessors cannot enter from
outside the component. -/
structure ArcComponent (next : X → Option X) where
  length : Nat
  nonempty : 0 < length
  leaf : Fin length → X
  distinct : Function.Injective leaf
  cyclic : Bool
  outgoing : ∀ i, next (leaf i) = (componentSuccessor cyclic i).map leaf
  incoming : ∀ i z, next z = some (leaf i) → ∃ j, leaf j = z

noncomputable section
open scoped Classical

private def orbitLeaves (next : X → Option X) (x : X) (m : Nat)
    (defined : ∀ i < m, ∃ y, follow next x i = some y) (i : Fin m) : X :=
  (defined i.val i.isLt).choose

private theorem orbitLeaves_follow (next : X → Option X) (x : X) (m : Nat)
    (defined : ∀ i < m, ∃ y, follow next x i = some y) (i : Fin m) :
    follow next x i.val = some (orbitLeaves next x m defined i) :=
  (defined i.val i.isLt).choose_spec

private theorem orbitLeaves_distinct {next : X → Option X} {x : X} {m : Nat}
    (defined : ∀ i < m, ∃ y, follow next x i = some y)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    (noEarlierReturn : ∀ i < m, 0 < i → follow next x i ≠ some x) :
    Function.Injective (orbitLeaves next x m defined) := by
  intro a b eq
  apply Fin.ext
  have A := orbitLeaves_follow next x m defined a
  have B := orbitLeaves_follow next x m defined b
  rcases lt_trichotomy a.val b.val with less | same | greater
  · have loop := follow_repeat_returns @injective less (A.trans (congrArg some eq)) B
    exact (noEarlierReturn (b.val-a.val) (by have := b.isLt; omega) (by omega) loop).elim
  · exact same
  · have loop := follow_repeat_returns @injective greater B (A.trans (congrArg some eq))
    exact (noEarlierReturn (a.val-b.val) (by have := a.isLt; omega) (by omega) loop).elim

private theorem least_exit_positive {next : X → Option X} {x : X}
    (exits : ∃ i, follow next x i = none) : 0 < Nat.find exits := by
  by_contra hn
  have eq : Nat.find exits = 0 := by omega
  have atEnd := Nat.find_spec exits
  rw [eq] at atEnd
  simp [follow] at atEnd

private theorem least_exit_prefix {next : X → Option X} {x : X}
    (exits : ∃ i, follow next x i = none) (i : Nat) (hi : i < Nat.find exits) :
    ∃ y, follow next x i = some y := by
  cases eq : follow next x i with
  | none => exact ((Nat.find_min exits hi) eq).elim
  | some y => exact ⟨y, rfl⟩

private theorem root_does_not_return {next : X → Option X} {root : X}
    (rootCondition : ∀ z, next z ≠ some root) :
    ∀ i, 0 < i → follow next root i ≠ some root := by
  intro i ip loop
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨z, _, last⟩ := follow_succ_some loop
    exact rootCondition z last

theorem exists_path_component_of_root [Fintype X] {next : X → Option X} {root : X}
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    (rootCondition : ∀ z, next z ≠ some root) :
    ∃ comp : ArcComponent next, comp.cyclic = false ∧
      ∀ i y, follow next root i = some y → ∃ j, comp.leaf j = y := by
  have noReturn := root_does_not_return rootCondition
  have exits := exists_follow_none_of_no_return @injective root noReturn
  let m := Nat.find exits
  have m0 : 0 < m := least_exit_positive exits
  let defined := least_exit_prefix exits
  let leaf := orbitLeaves next root m defined
  have same (i : Fin m) : follow next root i.val = some (leaf i) := orbitLeaves_follow next root m defined i
  have last : follow next root m = none := Nat.find_spec exits
  have first : leaf ⟨0,m0⟩ = root := Option.some.inj (same ⟨0,m0⟩).symm
  have stepwise (i : Fin m) : next (leaf i) = (componentSuccessor false i).map leaf := by
    have h : follow next root (i.val+1) = next (leaf i) := by simp only [follow, same i, Option.bind_some]
    by_cases advance : i.val+1 < m
    · rw [← h]
      exact (same ⟨i.val+1,advance⟩).trans (by simp [componentSuccessor, pathSuccessor, advance])
    · have eq : i.val+1 = m := by have := i.isLt; omega
      rw [← h, eq, last]
      simp [componentSuccessor, pathSuccessor, advance]
  let comp : ArcComponent next :=
    { length := m, nonempty := m0, leaf := leaf
      distinct := orbitLeaves_distinct defined @injective (fun i _ ip => noReturn i ip)
      cyclic := false, outgoing := stepwise
      incoming := by
        intro i z hit
        by_cases atRoot : i.val = 0
        · have eq : i = (⟨0,m0⟩ : Fin m) := Fin.ext atRoot
          rw [eq, first] at hit
          exact (rootCondition z hit).elim
        · let j : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
          have arc : componentSuccessor false j = some i :=
            (pathSuccessor_eq_some j i).mpr (by dsimp [j]; omega)
          have sameSucc := stepwise j
          rw [arc] at sameSucc
          exact ⟨j, injective sameSucc hit⟩ }
  refine ⟨comp, rfl, ?_⟩
  intro i y reaches
  have iLt : i < m := by
    by_contra bound
    obtain ⟨v, mv⟩ := follow_some_of_earlier (by omega : m ≤ i) reaches
    rw [last] at mv
    simp at mv
  exact ⟨⟨i,iLt⟩, Option.some.inj ((same ⟨i,iLt⟩).symm.trans reaches)⟩

theorem exists_cycle_component_of_return {next : X → Option X} {root : X}
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    (returns : ∃ i, 0 < i ∧ follow next root i = some root) :
    ∃ comp : ArcComponent next, comp.cyclic = true ∧ ∃ i, comp.leaf i = root := by
  let m := Nat.find returns
  obtain ⟨m0, endAtRoot⟩ := Nat.find_spec returns
  let defined := fun i (hi : i < m) => follow_some_of_earlier hi.le endAtRoot
  let leaf := orbitLeaves next root m defined
  have same (i : Fin m) : follow next root i.val = some (leaf i) :=
    orbitLeaves_follow next root m defined i
  have first : leaf ⟨0,m0⟩ = root := Option.some.inj (same ⟨0,m0⟩).symm
  have stepwise (i : Fin m) : next (leaf i) = (componentSuccessor true i).map leaf := by
    have h : follow next root (i.val+1) = next (leaf i) := by simp only [follow, same i, Option.bind_some]
    by_cases advance : i.val+1 < m
    · rw [← h]
      exact (same ⟨i.val+1,advance⟩).trans (by simp [componentSuccessor, cycleNext, advance])
    · have eq : i.val+1 = m := by have := i.isLt; omega
      rw [← h, eq, endAtRoot]
      simp [componentSuccessor, cycleNext, advance, first]
  have predIndex : Function.Surjective (cycleNext : Fin m → Fin m) :=
    Finite.surjective_of_injective (fun _ _ => cycleNext_injective)
  let comp : ArcComponent next :=
    { length := m, nonempty := m0, leaf := leaf
      distinct := orbitLeaves_distinct defined @injective (fun i hi ip loop =>
        Nat.find_min returns hi ⟨ip, loop⟩)
      cyclic := true, outgoing := stepwise
      incoming := by
        intro i z hit
        obtain ⟨j, pred⟩ := predIndex i
        have arc : componentSuccessor true j = some i := congrArg some pred
        have sameSucc := stepwise j
        rw [arc] at sameSucc
        exact ⟨j, injective sameSucc hit⟩ }
  exact ⟨comp, rfl, ⟨⟨0,m0⟩, first⟩⟩

/-- If an orbit does not close, the reversed orbit finds the beginning
of the unique directed path through the vertex. -/
theorem exists_root_of_nonreturn [Fintype X] {next : X → Option X} (x : X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b)
    (noReturn : ∀ i, 0 < i → follow next x i ≠ some x) :
    ∃ root i, (∀ z, next z ≠ some root) ∧ follow next root i = some x := by
  have exits := exists_follow_none_of_no_return (predecessor_injective @injective) x
    (fun i ip loop => noReturn i ip (follow_predecessor_reverse @injective loop))
  let n := Nat.find exits
  have n0 : 0 < n := least_exit_positive exits
  obtain ⟨root, atRoot⟩ := least_exit_prefix exits (n-1) (by omega)
  have final : follow (predecessor next) x n = none := Nat.find_spec exits
  have hEq : n-1+1 = n := by omega
  rw [← hEq, follow, atRoot, Option.bind_some] at final
  refine ⟨root, n-1, ?_, follow_predecessor_reverse @injective atRoot⟩
  intro z hit
  rw [(predecessor_eq_some_iff @injective).mpr hit] at final
  cases final

theorem exists_arc_component [Fintype X] (next : X → Option X)
    (injective : ∀ {a b z}, next a = some z → next b = some z → a = b) (x : X) :
    ∃ comp : ArcComponent next, ∃ i, comp.leaf i = x := by
  by_cases returns : ∃ i, 0 < i ∧ follow next x i = some x
  · obtain ⟨comp, _, has⟩ := exists_cycle_component_of_return @injective returns
    exact ⟨comp, has⟩
  · obtain ⟨root, j, boundary, forward⟩ := exists_root_of_nonreturn x @injective
      (fun i ip loop => returns ⟨i, ip, loop⟩)
    obtain ⟨comp, _, includes⟩ := exists_path_component_of_root @injective boundary
    exact ⟨comp, includes j x forward⟩

end
end WeakTotalColoring.StarSegmentation
