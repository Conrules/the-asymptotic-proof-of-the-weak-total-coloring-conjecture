import WeakTotalColoringMathlib.DensePairLists
import WeakTotalColoringMathlib.SelectionFamilies

namespace WeakTotalColoring.DenseAssignments

open scoped Classical
noncomputable section

universe u v
variable {V : Type u} {C : Type v} {G : Graph V} [DecidableEq V]

/-- A single constant-color unit whose sources are pairwise nonadjacent
and whose old-edge heads are distinct. -/
def atColor (old : EdgeColoring G C) (sources : Finset V) (color : C) (head : V → V)
    (independent : ∀ x ∈ sources, ∀ y ∈ sources, ¬ G.Adj x y)
    (known : ∀ x ∈ sources, old.HeadCell x color (head x))
    (unique : Set.InjOn head (sources : Set V)) : PointChoices.Selection old where
  colors := {
    color := fun x => if x ∈ sources then some color else none
    proper := by
      intro x y c edge hx hy
      by_cases atX : x ∈ sources
      · by_cases atY : y ∈ sources
        · exact independent x atX y atY edge
        · simp [atY] at hy
      · simp [atX] at hx }
  head := fun x => if x ∈ sources then some (head x) else none
  head_colored := by
    intro x y own
    by_cases atX : x ∈ sources
    · exact ⟨color, by simp [atX]⟩
    · simp [atX] at own
  head_spec := by
    intro x y c chosen
    by_cases atX : x ∈ sources
    · have eq : color = c := by simpa [atX] using chosen
      subst c
      simp only [if_pos atX, Option.some.injEq]
      constructor
      · rintro rfl
        exact known x atX
      · exact old.headCell_unique_head (known x atX)
    · simp [atX] at chosen
  incoming_unique := by
    intro x y z hx hy
    by_cases atX : x ∈ sources
    · by_cases atY : y ∈ sources
      · simp only [if_pos atX, if_pos atY, Option.some.injEq] at hx hy
        exact unique atX atY (hx.trans hy.symm)
      · simp [atY] at hy
    · simp [atX] at hx

theorem atColor_present (old : EdgeColoring G C) (sources : Finset V) (color : C) (head : V → V)
    (independent : ∀ x ∈ sources, ∀ y ∈ sources, ¬ G.Adj x y)
    (known : ∀ x ∈ sources, old.HeadCell x color (head x))
    (unique : Set.InjOn head (sources : Set V)) (x : V) (c : C) :
    (atColor old sources color head independent known unique).colors.color x = some c ↔
      x ∈ sources ∧ color = c := by
  by_cases atX : x ∈ sources <;> simp [atColor,atX]

theorem atColor_hasArc (old : EdgeColoring G C) (sources : Finset V) (color : C) (head : V → V)
    (independent : ∀ x ∈ sources, ∀ y ∈ sources, ¬ G.Adj x y)
    (known : ∀ x ∈ sources, old.HeadCell x color (head x))
    (unique : Set.InjOn head (sources : Set V)) (x y : V) :
    (atColor old sources color head independent known unique).HasArc x y ↔
      x ∈ sources ∧ head x = y := by
  by_cases atX : x ∈ sources <;> simp [PointChoices.Selection.HasArc,atColor,atX]

/-- Turn both certified internal heads of a pair color into the actual
partial coloring and two conflict arcs. -/
theorem pair_atColor (old : EdgeColoring G C) (x y : V) (distinct : x ≠ y) (nonedge : ¬G.Adj x y)
    (color : C) (h k : V) (headDistinct : h ≠ k)
    (atX : old.HeadCell x color h) (atY : old.HeadCell y color k) :
    ∃ p : PointChoices.Selection old,
      (∀ v c, p.colors.color v = some c ↔ (v=x ∨ v=y) ∧ color=c) ∧
      ∀ v w, p.HasArc v w ↔ (v=x ∧ w=h) ∨ (v=y ∧ w=k) := by
  let source : Finset V := {x,y}
  let head (v : V) := if v=x then h else k
  have independent : ∀ a ∈ source, ∀ b ∈ source, ¬G.Adj a b := by
    intro a ha b hb edge
    rw [show a ∈ source ↔ a=x ∨ a=y by simp [source]] at ha
    rw [show b ∈ source ↔ b=x ∨ b=y by simp [source]] at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.adj_ne edge rfl
    · exact nonedge edge
    · exact nonedge (G.adj_symm edge)
    · exact G.adj_ne edge rfl
  have cell : ∀ v ∈ source, old.HeadCell v color (head v) := by
    intro v hv
    have ends : v=x ∨ v=y := by simpa [source] using hv
    rcases ends with rfl | rfl
    · simpa [head] using atX
    · simpa [head,distinct.symm] using atY
  have inj : Set.InjOn head (source : Set V) := by
    intro a ha b hb eq
    have one : a=x ∨ a=y := by simpa [source] using ha
    have two : b=x ∨ b=y := by simpa [source] using hb
    rcases one with rfl | rfl <;> rcases two with rfl | rfl
    · rfl
    · exact False.elim (headDistinct (by simpa [head,distinct.symm] using eq))
    · exact False.elim (headDistinct (by simpa [head,distinct.symm] using eq.symm))
    · rfl
  refine ⟨atColor old source color head independent cell inj, ?_, ?_⟩
  · intro v c
    simpa [source] using atColor_present old source color head independent cell inj v c
  · intro v w
    rw [atColor_hasArc]
    by_cases atFirst : v=x
    · subst v
      simp only [source,head,Finset.mem_insert,Finset.mem_singleton,eq_self,if_true,true_and,
        distinct,false_and,or_false]
      exact eq_comm
    · simp only [source,head,Finset.mem_insert,Finset.mem_singleton,atFirst,if_false,false_or,false_and]
      exact and_congr_right' eq_comm

end
end WeakTotalColoring.DenseAssignments
