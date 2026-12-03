import WeakTotalColoring.PointChoices
import WeakTotalColoringMathlib.NeutralSelection

namespace WeakTotalColoring.NeutralSelection

open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [Fintype V] [DecidableEq V]
variable {G : Graph V} (old : EdgeColoring G C) (missing : V → C)
variable (block : V → B) (eligible : Finset V)

/-- Kept neutral vertices receive their missing colors and therefore
contribute no conflict edges. -/
def pointSelection (absent : ∀ x, old.IsMissing x (missing x)) (bits : Bits V) :
    PointChoices.Selection old where
  colors := {
    color := fun x => if kept G missing block eligible x bits then some (missing x) else none
    proper := by
      intro x y c adjacent hx hy
      by_cases kx : kept G missing block eligible x bits = true
      · by_cases ky : kept G missing block eligible y bits = true
        · simp only [kx, ky, if_true, Option.some.injEq] at hx hy
          exact kept_different_colors G missing block eligible kx ky (G.adj_ne adjacent) (.inl adjacent)
            (hx.trans hy.symm)
        · simp [ky] at hy
      · simp [kx] at hx }
  head := fun _ => none
  head_colored := by simp
  head_spec := by
    intro x y c chosen
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨edge, label⟩
      change (if kept G missing block eligible x bits then some (missing x) else none) = some c at chosen
      split at chosen
      · have h : missing x = c := Option.some.inj chosen
        exact False.elim (absent x y edge (label.trans h.symm))
      · cases chosen
  incoming_unique := by simp

theorem pointSelection_domain (absent : ∀ x, old.IsMissing x (missing x)) (bits : Bits V) (x : V) :
    (pointSelection old missing block eligible absent bits).Domain x ↔ kept G missing block eligible x bits = true := by
  by_cases h : kept G missing block eligible x bits = true <;>
    simp [PointChoices.Selection.Domain, pointSelection, h]

theorem pointSelection_color_iff (absent : ∀ x, old.IsMissing x (missing x)) (bits : Bits V)
    (x : V) (c : C) :
    (pointSelection old missing block eligible absent bits).colors.color x = some c ↔
      kept G missing block eligible x bits = true ∧ missing x = c := by
  by_cases h : kept G missing block eligible x bits = true <;> simp [pointSelection, h]

theorem pointSelection_compatible (earlier : PointChoices.Selection old)
    (absent : ∀ x, old.IsMissing x (missing x)) (bits : Bits V)
    (fresh : ∀ x ∈ eligible, ¬ earlier.Domain x)
    (safe : ∀ x ∈ eligible, ∀ y, G.Adj y x → earlier.colors.color y ≠ some (missing x)) :
    PointChoices.Selection.Compatibility earlier (pointSelection old missing block eligible absent bits) where
  disjoint := by
    intro x already chosen
    have selected := (pointSelection_domain old missing block eligible absent bits x).mp chosen
    exact fresh x ((kept_eq_true G missing block eligible).mp selected).1 already
  adjacent := by
    intro x y c edge hx hy
    by_cases h : kept G missing block eligible y bits = true
    · have color : missing y = c := by simpa [pointSelection,h] using hy
      exact safe y ((kept_eq_true G missing block eligible).mp h).1 x edge (color.symm ▸ hx)
    · simp [pointSelection,h] at hy
  heads := by
    intro x y z _ impossible
    cases impossible

end
end WeakTotalColoring.NeutralSelection
