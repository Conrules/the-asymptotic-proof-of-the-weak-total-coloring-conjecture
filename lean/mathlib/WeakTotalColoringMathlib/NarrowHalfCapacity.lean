import WeakTotalColoringMathlib.NarrowCapacity
import Mathlib.Data.Rat.Cast.Order

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical
open PointChoices

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

/-- If the blocked cells fit within half the eligible list, choose the
ceiling of half its size as the legal replacement floor. -/
def halfCapacity (width : B → ℕ)
    (column : ∀ b d, ((L.eligible old early b).filter (fun e => e.2 = d)).card ≤ width b)
    (positive : ∀ b, 0 < L.need b → 0 < (L.eligible old early b).card)
    (slack : ∀ b, 0 < L.need b →
      L.need b*(width b+4*(L.narrowColors b).card) ≤ (L.eligible old early b).card/2) :
    L.Capacity old early where
  width := width
  minimum b := ((L.eligible old early b).card+1)/2
  positive := by
    intro b hb
    have h := positive b hb
    omega
  column := column
  ample := by
    intro b hb
    have h := slack b hb
    omega

theorem halfCapacity_minimum (width : B → ℕ)
    (column : ∀ b d, ((L.eligible old early b).filter (fun e => e.2 = d)).card ≤ width b)
    (positive : ∀ b, 0 < L.need b → 0 < (L.eligible old early b).card)
    (slack : ∀ b, 0 < L.need b →
      L.need b*(width b+4*(L.narrowColors b).card) ≤ (L.eligible old early b).card/2) (b : B) :
    (L.eligible old early b).card ≤ 2*(L.halfCapacity old early width column positive slack).minimum b := by
  change _ ≤ 2*(((L.eligible old early b).card+1)/2)
  omega

/-- The ratio estimated from the available cells per occupied slot. -/
theorem Capacity.slotRatio_le {L : Layout B V C} {old : EdgeColoring G C} {early : Selection old}
    (cap : L.Capacity old early) (d : ℕ) (dPos : 0 < d)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b)
    (density : ∀ b, 0 < L.need b → L.need b*d ≤ (L.eligible old early b).card)
    (b : B) (active : 0 < L.need b) :
    (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ 2/(d:ℚ) := by
  have hD : (0:ℚ) < d := by exact_mod_cast dPos
  have hM : (0:ℚ) < cap.minimum b := by exact_mod_cast cap.positive b active
  apply (div_le_div_iff₀ hM hD).mpr
  exact_mod_cast (density b active).trans (half b active)

end
end WeakTotalColoring.NarrowCells.Layout
