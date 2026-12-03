import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WeakTotalColoringMathlib.RealFiniteProbability

namespace WeakTotalColoring
namespace RealFiniteProbability

universe u

noncomputable section

variable {Ω : Type u}

theorem expectation_sub_const (P : RealFiniteProbability Ω) (f : Ω → ℝ) (a : ℝ) :
    P.expectation (fun ω => f ω - a) = P.expectation f - a := by
  simp only [sub_eq_add_neg, expectation_add, expectation_const]

private theorem expectation_shifted_sq (P : RealFiniteProbability Ω) (f : Ω → ℝ) (a : ℝ) :
    P.expectation (fun ω => (f ω - a) ^ 2) =
      P.expectation (fun ω => f ω ^ 2) - 2 * a * P.expectation f + a ^ 2 := by
  have expand : (fun ω => (f ω - a) ^ 2) = fun ω => f ω ^ 2 + -(2 * a) * f ω + a ^ 2 := by
    funext ω
    ring
  rw [expand, expectation_add, expectation_add, expectation_mul, expectation_const]
  ring

/-- Centering at the expectation minimizes the mean squared deviation. -/
theorem variance_le_shifted_sq (P : RealFiniteProbability Ω) (f : Ω → ℝ) (a : ℝ) :
    P.expectation (fun ω => (f ω - P.expectation f) ^ 2) ≤ P.expectation (fun ω => (f ω - a) ^ 2) := by
  rw [expectation_shifted_sq, expectation_shifted_sq]
  nlinarith only [sq_nonneg (P.expectation f - a)]

private theorem exists_min_weighted_value (rows : List (Ω × ℝ)) (f : Ω → ℝ) (h : rows ≠ []) :
    ∃ item ∈ rows, ∀ other ∈ rows, f item.1 ≤ f other.1 := by
  induction rows with
  | nil => exact (h rfl).elim
  | cons row rows ih =>
    by_cases hn : rows = []
    · subst rows
      exact ⟨row, List.mem_cons_self, fun other hm => by simpa using congrArg (fun x => f x.1) (List.mem_singleton.mp hm).symm |>.le⟩
    · obtain ⟨item, hi, hmin⟩ := ih hn
      rcases le_total (f row.1) (f item.1) with hr | hi'
      · refine ⟨row, List.mem_cons_self, ?_⟩
        intro other hm
        rcases List.mem_cons.mp hm with rfl | hm
        · rfl
        · exact hr.trans (hmin _ hm)
      · refine ⟨item, List.mem_cons_of_mem _ hi, ?_⟩
        intro other hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hi'
        · exact hmin _ hm

theorem centered_abs_le_of_almostSure_span (P : RealFiniteProbability Ω) (f : Ω → ℝ) (c : ℝ)
    (h : P.AlmostSure (fun x => P.AlmostSure (fun y => f x ≤ f y + c))) :
    P.AlmostSure (fun x => |f x - P.expectation f| ≤ c) := by
  intro row hm hp
  have hu := P.expectation_mono_of_almostSure (f := fun _ => f row.1) (g := fun y => f y + c)
    (h row hm hp)
  have hl := P.expectation_mono_of_almostSure (f := f) (g := fun _ => f row.1 + c)
    (fun other hmem hpos => h other hmem hpos row hm hp)
  rw [expectation_add, expectation_const, expectation_const] at hu
  rw [expectation_const] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem centered_abs_le_of_span (P : RealFiniteProbability Ω) (f : Ω → ℝ) (c : ℝ)
    (h : ∀ x y, f x ≤ f y + c) (x : Ω) : |f x - P.expectation f| ≤ c := by
  have hu := P.expectation_mono_of_almostSure (f := fun _ => f x) (g := fun y => f y + c)
    (fun row _ _ => h x row.1)
  have hl := P.expectation_mono_of_almostSure (f := f) (g := fun _ => f x + c) (fun row _ _ => h row.1 x)
  rw [expectation_add, expectation_const, expectation_const] at hu
  rw [expectation_const] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Popoviciu's inequality for a finite law whose values span an interval of length at most `c`. -/
theorem variance_le_quarter_sq_of_span (P : RealFiniteProbability Ω) (f : Ω → ℝ) (c : ℝ)
    (hSpan : ∀ x y, f x ≤ f y + c) :
    P.expectation (fun x => (f x - P.expectation f) ^ 2) ≤ c ^ 2 / 4 := by
  have hne : P.support ≠ [] := by
    intro heq
    have hn := P.normalized
    rw [heq, weightedSum] at hn
    exact zero_ne_one hn
  obtain ⟨x, _, hMinimum⟩ := exists_min_weighted_value P.support f hne
  let mid := f x.1 + c / 2
  have hl : P.AlmostSure (fun ω => (f ω - mid) ^ 2 ≤ c ^ 2 / 4) := by
    intro row hrow _
    have hLo : f x.1 ≤ f row.1 := hMinimum row hrow
    have hHi : f row.1 ≤ f x.1 + c := hSpan row.1 x.1
    have hprod : 0 ≤ (c / 2 - (f row.1 - mid)) * (c / 2 + (f row.1 - mid)) :=
      mul_nonneg (by dsimp [mid]; linarith) (by dsimp [mid]; linarith)
    nlinarith only [hprod]
  have hv := P.expectation_mono_of_almostSure (g := fun _ => c ^ 2 / 4) hl
  rw [expectation_const] at hv
  exact (P.variance_le_shifted_sq f mid).trans hv

end
end RealFiniteProbability
end WeakTotalColoring
