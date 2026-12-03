import WeakTotalColoring.Options
import WeakTotalColoringMathlib.GraphFinsets
import WeakTotalColoringMathlib.RationalRealProbability
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace WeakTotalColoring.NeutralSelection

open FiniteProbability GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [Fintype V] [DecidableEq V]
variable (G : Graph V) (missing : V → C) (block : V → B) (eligible : Finset V)

abbrev Bits (V : Type u) [Fintype V] := Fin (Fintype.card V) → Bool

abbrev index (V : Type u) [Fintype V] : V ≃ Fin (Fintype.card V) := Fintype.equivFin V

/-- An activated row competes only with eligible equal-missing rows
in the same block or adjacent to it. -/
def competitors (x : V) : Finset V :=
  eligible.filter (fun y => y ≠ x ∧ missing y = missing x ∧ (G.Adj x y ∨ block y = block x))

omit [Fintype V] in
theorem competitors_ne {x y : V} (competes : y ∈ competitors G missing block eligible x) : y ≠ x :=
  (Finset.mem_filter.mp competes).2.1

omit [Fintype V] in
theorem competitors_color {x y : V} (competes : y ∈ competitors G missing block eligible x) :
    missing y = missing x :=
  (Finset.mem_filter.mp competes).2.2.1

omit [Fintype V] in
theorem competitor_near {x y : V} (competes : y ∈ competitors G missing block eligible x) :
    G.Adj x y ∨ block y = block x :=
  (Finset.mem_filter.mp competes).2.2.2

omit [Fintype V] in
theorem competitors_card_le (K : Nat) (x : V)
    (neighborsBound : ((neighbors G x).filter (fun y => missing y = missing x)).card ≤ K)
    (blockBound : (eligible.filter (fun y => block y = block x ∧ missing y = missing x)).card ≤ K) :
    (competitors G missing block eligible x).card ≤ 2*K := by
  let near := (neighbors G x).filter (fun y => missing y = missing x)
  let inside := eligible.filter (fun y => block y = block x ∧ missing y = missing x)
  have send : competitors G missing block eligible x ⊆ near ∪ inside := by
    intro y competes
    obtain ⟨hy, _, same, edge | sameBlock⟩ := Finset.mem_filter.mp competes
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(mem_neighbors G x y).mpr edge, same⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, sameBlock, same⟩)
  calc
    _ ≤ (near∪inside).card := Finset.card_le_card send
    _ ≤ near.card+inside.card := Finset.card_union_le _ _
    _ ≤ K+K := Nat.add_le_add neighborsBound blockBound
    _ = _ := by omega

def isolated (x : V) (bits : Bits V) : Bool :=
  !((competitors G missing block eligible x).toList.any (fun y => bits (index V y)))

def kept (x : V) (bits : Bits V) : Bool :=
  decide (x ∈ eligible) && (bits (index V x) && isolated G missing block eligible x bits)

theorem kept_eq_true {x : V} {bits : Bits V} :
    kept G missing block eligible x bits = true ↔
      x ∈ eligible ∧ bits (index V x) = true ∧
        ∀ y ∈ competitors G missing block eligible x, bits (index V y) = false := by
  simp [kept, isolated, Bool.and_eq_true, List.any_eq_false]

theorem kept_different_colors {x y : V} {bits : Bits V}
    (hx : kept G missing block eligible x bits = true) (hy : kept G missing block eligible y bits = true)
    (different : x ≠ y) (close : G.Adj x y ∨ block y = block x) :
    missing x ≠ missing y := by
  intro eq
  have hX := (kept_eq_true G missing block eligible).mp hx
  have hY := (kept_eq_true G missing block eligible).mp hy
  have rival : y ∈ competitors G missing block eligible x :=
    Finset.mem_filter.mpr ⟨hY.1, different.symm, eq.symm, close⟩
  rw [hX.2.2 y rival] at hY
  exact Bool.false_ne_true hY.2.1

def keptRows (rows : Finset V) (bits : Bits V) : Finset V :=
  rows.filter (fun x => kept G missing block eligible x bits)

def keptColors (rows : Finset V) (bits : Bits V) : Finset C :=
  (keptRows G missing block eligible rows bits).image missing

theorem mem_keptColors (rows : Finset V) (bits : Bits V) (c : C) :
    c ∈ keptColors G missing block eligible rows bits ↔
      ∃ x ∈ keptRows G missing block eligible rows bits, missing x = c := by
  simp only [keptColors, Finset.mem_image]

theorem keptColors_card (rows : Finset V) (t : B) (oneBlock : ∀ x ∈ rows, block x = t) (bits : Bits V) :
    (keptColors G missing block eligible rows bits).card = (keptRows G missing block eligible rows bits).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy same
  obtain ⟨rowX, keepX⟩ := Finset.mem_filter.mp hx
  obtain ⟨rowY, keepY⟩ := Finset.mem_filter.mp hy
  by_contra distinct
  exact kept_different_colors G missing block eligible keepX keepY distinct
    (Or.inr ((oneBlock y rowY).trans (oneBlock x rowX).symm)) same

def trial (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (_ : Fin (Fintype.card V)) : FiniteProbability Bool :=
  bernoulli p p0 p1

def law (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) : FiniteProbability (Bits V) :=
  independentTrials (trial (V := V) p p0 p1)

omit [DecidableEq V] in
theorem activation_mass (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : V) :
    (law p p0 p1).mass (fun bits => bits (index V x)) = p := by
  exact (mass_coordinate (domain := fun _ => Bool) (trial p p0 p1) (index V x) id).trans
    (mass_bernoulli_true p p0 p1)

omit [Fintype V] [DecidableEq V] in
theorem any_eq_of_agrees {A : Type u} (l : List A) {f g : A → Bool}
    (same : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hit⟩
    exact ⟨x, hx, (same x hx).symm.trans hit⟩
  · rintro ⟨x, hx, hit⟩
    exact ⟨x, hx, (same x hx).trans hit⟩

theorem isolated_depends (x : V) :
    FiniteProbability.DependsOn (isolated G missing block eligible x)
      (fun i => (index V).symm i ∈ competitors G missing block eligible x) := by
  intro a b agree
  have same (y : V) (hy : y ∈ (competitors G missing block eligible x).toList) :
      a (index V y) = b (index V y) := by
    apply agree
    simpa only [Equiv.symm_apply_apply] using Finset.mem_toList.mp hy
  unfold isolated
  congr 1
  exact any_eq_of_agrees _ same

/-- Each neutral decision reads only coins indexed by its own missing color. -/
theorem kept_depends (x : V) :
    FiniteProbability.DependsOn (kept G missing block eligible x) (fun i => missing ((index V).symm i) = missing x) := by
  intro a b agree
  have own : a (index V x) = b (index V x) := agree _ (by simp)
  have without : isolated G missing block eligible x a = isolated G missing block eligible x b :=
    isolated_depends G missing block eligible x a b fun i here =>
      agree i (competitors_color G missing block eligible here)
  simp only [kept, own, without]

theorem kept_mass_upper (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : V) :
    (law p p0 p1).mass (kept G missing block eligible x) ≤ p := by
  calc
    _ ≤ (law p p0 p1).mass (fun bits => bits (index V x)) :=
      FiniteProbability.mass_mono _ (fun _ keep => ((kept_eq_true G missing block eligible).mp keep).2.1)
    _ = _ := activation_mass p p0 p1 x

theorem kept_mass_lower (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) {x : V} (available : x ∈ eligible) :
    p*(1-((competitors G missing block eligible x).card : Rat)*p) ≤
      (law p p0 p1).mass (kept G missing block eligible x) := by
  let P := law (V := V) p p0 p1
  let others := (competitors G missing block eligible x).toList
  let events : List (Bits V → Bool) := others.map (fun y bits => bits (index V y))
  have noOthers : (1 : Rat)-((competitors G missing block eligible x).card : Rat)*p ≤
      P.mass (isolated G missing block eligible x) := by
    have bound := P.mass_any_le events
    have asList (bits : Bits V) : events.any (fun e => e bits) = others.any fun y => bits (index V y) := by
      simp [events, List.any_map, Function.comp_def]
    have total : (events.map P.mass).sum =
        ((competitors G missing block eligible x).card : Rat)*p := by
      simp [events, List.map_map, Function.comp_def, P, activation_mass, others]
    rw [total, funext asList] at bound
    unfold isolated
    rw [P.mass_not]
    exact sub_le_sub_left bound _
  have keptEvent : kept G missing block eligible x =
      (fun bits => bits (index V x) && isolated G missing block eligible x bits) := by
    funext bits
    simp [kept, available]
  have independent : P.mass (fun bits => bits (index V x) && isolated G missing block eligible x bits) =
      P.mass (fun bits => bits (index V x)) * P.mass (isolated G missing block eligible x) := by
    apply mass_and_of_disjoint_coordinates (trial p p0 p1) _ _ (· = index V x)
      (fun i => (index V).symm i ∈ competitors G missing block eligible x)
    · exact fun _ _ eq => eq _ rfl
    · exact isolated_depends G missing block eligible x
    · intro i eq present
      subst i
      rw [Equiv.symm_apply_apply] at present
      exact competitors_ne G missing block eligible present rfl
  change _ ≤ P.mass (kept G missing block eligible x)
  have activation : P.mass (fun bits => bits (index V x)) = p := activation_mass p p0 p1 x
  rw [keptEvent, independent, activation]
  exact mul_le_mul_of_nonneg_left noOthers p0

end
end WeakTotalColoring.NeutralSelection
