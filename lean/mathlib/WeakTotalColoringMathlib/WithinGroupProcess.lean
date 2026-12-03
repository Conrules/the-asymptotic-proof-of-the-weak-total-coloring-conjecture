import WeakTotalColoringMathlib.WithinGroupRoundSelection

namespace WeakTotalColoring.OldColoringBasic

open KempeDeactivation KempeOccupancy
open scoped Classical BigOperators

noncomputable section

universe u v
variable {V : Type u} {T : Type v} {G : Graph V} {D : Nat} [DecidableEq V]

/-- Remaining one-vertex probabilities for each final color. -/
structure Profile (D : Nat) where
  value : Fin (D + 1) → Vector D
  range : ∀ c a, 0 ≤ value c a ∧ value c a ≤ 1
  total : ∀ a, (∑ c, value c a) ≤ 1

/-- A fair coordinate switch, or a deterministic interchange when
`widthIndex = none`. -/
structure Stage (D : Nat) where
  pairing : Fin (D + 1) → Fin (D + 1)
  involutive : ∀ c, pairing (pairing c) = c
  widthIndex : Option Nat

namespace Stage

def before (s : Stage D) (p : Profile D) : Profile D where
  value c a := match s.widthIndex with
    | none => p.value c (s.pairing a)
    | some _ => (p.value c a + p.value c (s.pairing a)) / 2
  range c a := by
    cases s.widthIndex with
    | none => exact p.range _ _
    | some j => exact ⟨by linarith [(p.range c a).1, (p.range c (s.pairing a)).1],
        by linarith [(p.range c a).2, (p.range c (s.pairing a)).2]⟩
  total a := by
    cases s.widthIndex with
    | none => exact p.total _
    | some j =>
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      linarith [p.total a, p.total (s.pairing a)]

def weightedError (s : Stage D) : ℝ := s.widthIndex.elim 0 (fun j => roundError j * D)

def occupancyLoss (s : Stage D) (D₂ : Nat) : ℝ := s.weightedError + s.widthIndex.elim 0 (fun _ => (D₂ : ℝ))

def absenceError (s : Stage D) : ℝ := s.widthIndex.elim 0 (fun _ => KempeAbsence.tolerance D)

theorem weightedError_nonneg (s : Stage D) : 0 ≤ s.weightedError := by
  unfold weightedError
  cases s.widthIndex with
  | none => exact le_rfl
  | some j =>
    exact mul_nonneg (by unfold roundError; positivity) (Nat.cast_nonneg _)

end Stage

/-- The current edge coloring and the still-active leaves of each star. -/
structure State (G : Graph V) (D : Nat) where
  coloring : EdgeColoring G (Fin (D + 1))
  active : V → Finset V
  neighbor : ∀ v x, x ∈ active v → G.Adj v x

abbrev State.missing (s : State G D) (regular : G.Regular D) (x : V) := s.coloring.missingColor regular x

def State.inGroups (s : State G D) (regular : G.Regular D) (group : Fin (D + 1) → T) (assign : V → T) : Prop :=
  ∀ x, group (s.missing regular x) = assign x

structure State.Bounds (s : State G D) (regular : G.Regular D) (p : Profile D)
    (wMax fMin aMax : ℝ) : Prop where
  weighted : ∀ x c, 0 < p.value c (s.missing regular x) →
    codegreePotential G (fun y => p.value c (s.missing regular y)) x ≤ wMax
  occupancy : ∀ x c, 0 < p.value c (s.missing regular x) →
    fMin ≤ potential G s.active (fun y => p.value c (s.missing regular y)) x
  absence : ∀ x, KempeAbsence.potential (G := G) (fun c y => p.value c (s.missing regular y)) x ≤ aMax

/-- The geometry needed for a fair stage, expressed for every coloring
with the prescribed group assignment. -/
def Stage.Geometry (s : Stage D) (p : Profile D) (regular : G.Regular D)
    (group : Fin (D + 1) → T) (assign : V → T) : Prop :=
  ∀ j, s.widthIndex = some j → j < 160 ∧
    (∀ c a, |p.value c a - p.value c (s.pairing a)| ≤ 2 / (2 : ℝ) ^ (j + 1)) ∧
    ∀ current : State G D, current.inGroups regular group assign →
      (∀ r ∈ reachableRows current.coloring regular s.pairing p.value,
        codegreePotential G (preceding current.coloring regular s.pairing r.2) r.1 ≤ 1.001 * D) →
      ∀ coin, ∑ r ∈ reachableRows current.coloring regular s.pairing p.value,
        coinWeight current.coloring regular s.pairing r.2 r.1 coin / D ≤ 50

private theorem Stage.recolor_inGroups (s : Stage D) (regular : G.Regular D)
    (group : Fin (D + 1) → T) (assign : V → T) (preserve : ∀ c, group (s.pairing c) = group c)
    (current : State G D) (hCurrent : current.inGroups regular group assign)
    (bits : MixingPotentials.Coin G D → Bool) (x : V) :
    group ((KempeRound.recolor current.coloring s.pairing s.involutive bits).missingColor regular x) = assign x := by
  rw [KempeRound.recolor_missingColor]
  unfold KempeRound.applyColor
  split
  · rw [preserve]; exact hCurrent x
  · exact hCurrent x

set_option maxHeartbeats 800000 in
theorem Stage.advance (s : Stage D) (p : Profile D) (regular : G.Regular D) (group : Fin (D + 1) → T)
    (assign : V → T) (preserve : ∀ c, group (s.pairing c) = group c) (D₂ : Nat)
    (positive : 0 < D) (large : 2 ^ 50 ≤ D) (rate : (12 : ℝ) * ((Nat.log2 D : ℝ) + 1) ≤ D / (2 * 10 ^ 18))
    (small : (D₂ : ℝ) ≤ (D : ℝ) / 10 ^ 24) (codegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (geometry : s.Geometry p regular group assign)
    (current : State G D) (hCurrent : current.inGroups regular group assign) (w f a : ℝ)
    (bound : current.Bounds regular (s.before p) w f a) (wCap : w ≤ 1.001 * D) :
    ∃ next : State G D, next.inGroups regular group assign ∧
      next.Bounds regular p (w + s.weightedError) (f - s.occupancyLoss D₂) (a + s.absenceError) := by
  cases mode : s.widthIndex with
  | none =>
    let bits : MixingPotentials.Coin G D → Bool := fun _ => true
    let after := KempeRound.recolor current.coloring s.pairing s.involutive bits
    let next : State G D := ⟨after, current.active, current.neighbor⟩
    have eq (x : V) : next.missing regular x = s.pairing (current.missing regular x) := by
      change (KempeRound.recolor current.coloring s.pairing s.involutive bits).missingColor regular x = _
      rw [KempeRound.recolor_missingColor]
      rfl
    refine ⟨next, s.recolor_inGroups regular group assign preserve current hCurrent bits, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x c active
      simp only [eq] at active ⊢
      simpa [Stage.before, mode, Stage.weightedError] using bound.weighted x c (by simpa [Stage.before, mode] using active)
    · intro x c active
      simp only [eq] at active ⊢
      simpa [Stage.before, mode, Stage.occupancyLoss, Stage.weightedError, next] using
        bound.occupancy x c (by simpa [Stage.before, mode] using active)
    · intro x
      simp only [eq]
      simpa [Stage.before, mode, Stage.absenceError] using bound.absence x
  | some j =>
    obtain ⟨jSmall, swing, columns⟩ := geometry j mode
    let old := current.coloring
    let rows := reachableRows old regular s.pairing p.value
    have eq (c : Fin (D + 1)) (y : V) : (s.before p).value c (current.missing regular y) =
        preceding old regular s.pairing (p.value c) y := by simp [Stage.before, mode, preceding, trialValue, old]
    have prior (r : V × Vector D) (hr : r ∈ rows) :
        codegreePotential G (preceding old regular s.pairing r.2) r.1 ≤ 1.001 * D := by
      obtain ⟨c, he, reach⟩ := (mem_reachableRows old regular s.pairing p.value r.1 r.2).mp hr
      have h := bound.weighted r.1 c (by simpa only [eq, he] using reach)
      exact (by simpa only [eq, he] using h : codegreePotential G (preceding old regular s.pairing r.2) r.1 ≤ w).trans wCap
    have entry (r : V × Vector D) (hr : r ∈ rows) (coin : MixingPotentials.Coin G D) :
        coinWeight old regular s.pairing r.2 r.1 coin / D ≤ roundWidth j := by
      obtain ⟨c, he, _⟩ := (mem_reachableRows old regular s.pairing p.value r.1 r.2).mp hr
      have sw (y : V) : siteChange old regular s.pairing r.2 y ≤ 2 / (2 : ℝ) ^ (j + 1) := by
        rw [← he]
        simpa [siteChange, trialValue] using swing c (current.missing regular y)
      have raw := coinWeight_le_two_codegrees old regular s.pairing s.involutive r.2 D₂
        (2 / (2 : ℝ) ^ (j + 1)) (by positivity) codegree sw r.1 coin
      exact (div_le_div_of_nonneg_right raw (Nat.cast_nonneg D)).trans (normalized_swing_le_roundWidth positive small j)
    obtain ⟨bits, tests, absent⟩ := exists_tested_round old regular s.pairing positive s.involutive p.value p.range p.total
      current.active current.neighbor D₂ j codegree prior entry (columns current hCurrent prior) rate (auxiliary_budget_of_degree large jSmall)
    let after := KempeRound.recolor old s.pairing s.involutive bits
    let next : State G D := ⟨after, kept old regular s.pairing current.active,
      fun v x hx => current.neighbor v x (kept_subset old regular s.pairing current.active v hx)⟩
    have reach (x : V) (c : Fin (D + 1)) (positive : 0 < p.value c (next.missing regular x)) :
        (x, p.value c) ∈ rows := by
      apply (mem_reachableRows old regular s.pairing p.value x _).mpr
      refine ⟨c, rfl, ?_⟩
      change 0 < p.value c (after.missingColor regular x) at positive
      rw [KempeRound.recolor_missingColor] at positive
      unfold KempeRound.applyColor at positive
      unfold preceding trialValue
      simp only [Bool.false_eq_true, if_false, if_true]
      split at positive
      · linarith [(p.range c (current.missing regular x)).1]
      · linarith [(p.range c (s.pairing (current.missing regular x))).1]
    refine ⟨next, s.recolor_inGroups regular group assign preserve current hCurrent bits, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x c positive
      have test := (tests (x, p.value c) (reach x c positive)).1
      have prev := bound.weighted x c (by
        have h := ((mem_reachableRows old regular s.pairing p.value x _).mp (reach x c positive)).choose_spec.2
        simpa only [eq] using h)
      simp only [eq] at prev
      change codegreePotential G (fun y => p.value c (after.missingColor regular y)) x ≤ _
      simp only [Stage.weightedError, mode, Option.elim_some]
      linarith only [test, prev]
    · intro x c positive
      have test := (tests (x, p.value c) (reach x c positive)).2
      have prev := bound.occupancy x c (by
        have h := ((mem_reachableRows old regular s.pairing p.value x _).mp (reach x c positive)).choose_spec.2
        simpa only [eq] using h)
      simp only [eq] at prev
      change _ ≤ potential G (kept old regular s.pairing current.active) (fun y => p.value c (after.missingColor regular y)) x
      simp only [Stage.occupancyLoss, Stage.weightedError, mode, Option.elim_some]
      linarith only [test, prev]
    · intro x
      have prev := bound.absence x
      simp only [eq] at prev
      have test := absent x
      change KempeAbsence.potential (G := G) (fun c y => p.value c (after.missingColor regular y)) x ≤ _
      simp only [Stage.absenceError, mode, Option.elim_some]
      linarith only [test, prev]

end

end WeakTotalColoring.OldColoringBasic
