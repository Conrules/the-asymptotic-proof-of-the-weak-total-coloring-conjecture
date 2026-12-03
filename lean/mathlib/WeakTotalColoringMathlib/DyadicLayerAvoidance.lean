import WeakTotalColoringMathlib.DyadicLayerConcentration
import WeakTotalColoringMathlib.DyadicLayerWeights

namespace WeakTotalColoring
namespace DyadicLayers

universe u v w

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

/-- A row and one of its exposure layers. -/
structure Layer (n : ℕ) (A : Type u) where
  prior : Finset (Fin n)
  fresh : Finset (Fin n)
  statistic : (Fin n → A) → ℝ
  level : ℕ

namespace Layer

variable {n : ℕ} {A : Type u}

def reads (t : Layer n A) : Finset (Fin n) := t.prior ∪ t.fresh

def exponent (t : Layer n A) (B beta : ℝ) : ℝ :=
  B * (t.level : ℝ) + 5 * beta ^ 2 * (t.reads.card : ℝ)

def threshold (t : Layer n A) (B beta offset : ℝ) : ℝ :=
  dyadic t.level * Real.sqrt ((t.fresh.card : ℝ) * (t.exponent B beta + offset) / 2)

def weight (t : Layer n A) (B beta : ℝ) : ℝ :=
  Real.exp (-(B * (t.level : ℝ) + 4 * beta ^ 2 * (t.reads.card : ℝ)))

def bad (t : Layer n A) (draws : Fin n → FiniteProbability A) (B beta offset : ℝ)
    (x : Fin n → A) : Bool :=
  decide (t.threshold B beta offset < |increment draws t.prior t.fresh t.statistic x|)

theorem bad_depends (t : Layer n A) (draws : Fin n → FiniteProbability A) (B beta offset : ℝ) :
    FiniteProbability.DependsOn (t.bad draws B beta offset) (fun j => j ∈ t.reads) := by
  intro x y h
  unfold bad
  rw [increment_depends draws t.prior t.fresh t.statistic h]

theorem bad_mass_le (t : Layer n A) (draws : ℕ → FiniteProbability A) (default : A)
    (B beta offset : ℝ) (hB : 0 ≤ B) (hOffset : 0 < offset) (hExpOffset : 2 ≤ Real.exp offset)
    (hFresh : t.fresh.Nonempty)
    (hOsc : ∀ i ∈ t.fresh, ∀ x y : Fin n → A, (∀ j ≠ i, x j = y j) →
      t.statistic x ≤ t.statistic y + dyadic t.level) :
    let trials := fun j : Fin n => draws j.val
    ((independentTrials trials).mass (t.bad trials B beta offset) : ℝ) ≤
      t.weight B beta * Real.exp (-(beta ^ 2 * (t.reads.card : ℝ))) := by
  let trials := fun j : Fin n => draws j.val
  let P := (independentTrials trials).toReal
  let cap := t.threshold B beta offset
  let power := t.exponent B beta
  have hn : 0 < (t.fresh.card : ℝ) := by exact_mod_cast hFresh.card_pos
  have hd : 0 < dyadic t.level := dyadic_pos _
  have hPower : 0 ≤ power := by dsimp only [power, exponent]; positivity
  have hInside : 0 < (t.fresh.card : ℝ) * (power + offset) / 2 :=
    div_pos (mul_pos hn (add_pos_of_nonneg_of_pos hPower hOffset)) (by norm_num)
  have hCap : 0 < cap := mul_pos hd (Real.sqrt_pos.2 hInside)
  have hEq : -(2 * cap ^ 2) / ((t.fresh.card : ℝ) * dyadic t.level ^ 2) = -(power + offset) := by
    change -(2 * (dyadic t.level * Real.sqrt ((t.fresh.card : ℝ) * (power + offset) / 2)) ^ 2) /
      ((t.fresh.card : ℝ) * dyadic t.level ^ 2) = -(power + offset)
    rw [mul_pow, Real.sq_sqrt hInside.le]
    field_simp [hn.ne', hd.ne']
  have hBound := increment_abs_tail draws n default t.prior t.fresh hFresh t.statistic
    (dyadic t.level) cap hd hCap hOsc
  have hBool :
      (fun x => t.bad trials B beta offset x = true) =
        fun x => cap < |increment trials t.prior t.fresh t.statistic x| := by
    funext x
    simp [bad, cap]
  dsimp only
  rw [← mass_toReal, hBool]
  calc
    _ ≤ P.mass (fun x => cap ≤ |increment trials t.prior t.fresh t.statistic x|) :=
      P.mass_mono_of_almostSure (fun _ _ _ h => h.le)
    _ ≤ 2 * Real.exp (-(2 * cap ^ 2) / ((t.fresh.card : ℝ) * dyadic t.level ^ 2)) := hBound
    _ ≤ Real.exp (-power) := by
      rw [hEq, neg_add, Real.exp_add, Real.exp_neg offset]
      have hFactor : (2 : ℝ) * (Real.exp offset)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [one_mul] using hExpOffset)
      calc
        _ = Real.exp (-power) * (2 * (Real.exp offset)⁻¹) := by ring
        _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le hFactor
    _ = _ := by
      unfold weight
      rw [← Real.exp_add]
      congr 1
      dsimp only [power, exponent]
      ring

end Layer

/-- Avoid all nonempty layer failures along with an auxiliary family whose total weight is
at most the other half of the per-coordinate allowance. -/
theorem exists_avoiding_layers_and_auxiliary
    {n : ℕ} {A : Type u} {I : Type v} {J : Type w}
    (draws : ℕ → FiniteProbability A) (default : A)
    (events : Finset I) (layer : I → Layer n A)
    (auxiliary : Finset J) (auxRead : J → Finset (Fin n))
    (auxBad : J → (Fin n → A) → Bool) (auxWeight : J → ℝ)
    (B beta offset : ℝ)
    (hB : 0 ≤ B) (hBeta : beta ^ 2 ≤ 1) (hOffset : 0 < offset) (hExpOffset : 2 ≤ Real.exp offset)
    (hFresh : ∀ i ∈ events, (layer i).fresh.Nonempty)
    (hOsc : ∀ i ∈ events, ∀ j ∈ (layer i).fresh, ∀ x y : Fin n → A,
      (∀ k ≠ j, x k = y k) → (layer i).statistic x ≤ (layer i).statistic y + dyadic (layer i).level)
    (hLayerBudget : ∀ j : Fin n,
      (∑ i ∈ events.filter (fun i => j ∈ (layer i).reads), (layer i).weight B beta) < beta ^ 2 / 4)
    (hAuxRead : ∀ i ∈ auxiliary, (auxRead i).Nonempty)
    (hAuxLocal : ∀ i ∈ auxiliary, FiniteProbability.DependsOn (auxBad i) (fun j => j ∈ auxRead i))
    (hAuxWeight : ∀ i ∈ auxiliary, 0 ≤ auxWeight i)
    (hAuxBudget : ∀ j : Fin n, (∑ i ∈ auxiliary.filter (fun i => j ∈ auxRead i), auxWeight i) ≤ beta ^ 2 / 4)
    (hAuxMass : ∀ i ∈ auxiliary, ((independentTrials (fun j : Fin n => draws j.val)).mass (auxBad i) : ℝ) ≤
      auxWeight i * Real.exp (-(beta ^ 2 * ((auxRead i).card : ℝ)))) :
    ∃ x : Fin n → A, (∀ i ∈ events,
      |increment (fun j => draws j.val) (layer i).prior (layer i).fresh (layer i).statistic x| ≤
        (layer i).threshold B beta offset) ∧ (∀ i ∈ auxiliary, auxBad i x = false) := by
  let trials := fun j : Fin n => draws j.val
  let inLayer : I ↪ I ⊕ J := ⟨Sum.inl, fun _ _ => Sum.inl.inj⟩
  let inAux : J ↪ I ⊕ J := ⟨Sum.inr, fun _ _ => Sum.inr.inj⟩
  let tests := events.map inLayer ∪ auxiliary.map inAux
  let read : I ⊕ J → Finset (Fin n) := Sum.elim (fun i => (layer i).reads) auxRead
  let weight : I ⊕ J → ℝ := Sum.elim (fun i => (layer i).weight B beta) auxWeight
  let bad : I ⊕ J → (Fin n → A) → Bool := Sum.elim (fun i => (layer i).bad trials B beta offset) auxBad
  have hInLayer (s : Finset I) (i : I) : Sum.inl i ∈ s.map inLayer ↔ i ∈ s := by
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp h
      have hSame : j = i := Sum.inl.inj (show Sum.inl j = (Sum.inl i : I ⊕ J) from he)
      exact hSame ▸ hj
    · exact fun h => Finset.mem_map.mpr ⟨i, h, rfl⟩
  have hInAux (s : Finset J) (i : J) : Sum.inr i ∈ s.map inAux ↔ i ∈ s := by
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp h
      have hSame : j = i := Sum.inr.inj (show Sum.inr j = (Sum.inr i : I ⊕ J) from he)
      exact hSame ▸ hj
    · exact fun h => Finset.mem_map.mpr ⟨i, h, rfl⟩
  have hAwayLayer (s : Finset I) (i : J) : Sum.inr i ∉ s.map inLayer := by
    intro h
    obtain ⟨_, _, he⟩ := Finset.mem_map.mp h
    cases he
  have hAwayAux (s : Finset J) (i : I) : Sum.inl i ∉ s.map inAux := by
    intro h
    obtain ⟨_, _, he⟩ := Finset.mem_map.mp h
    cases he
  have hLeft (i : I) : Sum.inl i ∈ tests ↔ i ∈ events := by
    simp only [tests, Finset.mem_union, hInLayer, hAwayAux, or_false]
  have hRight (i : J) : Sum.inr i ∈ tests ↔ i ∈ auxiliary := by
    simp only [tests, Finset.mem_union, hInAux, hAwayLayer, false_or]
  have hDisj (l : Finset I) (r : Finset J) : Disjoint (l.map inLayer) (r.map inAux) := by
    apply Finset.disjoint_left.mpr
    intro e hl hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp hr
    cases he
  have hCombined (j : Fin n) :
      tests.filter (fun i => j ∈ read i) =
        (events.filter (fun i => j ∈ (layer i).reads)).map inLayer ∪
        (auxiliary.filter (fun i => j ∈ auxRead i)).map inAux := by
    ext i
    cases i with
    | inl i => simp only [Finset.mem_filter, hLeft, read, Sum.elim_inl, Finset.mem_union,
        hInLayer, hAwayAux, or_false]
    | inr i => simp only [Finset.mem_filter, hRight, read, Sum.elim_inr, Finset.mem_union,
        hInAux, hAwayLayer, false_or]
  have hBudget (j : Fin n) :
      (∑ i ∈ tests.filter (fun i => j ∈ read i), weight i) < beta ^ 2 / 2 := by
    rw [hCombined, Finset.sum_union (hDisj _ _), Finset.sum_map, Finset.sum_map]
    change (∑ i ∈ events.filter (fun i => j ∈ (layer i).reads), (layer i).weight B beta) +
      (∑ i ∈ auxiliary.filter (fun i => j ∈ auxRead i), auxWeight i) < _
    linarith only [hLayerBudget j, hAuxBudget j]
  have hRead (i : I ⊕ J) (hi : i ∈ tests) : (read i).Nonempty := by
    cases i with
    | inl l =>
      obtain ⟨j, hj⟩ := hFresh l ((hLeft l).mp hi)
      exact ⟨j, Finset.mem_union_right _ hj⟩
    | inr a => exact hAuxRead a ((hRight a).mp hi)
  have hLocal (i : I ⊕ J) (hi : i ∈ tests) : FiniteProbability.DependsOn (bad i) (fun j => j ∈ read i) := by
    cases i with
    | inl l => exact (layer l).bad_depends trials B beta offset
    | inr a => exact hAuxLocal a ((hRight a).mp hi)
  have hWeight (i : I ⊕ J) (hi : i ∈ tests) : 0 ≤ weight i := by
    cases i with
    | inl l => exact (Real.exp_pos _).le
    | inr a => exact hAuxWeight a ((hRight a).mp hi)
  have hMass (i : I ⊕ J) (hi : i ∈ tests) : ((independentTrials trials).mass (bad i) : ℝ) ≤
      weight i * Real.exp (-(beta ^ 2 * ((read i).card : ℝ))) := by
    cases i with
    | inl l =>
      have hit := (hLeft l).mp hi
      exact (layer l).bad_mass_le draws default B beta offset hB hOffset hExpOffset (hFresh l hit) (hOsc l hit)
    | inr a => exact hAuxMass a ((hRight a).mp hi)
  obtain ⟨x, hx⟩ := exists_avoiding_of_coordinate_weights trials tests read bad weight (beta ^ 2) hBeta
    hRead hLocal hWeight hBudget hMass
  refine ⟨x, ?_, fun i hi => hx (Sum.inr i) ((hRight i).mpr hi)⟩
  intro i hi
  have hGood := hx (Sum.inl i) ((hLeft i).mpr hi)
  change (layer i).bad trials B beta offset x = false at hGood
  exact le_of_not_gt (of_decide_eq_false hGood)

end
end DyadicLayers
end WeakTotalColoring
