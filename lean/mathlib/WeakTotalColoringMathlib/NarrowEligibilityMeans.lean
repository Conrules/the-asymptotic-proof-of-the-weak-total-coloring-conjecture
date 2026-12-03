import WeakTotalColoringMathlib.NarrowEligibility
import WeakTotalColoringMathlib.IndependentWeightedTail
import WeakTotalColoringMathlib.VirtualProposalKernel

namespace WeakTotalColoring.NarrowCells

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability

universe u v

/-- The weight of one exposed coordinate is the number of tested cells that it hits. -/
def cellHitCount {n : ℕ} {α : Type u} {Ω : Fin n → Type v}
    (cells : Finset α) (sources : Finset (Fin n)) (hit : (x : Fin n) → Ω x → α → Prop)
    (x : Fin n) (draw : Ω x) : ℕ :=
  if x ∈ sources then (cells.filter (hit x draw)).card else 0

theorem cellHitCount_eq_sum {n : ℕ} {α : Type u} {Ω : Fin n → Type v}
    (cells : Finset α) (sources : Finset (Fin n)) (hit : (x : Fin n) → Ω x → α → Prop)
    (x : Fin n) (draw : Ω x) :
    (cellHitCount cells sources hit x draw : ℝ) =
      ∑ cell ∈ cells, if x ∈ sources ∧ hit x draw cell then 1 else 0 := by
  by_cases hx : x ∈ sources
  · simp only [cellHitCount,if_pos hx]
    rw [Finset.sum_boole]
    apply congrArg (fun s : Finset α => (s.card : ℝ))
    ext cell
    simp [hx]
  · simp [cellHitCount,hx]

/-- Sum the hit probabilities cell by cell to bound the mean of the weighted score. -/
theorem sum_expectation_cellHitCount_le {n : ℕ} {α : Type u} {Ω : Fin n → Type v}
    (trials : (x : Fin n) → RealFiniteProbability (Ω x))
    (cells : Finset α) (sources : Finset (Fin n)) (hit : (x : Fin n) → Ω x → α → Prop)
    (rate : ℝ)
    (cellRate : ∀ cell ∈ cells, (∑ x ∈ sources, (trials x).mass (fun draw => hit x draw cell)) ≤ rate) :
    (∑ x, (trials x).expectation (fun draw => (cellHitCount cells sources hit x draw : ℝ))) ≤
      (cells.card : ℝ) * rate := by
  simp_rw [cellHitCount_eq_sum,expectation_finset_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ cell ∈ cells, ∑ x ∈ sources, (trials x).mass (fun draw => hit x draw cell) := by
      apply Finset.sum_congr rfl
      intro cell _
      calc
        _ = ∑ x, if x ∈ sources then (trials x).mass (fun draw => hit x draw cell) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x ∈ sources
          · simp only [hx,if_true,RealFiniteProbability.mass]
            apply congrArg _
            funext draw
            by_cases h : hit x draw cell <;> simp [h]
          · rw [if_neg hx]
            have hzero : (fun (draw : Ω x) => if x ∈ sources ∧ hit x draw cell then (1 : ℝ) else 0) =
                fun _ => 0 := funext (fun _ => if_neg (fun h => hx h.1))
            simp [hzero]
        _ = _ := by rw [← Finset.sum_filter]; simp
    _ ≤ ∑ _cell ∈ cells, rate := Finset.sum_le_sum cellRate
    _ = _ := by simp

/-- A per-cell hit-rate bound and a per-draw hit-count bound give a weighted
Chernoff estimate for all hits, counted with multiplicity. -/
theorem cellHit_upper_tail {n : ℕ} {α : Type u} {Ω : Fin n → Type v}
    (trials : (x : Fin n) → RealFiniteProbability (Ω x))
    (cells : Finset α) (sources : Finset (Fin n)) (hit : (x : Fin n) → Ω x → α → Prop)
    {rate margin : ℝ} {cap : ℕ}
    (nonempty : cells.Nonempty) (ratePos : 0 < rate) (marginPos : 0 < margin) (capPos : 0 < cap)
    (cellRate : ∀ cell ∈ cells, (∑ x ∈ sources, (trials x).mass (fun draw => hit x draw cell)) ≤ rate)
    (drawCap : ∀ x ∈ sources, ∀ draw, (cells.filter (hit x draw)).card ≤ cap) :
    (RealFiniteProbability.independentTrials trials).mass
      (fun a => (rate+margin)*(cells.card : ℝ) ≤
        ∑ x, (cellHitCount cells sources hit x (a x) : ℝ)) ≤
      Real.exp (-(margin^2)*(cells.card : ℝ)/(2*(cap : ℝ)*(rate+margin))) := by
  have cardPos : 0 < (cells.card : ℝ) := by exact_mod_cast nonempty.card_pos
  have capReal : 0 < (cap : ℝ) := by exact_mod_cast capPos
  have h := bounded_independent_sum_upper_tail trials
    (fun x draw => (cellHitCount cells sources hit x draw : ℝ)) capReal
    (mul_pos cardPos ratePos) (mul_pos cardPos marginPos)
    (fun x a _ _ => by
      obtain ⟨draw,weight⟩ := a
      change 0 ≤ (cellHitCount cells sources hit x draw : ℝ) ∧
        (cellHitCount cells sources hit x draw : ℝ) ≤ cap
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast (show cellHitCount cells sources hit x draw ≤ cap by
        by_cases hx : x ∈ sources
        · simpa only [cellHitCount,if_pos hx] using drawCap x hx draw
        · simp [cellHitCount,hx]))
    (sum_expectation_cellHitCount_le trials cells sources hit rate cellRate)
  have threshold : (rate+margin)*(cells.card : ℝ) = (cells.card : ℝ)*rate + (cells.card : ℝ)*margin := by ring
  have exponent : -((cells.card : ℝ)*margin)^2/(2*((cap : ℝ)*((cells.card : ℝ)*rate)+(cap : ℝ)*((cells.card : ℝ)*margin))) =
      -(margin^2)*(cells.card : ℝ)/(2*(cap : ℝ)*(rate+margin)) := by
    have hDenom : (cap : ℝ) * ((cells.card : ℝ)*rate) + (cap : ℝ)*((cells.card : ℝ)*margin) =
        (cells.card : ℝ) * (cap : ℝ) * (rate+margin) := by ring
    rw [hDenom]
    field_simp [cardPos.ne',capReal.ne',(add_pos ratePos marginPos).ne']
  rw [threshold,← exponent]
  exact h

end
end WeakTotalColoring.NarrowCells
