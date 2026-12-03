import WeakTotalColoringMathlib.NeutralRates

namespace WeakTotalColoring.NeutralSelection

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : Graph V) (missing : V → C) (block : V → B) (eligible : Finset V)

def rowMean (rows : Finset V) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) : ℝ :=
  (law (V := V) p p0 p1).toReal.expectation (fun bits => ((keptRows G missing block eligible rows bits).card : ℝ))

omit [DecidableEq C] in
theorem rowMean_le (rows : Finset V) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    rowMean G missing block eligible rows p p0 p1 ≤ (rows.card : ℝ)*(p:ℝ) := by
  unfold rowMean keptRows
  rw [expected_filter_count]
  calc
    _ ≤ ∑ _ ∈ rows, (p:ℝ) := Finset.sum_le_sum fun v _ => by
      exact_mod_cast kept_mass_upper G missing block eligible p p0 p1 v
    _ = _ := by simp

omit [DecidableEq C] in
theorem rowMean_ge (rows : Finset V) (K : Nat) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (crowd : ∀ x ∈ rows, (competitors G missing block eligible x).card ≤ 2*K) :
    ((rows ∩ eligible).card : ℝ)*(p:ℝ)*(1-(2*K:Nat)*(p:ℝ)) ≤
      rowMean G missing block eligible rows p p0 p1 := by
  unfold rowMean keptRows
  rw [expected_filter_count]
  have nonneg : (0:ℝ) ≤ (p:ℝ) := by exact_mod_cast p0
  calc
    _ = ∑ _ ∈ rows ∩ eligible, (p:ℝ)*(1-(2*K:Nat)*(p:ℝ)) := by simp [mul_assoc]
    _ ≤ ∑ x ∈ rows ∩ eligible, ((law p p0 p1).mass (kept G missing block eligible x) : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨row, allowed⟩ := Finset.mem_inter.mp hx
      have bound : ((competitors G missing block eligible x).card : ℝ) ≤ (2*K:Nat) := by
        exact_mod_cast crowd x row
      have lower : (p:ℝ)*(1-((competitors G missing block eligible x).card:ℝ)*(p:ℝ)) ≤
          ((law p p0 p1).mass (kept G missing block eligible x) : ℝ) := by
        exact_mod_cast kept_mass_lower G missing block eligible p p0 p1 allowed
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right bound nonneg) _) nonneg).trans lower
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      intro x _ _
      exact_mod_cast FiniteProbability.mass_nonneg (law (V := V) p p0 p1) (kept G missing block eligible x)

/-- The manuscript's (0.9mu) slack after both neutral-deletion tests.
Subsequent column exclusions can only reduce the head count further. -/
theorem head_slack_of_deviations (n : Nat) (rows cells : Nat) (mean headMean r : ℝ)
    (mean0 : 0 ≤ mean) (rSmall : r ≤ 0.08)
    (headBound : headMean ≤ (n:ℝ)-(2-r)*mean)
    (rowDeviation : |(rows:ℝ)-mean| ≤ 0.01*mean)
    (headDeviation : |(cells:ℝ)-headMean| ≤ 0.01*mean) (fits : rows ≤ n) :
    (cells:ℝ) ≤ ((n-rows : Nat):ℝ) - 0.9*mean := by
  have drift := mul_le_mul_of_nonneg_right rSmall mean0
  have rowAbove := (abs_le.mp rowDeviation).2
  have headAbove := (abs_le.mp headDeviation).2
  rw [Nat.cast_sub fits]
  nlinarith only [drift, headBound, rowAbove, headAbove]

end
end WeakTotalColoring.NeutralSelection
