import WeakTotalColoring.MatchingOscillation
import WeakTotalColoringMathlib.FiniteProductConcentration
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.Nibble

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability
open ConflictCleanup

universe u v

variable {S : Type u} {Seed : Type v} {n : Nat} {R : Relations (Fin n)}

def finalUncovered (H : MultiHypergraph S (Fin n)) (rules : Nat → LocalRule R Seed)
    (initial : State R) (rounds : Nat) (fallback : Seed) (row : List S)
    (stream : Fin n → Fin rounds → Seed) : ℝ :=
  ((LocalRule.runLocal rules (timeSeeds rounds fallback stream) initial rounds).uncoveredCount
    (fun i s => H.contains i s = true) row : ℝ)

private def readOscillation (sites : Finset (Fin n)) (bound : ℝ) (i : Nat) : ℝ :=
  if ∃ j ∈ sites, j.val = i then bound else 0

private theorem readOscillation_fin (sites : Finset (Fin n)) (bound : ℝ) (i : Fin n) :
    readOscillation sites bound i.val = if i ∈ sites then bound else 0 := by
  have same : (∃ j ∈ sites, (j : Fin n).val = i.val) ↔ i ∈ sites := by
    exact ⟨fun ⟨j, h, eq⟩ => (Fin.ext eq : j = i) ▸ h, fun h => ⟨i, h, rfl⟩⟩
  simp [readOscillation, same]

private theorem readOscillation_sum_sq (sites : Finset (Fin n)) (bound : ℝ) :
    ∑ i ∈ Finset.range n, (readOscillation sites bound i) ^ 2 =
      (sites.card : ℝ) * bound ^ 2 := by
  have sum_eq : (∑ i : Fin n, (readOscillation sites bound i.val) ^ 2) =
      ∑ i ∈ Finset.range n, (readOscillation sites bound i) ^ 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i mem
    simp only [dif_pos (Finset.mem_range.mp mem)]
  rw [← sum_eq]
  have component (i : Fin n) :
      (readOscillation sites bound i.val) ^ 2 = if i ∈ sites then bound ^ 2 else 0 := by
    rw [readOscillation_fin]
    by_cases h : i ∈ sites <;> simp [h]
  simp_rw [component]
  rw [← Finset.sum_filter]
  have same : ((Finset.univ : Finset (Fin n)).filter fun i => i ∈ sites) = sites := by ext i; simp
  rw [same, Finset.sum_const, nsmul_eq_mul]

/-- Final coverage rows have exponential concentration using only the
items near the row. This estimate treats a whole item history as one
independent coordinate and does not depend on the total host size. -/
theorem finalUncovered_upper_tail (H : MultiHypergraph S (Fin n)) (neighbors : Fin n → List (Fin n))
    (adjacent : ∀ i j, j ∈ neighbors i ↔ R.Neighbor i j)
    (cap : Nat) (cap0 : 0 < cap) (degree : ∀ i, (neighbors i).length ≤ cap)
    {k : Nat} (k0 : 0 < k) (uniform : H.IsUniform k) (rules : Nat → LocalRule R Seed)
    (initial : State R) (rounds : Nat) (fallback : Seed) (row : List S) (nodup : row.Nodup)
    (trials : Fin n → FiniteProbability (Fin rounds → Seed))
    (M V z : ℝ) (_V0 : 0 < V) (z0 : 0 < z)
    (variance : (((rowItems H row).length * cap ^ (2 * rounds) : Nat) : ℝ) *
      (((cap ^ (2 * rounds) * k : Nat) : ℝ) ^ 2) ≤ V)
    (meanLe : (FiniteProbability.independentTrials trials).toReal.expectation
      (finalUncovered H rules initial rounds fallback row) ≤ M) :
    (FiniteProbability.independentTrials trials).toReal.mass
      (fun stream => M + z ≤ finalUncovered H rules initial rounds fallback row stream) ≤
      2 * Real.exp (-(2 * z ^ 2) / V) := by
  let P := (FiniteProbability.independentTrials trials).toReal
  let f := finalUncovered H rules initial rounds fallback row
  let sites := (rowInputs H neighbors (2 * rounds) row).toFinset
  let bound : ℝ := ((cap ^ (2 * rounds) * k : Nat) : ℝ)
  have bound0 : 0 < bound := by
    change (0 : ℝ) < ((cap ^ (2 * rounds) * k : Nat) : ℝ)
    exact_mod_cast (show 0 < cap ^ (2 * rounds) * k from Nat.mul_pos (Nat.pow_pos cap0) k0)
  by_cases nonempty : sites.Nonempty
  · let draws := fun j : Nat => if hj : j < n then trials ⟨j, hj⟩
      else FiniteProbability.point (fun _ => fallback)
    let c := readOscillation sites bound
    have hOsc (i : Fin n) (x y : Fin n → Fin rounds → Seed) (hs : ∀ j, j ≠ i → x j = y j) :
        f x ≤ f y + c i.val := by
      have bounded := uncoveredCount_after_change_le H neighbors adjacent cap degree uniform rules initial
        rounds fallback row nodup i x y hs
      dsimp only at bounded
      change f x ≤ f y + readOscillation sites bound i.val
      rw [readOscillation_fin]
      by_cases hit : i ∈ sites
      · have h : i ∈ rowInputs H neighbors (2 * rounds) row := List.mem_toFinset.mp hit
        rw [if_pos hit]
        rw [if_pos h] at bounded
        dsimp [f, finalUncovered, bound]
        exact_mod_cast bounded
      · have h : i ∉ rowInputs H neighbors (2 * rounds) row := fun mem => hit (List.mem_toFinset.mpr mem)
        rw [if_neg hit]
        rw [if_neg h] at bounded
        dsimp [f, finalUncovered]
        exact_mod_cast bounded
    have c0 : ∀ j < n, 0 ≤ c j := fun j _ => by unfold c readOscillation; split <;> positivity
    have var0 : 0 < ∑ j ∈ Finset.range n, (c j) ^ 2 := by
      rw [readOscillation_sum_sq]
      have pos : (0 : ℝ) < sites.card := by exact_mod_cast Finset.card_pos.mpr nonempty
      exact mul_pos pos (pow_pos bound0 _)
    have varLe : ∑ j ∈ Finset.range n, (c j) ^ 2 ≤ V := by
      rw [readOscillation_sum_sq]
      have count : (sites.card : ℝ) ≤ (((rowItems H row).length * cap ^ (2 * rounds) : Nat) : ℝ) := by
        exact_mod_cast (List.toFinset_card_le _).trans (rowInputs_length_le H neighbors _ cap degree row)
      exact (mul_le_mul_of_nonneg_right count (sq_nonneg bound)).trans variance
    have drawsEq : (fun i : Fin n => draws i.val) = trials := by
      funext i
      simp [draws, i.isLt]
    have tail := FiniteProbability.finite_mcdiarmid_independentTrials draws n (fun _ => fallback)
      f c hOsc c0 var0 z0
    rw [drawsEq] at tail
    have intoCentered : P.mass (fun x => M + z ≤ f x) ≤
        P.mass (fun x => z ≤ |f x - P.expectation f|) := by
      apply P.mass_mono_of_event_imp
      intro x excess
      change P.expectation f ≤ M at meanLe
      linarith only [excess, meanLe, le_abs_self (f x - P.expectation f)]
    have exponent :
        -(2 * z ^ 2) / (∑ j ∈ Finset.range n, (c j) ^ 2) ≤ -(2 * z ^ 2) / V := by
      have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * z ^ 2 by positivity) var0 varLe
      simpa only [neg_div] using neg_le_neg h
    exact (intoCentered.trans tail).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by positivity))
  · have noIncidence (s : S) (listed : s ∈ row) (i : Fin n) : H.contains i s ≠ true := by
      intro hit
      apply nonempty
      refine ⟨i, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨i, ?_, ?_⟩)⟩
      · exact (mem_rowItems row i).mpr ⟨s, listed, hit⟩
      · exact (mem_ballList_iff R neighbors adjacent _ _ _).mpr (R.within_self _ _)
    have constant : f = fun _ => (row.length : ℝ) := by
      funext stream
      unfold f finalUncovered State.uncoveredCount State.count
      rw [List.filter_eq_self.mpr]
      intro s listed
      simp only [decide_eq_true_iff]
      rintro ⟨i, _, hit⟩
      exact noIncidence s listed i hit
    change P.expectation f ≤ M at meanLe
    rw [constant, expectation_const] at meanLe
    change P.mass (fun x => M + z ≤ f x) ≤ _
    rw [constant, mass_const, if_neg (by linarith only [z0, meanLe] : ¬ M + z ≤ (row.length : ℝ))]
    positivity

end
end WeakTotalColoring.Nibble
