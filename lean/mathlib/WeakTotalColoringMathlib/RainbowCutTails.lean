import WeakTotalColoring.Options
import WeakTotalColoringMathlib.BernoulliBoundedDifferences
import WeakTotalColoringMathlib.RainbowCutInfluence

namespace WeakTotalColoring.Rainbow.CutSampling

open FiniteProbability
open scoped BigOperators

universe u
variable {n : Nat}

private noncomputable def bitMean (prescribed : Option Bool) : ℝ :=
  match prescribed with
  | none => 1 / 2
  | some false => 0
  | some true => 1

private theorem bitMean_nonneg (p : Option Bool) : 0 ≤ bitMean p := by
  cases p with
  | none => norm_num [bitMean]
  | some b => cases b <;> simp [bitMean]

private theorem bitMean_le_one (p : Option Bool) : bitMean p ≤ 1 := by
  cases p with
  | none => norm_num [bitMean]
  | some b => cases b <;> simp [bitMean]

private theorem bitTrial_expectation (p : Option Bool) (f : Bool → ℝ) :
    (bitTrial p).toReal.expectation f = bitMean p * f true + (1 - bitMean p) * f false := by
  cases p with
  | none => unfold bitTrial RandomCut.fairBit bitMean; rw [expectation_toReal_bernoulli]; norm_num
  | some b => cases b <;> simp [bitMean, bitTrial]

theorem law_agrees_prescribed (prescribed : Fin n → Option Bool) :
    (law prescribed).AlmostSure (fun bits => ∀ i b, prescribed i = some b → bits i = b) := by
  exact almostSure_independentTrials (fun i => bitTrial (prescribed i))
    (fun i bit => ∀ b, prescribed i = some b → bit = b) (by
      intro i row mem _ b h
      have support : row ∈ (point b).support := by simpa [bitTrial, h] using mem
      obtain rfl : row = (b, 1) := List.mem_singleton.mp support
      rfl)

noncomputable def rate (length : Nat) (z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (2 * (9 * (length : ℝ) + 3 * z)))

namespace CountTest

variable {A : Type u} (T : CountTest A n)

private theorem variance_budget (p : Fin n → ℝ) (upper : ∀ i, p i ≤ 1) :
    ∑ i, p i * (T.oscillation i : ℝ) ^ 2 ≤ 9 * (T.terms.length : ℝ) := by
  have sum_bound : ∑ i, (T.oscillation i : ℝ) ≤ 3 * (T.terms.length : ℝ) := by
    exact_mod_cast T.sum_oscillation_le_length
  calc
    _ ≤ ∑ i, 3 * (T.oscillation i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (T.oscillation i : ℝ) ≤ 3 := by exact_mod_cast T.oscillation_le_three i
      calc
        _ ≤ (T.oscillation i : ℝ) ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right (upper i) (sq_nonneg (T.oscillation i : ℝ))
        _ ≤ 3 * (T.oscillation i : ℝ) := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [sum_bound]

private theorem tail_one_direction (trials : Fin n → FiniteProbability Bool) (p : Fin n → ℝ)
    (lower : ∀ i, 0 ≤ p i)
    (marginal : ∀ i (g : Bool → ℝ), (trials i).toReal.expectation g = p i * g true + (1 - p i) * g false)
    (f : (Fin n → Bool) → ℝ)
    (osc : ∀ (i : Fin n) (x y : Fin n → Bool), (∀ j ≠ i, x j = y j) →
      f x ≤ f y + T.oscillation i)
    (V z : ℝ) (variance : ∑ i, p i * (T.oscillation i : ℝ) ^ 2 ≤ V) (positive : 0 < V) (hz : 0 < z) :
    ((independentTrials trials).toReal).mass
      (fun x => z ≤ f x - (independentTrials trials).toReal.expectation f) ≤ Real.exp (-(z ^ 2) / (2 * (V + 3 * z))) := by
  have tail := RealFiniteProbability.bernoulli_bounded_differences_tail
    (fun i => (trials i).toReal) p (fun i => (T.oscillation i : ℝ)) lower marginal f osc 3
    V z (by norm_num) (fun i => by exact_mod_cast T.oscillation_le_three i)
    positive variance hz
  change (independentTrials trials).toReal.mass
    (fun x => z ≤ f x - (independentTrials trials).toReal.expectation f) ≤ _
  rw [expectation_toReal_independentTrials]
  unfold RealFiniteProbability.mass at tail ⊢
  rw [expectation_toReal_independentTrials]
  exact tail

/-- The two-sided concentration bound depends on the test's term count,
with each coordinate appearing in at most three term roles. -/
theorem mass_deviation_with_variance (trials : Fin n → FiniteProbability Bool) (p : Fin n → ℝ)
    (lower : ∀ i, 0 ≤ p i)
    (marginal : ∀ i (g : Bool → ℝ), (trials i).toReal.expectation g = p i * g true + (1 - p i) * g false)
    (V z : ℝ) (variance : ∑ i, p i * (T.oscillation i : ℝ) ^ 2 ≤ V) (positive : 0 < V) (hz : 0 < z) :
    let P := (independentTrials trials).toReal
    P.mass (fun x => z ≤ |(T.evaluate x : ℝ) - P.expectation (fun y => (T.evaluate y : ℝ))|) ≤
      2 * Real.exp (-(z ^ 2) / (2 * (V + 3 * z))) := by
  let P := (independentTrials trials).toReal
  let f (bits : Fin n → Bool) : ℝ := T.evaluate bits
  have osc (i : Fin n) (x y : Fin n → Bool) (agree : ∀ j ≠ i, x j = y j) :
      f x ≤ f y + T.oscillation i := by
    dsimp [f]
    exact_mod_cast T.change_le_oscillation i x y agree
  have up := T.tail_one_direction trials p lower marginal f osc V z variance positive hz
  have down := T.tail_one_direction trials p lower marginal (fun x => -f x) (fun i x y agree => by
    have backwards := osc i y x (fun j different => (agree j different).symm)
    linarith only [backwards]) V z variance positive hz
  have mean_neg : P.expectation (fun x => -f x) = -P.expectation f := by
    simpa only [neg_one_mul] using P.expectation_mul (-1) f
  change P.mass (fun x => z ≤ -f x - P.expectation (fun y => -f y)) ≤ _ at down
  rw [mean_neg] at down
  change P.mass (fun x => z ≤ |f x - P.expectation f|) ≤ _
  calc
    _ ≤ P.mass (fun x => z ≤ f x - P.expectation f ∨ z ≤ -f x - -P.expectation f) := by
      apply P.mass_mono_of_almostSure
      intro row _ _ h
      rcases le_abs.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith only [h])
    _ ≤ _ := by
      have pair := P.mass_or_le (fun x => z ≤ f x - P.expectation f)
        (fun x => z ≤ -f x - -P.expectation f)
      linarith only [pair, up, down]

theorem mass_deviation_le_product (trials : Fin n → FiniteProbability Bool) (p : Fin n → ℝ)
    (lower : ∀ i, 0 ≤ p i) (upper : ∀ i, p i ≤ 1)
    (marginal : ∀ i (g : Bool → ℝ), (trials i).toReal.expectation g = p i * g true + (1 - p i) * g false)
    (length : Nat) (budget : T.terms.length ≤ length) (positive : 0 < length) (z : ℝ) (hz : 0 < z) :
    let P := (independentTrials trials).toReal
    P.mass (fun x => z ≤ |(T.evaluate x : ℝ) - P.expectation (fun y => (T.evaluate y : ℝ))|) ≤
      2 * rate length z :=
  T.mass_deviation_with_variance trials p lower marginal (9 * (length : ℝ)) z
    ((T.variance_budget p upper).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast budget) (by norm_num)))
    (by positivity) hz

theorem mass_deviation_le_uniform (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (V z : ℝ) (budget : 9 * (p : ℝ) * (T.terms.length : ℝ) ≤ V) (positive : 0 < V) (hz : 0 < z) :
    let P := (independentTrials (fun _ : Fin n => bernoulli p lo hi)).toReal
    P.mass (fun x => z ≤ |(T.evaluate x : ℝ) - P.expectation (fun y => (T.evaluate y : ℝ))|) ≤
      2 * Real.exp (-(z ^ 2) / (2 * (V + 3 * z))) := by
  apply T.mass_deviation_with_variance (fun _ => bernoulli p lo hi) (fun _ => (p : ℝ))
    (fun _ => by exact_mod_cast lo) (fun _ f => expectation_toReal_bernoulli p lo hi f) V z _ positive hz
  rw [← Finset.mul_sum]
  have base : ∑ i, (T.oscillation i : ℝ) ^ 2 ≤ 9 * (T.terms.length : ℝ) := by
    simpa only [one_mul] using T.variance_budget (fun _ => 1) (fun _ => le_rfl)
  have scaled := mul_le_mul_of_nonneg_left base (by exact_mod_cast lo : (0 : ℝ) ≤ (p : ℝ))
  exact scaled.trans (by linarith only [budget])

theorem mass_deviation_le (prescribed : Fin n → Option Bool) (length : Nat)
    (budget : T.terms.length ≤ length) (positive : 0 < length) (z : ℝ) (hz : 0 < z) :
    let P := (law prescribed).toReal
    P.mass (fun x => z ≤ |(T.evaluate x : ℝ) - P.expectation (fun y => (T.evaluate y : ℝ))|) ≤
      2 * rate length z :=
  T.mass_deviation_le_product (fun i => bitTrial (prescribed i)) (fun i => bitMean (prescribed i))
    (fun i => bitMean_nonneg (prescribed i)) (fun i => bitMean_le_one (prescribed i))
    (fun i => bitTrial_expectation (prescribed i)) length budget positive z hz

end CountTest

/-- Select one outcome avoiding a finite family of bad events and
respecting the original fixed bits. The event count need not depend
on the ambient cardinality of the graph. -/
theorem exists_avoiding_under {Ω : Type u} (P : FiniteProbability Ω) (property : Ω → Prop)
    (almostSure : P.AlmostSure property) (bad : List (Ω → Bool)) (delta : ℝ)
    (each : ∀ e ∈ bad, (P.mass e : ℝ) ≤ delta)
    (total : (bad.length : ℝ) * delta < 1) :
    ∃ bits : Ω, property bits ∧ ∀ e ∈ bad, e bits = false := by
  classical
  have sumBound : ((bad.map P.mass).sum : ℝ) ≤ (bad.length : ℝ) * delta := by
    induction bad with
    | nil => simp
    | cons e rest ih =>
      have a := each e List.mem_cons_self
      have b := ih (fun e he => each e (List.mem_cons_of_mem _ he)) (by
        have nonneg : 0 ≤ delta := (by exact_mod_cast P.mass_nonneg e : (0 : ℝ) ≤ (P.mass e : ℝ)).trans a
        exact (mul_le_mul_of_nonneg_right (by simp) nonneg).trans_lt total)
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [a, b]
  let anyBad (bits : Ω) : Bool := bad.any (fun e => e bits)
  have badMass : (P.mass anyBad : ℝ) < 1 := by
    have h : (P.mass anyBad : ℝ) ≤ ((bad.map P.mass).sum : ℝ) := by
      exact_mod_cast P.mass_any_le bad
    exact (h.trans sumBound).trans_lt total
  let good (bits : Ω) := decide (property bits) && !anyBad bits
  have same : P.mass good = P.mass (fun bits => !anyBad bits) := by
    unfold mass
    apply P.expectation_congr_of_almostSure
    exact almostSure.mono (fun _ h => by simp only [good, decide_eq_true h, Bool.true_and])
  have positive : 0 < P.mass good := by
    rw [same, P.mass_not]
    exact_mod_cast (sub_pos.mpr badMass)
  obtain ⟨row, _, succeeded⟩ := P.exists_of_mass_pos good positive
  obtain ⟨preserves, avoids⟩ := Bool.and_eq_true_iff.mp succeeded
  refine ⟨row.1, of_decide_eq_true preserves, ?_⟩
  have none : anyBad row.1 = false := by simpa using avoids
  intro e present
  by_contra hit
  have yes : anyBad row.1 = true :=
    List.any_eq_true.mpr ⟨e, present, Bool.eq_true_of_not_eq_false hit⟩
  simp [none] at yes

theorem exists_avoiding_with_prescribed (prescribed : Fin n → Option Bool)
    (bad : List ((Fin n → Bool) → Bool)) (delta : ℝ)
    (each : ∀ e ∈ bad, ((law prescribed).mass e : ℝ) ≤ delta)
    (total : (bad.length : ℝ) * delta < 1) :
    ∃ bits : Fin n → Bool, (∀ i b, prescribed i = some b → bits i = b) ∧ ∀ e ∈ bad, e bits = false :=
  exists_avoiding_under (law prescribed) _ (law_agrees_prescribed prescribed) bad delta each total

end WeakTotalColoring.Rainbow.CutSampling
