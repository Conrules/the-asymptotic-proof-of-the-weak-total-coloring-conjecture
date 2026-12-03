import WeakTotalColoringMathlib.TalagrandDistance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace WeakTotalColoring.Talagrand

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability

universe u v

variable {n : Nat} {domain : Fin n → Type u}

abbrev Outcome (domain : Fin n → Type u) := (i : Fin n) → domain i

/-- Sum the certificate weights at the coordinates where a comparison
outcome differs from the certified outcome. -/
def weightedMismatch (x y : Outcome domain) (weight : Fin n → ℝ) : ℝ :=
  ∑ i, weight i * (if y i ≠ x i then 1 else 0)

private theorem expectation_sum {Ω : Type u} {A : Type v}
    (P : RealFiniteProbability Ω) (selected : Finset A) (f : A → Ω → ℝ) :
    P.expectation (fun y => ∑ i ∈ selected, f i y) = ∑ i ∈ selected, P.expectation (f i) := by
  induction selected using Finset.induction_on with
  | empty => simp
  | @insert i selected hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.sum_insert hi]
    rw [P.expectation_add, ih]

theorem expectation_weightedMismatch (x : Outcome domain) (weight : Fin n → ℝ)
    (Q : RealFiniteProbability (Outcome domain)) :
    Q.expectation (fun y => weightedMismatch x y weight) =
      ∑ i, weight i * Q.mass (fun y => y i ≠ x i) := by
  unfold weightedMismatch
  rw [expectation_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Q.expectation_mul]
  unfold RealFiniteProbability.mass
  apply congrArg (fun f => weight i * Q.expectation f)
  funext y
  by_cases h : y i ≠ x i <;> simp [h]

/-- The deterministic certificate required for linear Talagrand, restricted
to the outcomes on which the inequality is observable. -/
def ObservableOn (X : Outcome domain → ℝ) (good : Outcome domain → Prop) (r d : ℝ) : Prop :=
  ∀ x, good x → ∃ weight : Fin n → ℝ,
      (∀ i, 0 ≤ weight i) ∧ (∀ i, weight i ≤ d) ∧
      (∑ i, weight i) ≤ r * X x ∧
      ∀ y, good y → X x - weightedMismatch x y weight ≤ X y

/-- If a distribution is supported on good outcomes with X≤s−t, every
good certified point x with X(x)≥s has squared mean mismatch at least
t²/(r d s). The proof scales the certificate from X(x) down to s. -/
theorem certificate_mismatch_lower (X : Outcome domain → ℝ)
    (good : Outcome domain → Prop) (x : Outcome domain)
    (Q : RealFiniteProbability (Outcome domain)) (weight : Fin n → ℝ)
    {r d s t : ℝ} (rpos : 0 < r) (dpos : 0 < d) (tpos : 0 < t) (t_le_s : t ≤ s)
    (high : s ≤ X x)
    (weight_nonneg : ∀ i, 0 ≤ weight i) (weight_le : ∀ i, weight i ≤ d)
    (weight_sum : (∑ i, weight i) ≤ r * X x)
    (certificate : ∀ y, good y → X x - weightedMismatch x y weight ≤ X y)
    (lowerSupport : Q.AlmostSure (fun y => good y ∧ X y ≤ s - t)) :
    t ^ 2 / (r * d * s) ≤ squaredMismatch x Q := by
  have spos : 0 < s := tpos.trans_le t_le_s
  have xpos : 0 < X x := spos.trans_le high
  let a : ℝ := s / X x
  let scaled : Fin n → ℝ := fun i => a * weight i
  have a_nonneg : 0 ≤ a := div_nonneg spos.le xpos.le
  have a_le : a ≤ 1 := (div_le_one xpos).mpr high
  have scaled_nonneg (i : Fin n) : 0 ≤ scaled i := mul_nonneg a_nonneg (weight_nonneg i)
  have scaled_le (i : Fin n) : scaled i ≤ d :=
    (mul_le_of_le_one_left (weight_nonneg i) a_le).trans (weight_le i)
  have scaled_sum : (∑ i, scaled i) ≤ r * s := by
    simp only [scaled, ← Finset.mul_sum]
    calc
      a * (∑ i, weight i) ≤ a * (r * X x) := mul_le_mul_of_nonneg_left weight_sum a_nonneg
      _ = r * s := by
        dsimp only [a]
        field_simp
  have scaled_square_sum : (∑ i, scaled i ^ 2) ≤ r * d * s := by
    calc
      _ ≤ ∑ i, d * scaled i := Finset.sum_le_sum (fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (scaled_le i) (scaled_nonneg i))
      _ = d * (∑ i, scaled i) := (Finset.mul_sum ..).symm
      _ ≤ d * (r * s) := mul_le_mul_of_nonneg_left scaled_sum dpos.le
      _ = _ := by ring
  have hMismatch (y : Outcome domain) (goodY : good y) (low : X y ≤ s - t) :
      t ≤ weightedMismatch x y scaled := by
    have hOriginal : X x - s + t ≤ weightedMismatch x y weight := by
      linarith [certificate y goodY]
    have scaleIdentity : weightedMismatch x y scaled = a * weightedMismatch x y weight := by
      unfold weightedMismatch
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_assoc a (weight i) _
    rw [scaleIdentity]
    change t ≤ s / X x * weightedMismatch x y weight
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ xpos).2
    calc
      t * X x ≤ s * (X x - s + t) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr t_le_s)]
      _ ≤ s * weightedMismatch x y weight := mul_le_mul_of_nonneg_left hOriginal spos.le
  have hMean : t ≤ ∑ i, scaled i * Q.mass (fun y => y i ≠ x i) := by
    rw [← expectation_weightedMismatch, ← Q.expectation_const t]
    exact Q.expectation_mono_of_almostSure
      (lowerSupport.mono fun y ⟨hy, hlow⟩ => hMismatch y hy hlow)
  have hCauchy :
      (∑ i, scaled i * Q.mass (fun y => y i ≠ x i)) ^ 2 ≤
        (∑ i, scaled i ^ 2) * squaredMismatch x Q := by
    unfold squaredMismatch
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have score_nonneg : 0 ≤ squaredMismatch x Q := by
    unfold squaredMismatch
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (div_le_iff₀ (mul_pos (mul_pos rpos dpos) spos)).2
  calc
    t ^ 2 ≤ (∑ i, scaled i * Q.mass (fun y => y i ≠ x i)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hMean)
        (add_nonneg tpos.le (tpos.le.trans hMean))]
    _ ≤ (∑ i, scaled i ^ 2) * squaredMismatch x Q := hCauchy
    _ ≤ (r * d * s) * squaredMismatch x Q :=
      mul_le_mul_of_nonneg_right scaled_square_sum score_nonneg
    _ = _ := mul_comm _ _

theorem observable_mismatch_lower (X : Outcome domain → ℝ)
    (good : Outcome domain → Prop) {r d s t : ℝ}
    (observable : ObservableOn X good r d) (rpos : 0 < r) (dpos : 0 < d)
    (tpos : 0 < t) (t_le_s : t ≤ s) (x : Outcome domain) (goodX : good x)
    (high : s ≤ X x) (Q : RealFiniteProbability (Outcome domain))
    (lowerSupport : Q.AlmostSure (fun y => good y ∧ X y ≤ s - t)) :
    t ^ 2 / (r * d * s) ≤ squaredMismatch x Q := by
  obtain ⟨weight, nonneg, le, total, certificate⟩ := observable x goodX
  exact certificate_mismatch_lower X good x Q weight rpos dpos tpos t_le_s high
    nonneg le total certificate lowerSupport

/-- Turn the observable mismatch bound and a product exponential moment
into an upper bound on the product of the two good tail probabilities. -/
theorem event_product_bound_of_expMoment (P : RealFiniteProbability (Outcome domain))
    (X : Outcome domain → ℝ) (good : Outcome domain → Prop) {r d s t bound : ℝ}
    (observable : ObservableOn X good r d) (rpos : 0 < r) (dpos : 0 < d)
    (tpos : 0 < t) (t_le_s : t ≤ s)
    (near : Outcome domain → RealFiniteProbability (Outcome domain))
    (lowerSupport : ∀ x, (near x).AlmostSure (fun y => good y ∧ X y ≤ s - t))
    (moment : P.mass (fun y => good y ∧ X y ≤ s - t) *
      P.expectation (fun x => Real.exp (squaredMismatch x (near x) / 4)) ≤ bound) :
    P.mass (fun y => good y ∧ X y ≤ s - t) *
      P.mass (fun x => good x ∧ s ≤ X x) ≤
      bound * Real.exp (-(t ^ 2 / (r * d * s) / 4)) := by
  let low := fun y => good y ∧ X y ≤ s - t
  let high := fun x => good x ∧ s ≤ X x
  let value := fun x => Real.exp (squaredMismatch x (near x) / 4)
  let cutoff := Real.exp (t ^ 2 / (r * d * s) / 4)
  have cutoff_pos : 0 < cutoff := Real.exp_pos _
  have value_nonneg : P.AlmostSure (fun x => 0 ≤ value x) := by
    intro row hr hw
    exact (Real.exp_pos _).le
  have on_high : P.AlmostSure (fun x => high x → cutoff ≤ value x) := by
    rintro row hr hw ⟨goodX, highX⟩
    have h := observable_mismatch_lower X good observable rpos dpos tpos t_le_s row.1 goodX
      highX (near row.1) (lowerSupport row.1)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h (by norm_num))
  have tail := P.mass_le_expectation_div high value cutoff cutoff_pos value_nonneg on_high
  change P.mass low * P.mass high ≤ bound * Real.exp (-(t ^ 2 / (r * d * s) / 4))
  calc
    _ ≤ P.mass low * (P.expectation value / cutoff) :=
      mul_le_mul_of_nonneg_left tail (P.mass_nonneg _)
    _ = (P.mass low * P.expectation value) / cutoff := (mul_div_assoc ..).symm
    _ ≤ bound / cutoff := div_le_div_of_nonneg_right moment cutoff_pos.le
    _ = _ := by
      dsimp only [cutoff]
      rw [div_eq_mul_inv, Real.exp_neg]


section CountingCertificates

variable {A : Type v}

private def countedSet (items : Finset A) (counts : Outcome domain → A → Prop)
    (x : Outcome domain) : Finset A := items.filter (counts x)

/-- The finite statistic obtained by counting the listed objects. -/
def countingStatistic (items : Finset A) (counts : Outcome domain → A → Prop)
    (x : Outcome domain) : ℝ :=
  ((countedSet items counts x).card : ℝ)

private def witnessDegree (items : Finset A) (counts : Outcome domain → A → Prop)
    (cert : Outcome domain → A → Finset (Fin n)) (x : Outcome domain) (i : Fin n) : ℝ :=
  (((countedSet items counts x).filter fun a => i ∈ cert x a).card : ℝ)

private theorem witnessDegree_eq_sum (items : Finset A) (counts : Outcome domain → A → Prop)
    (cert : Outcome domain → A → Finset (Fin n)) (x : Outcome domain) (i : Fin n) :
    witnessDegree items counts cert x i =
      ∑ a ∈ countedSet items counts x, if i ∈ cert x a then (1 : ℝ) else 0 := by
  unfold witnessDegree
  rw [← Finset.sum_filter]
  simp

/-- Positive counting certificates give linear observability. Each counted
object has a certificate of size at most r. Keeping the certificate's
coordinates preserves that object, and each coordinate belongs to at most d
certificates. These hypotheses express the multiplicity charging argument. -/
theorem observable_counting_statistic (items : Finset A)
    (counts : Outcome domain → A → Prop) (good : Outcome domain → Prop)
    (cert : Outcome domain → A → Finset (Fin n)) (r d : ℕ)
    (size : ∀ x, good x → ∀ a ∈ items, counts x a → (cert x a).card ≤ r)
    (degree : ∀ x, good x → ∀ i,
      (items.filter (fun a => counts x a ∧ i ∈ cert x a)).card ≤ d)
    (keeps : ∀ x y, good x → good y → ∀ a ∈ items, counts x a →
      (∀ i ∈ cert x a, y i = x i) → counts y a) :
    ObservableOn (countingStatistic items counts) good (r : ℝ) (d : ℝ) := by
  intro x goodX
  let counted := countedSet items counts x
  let weight := witnessDegree items counts cert x
  refine ⟨weight, ?_, ?_, ?_, ?_⟩
  · intro i
    change (0 : ℝ) ≤ (((counted.filter fun a => i ∈ cert x a).card : ℕ) : ℝ)
    positivity
  · intro i
    have h : counted.filter (fun a => i ∈ cert x a) =
        items.filter (fun a => counts x a ∧ i ∈ cert x a) := by
      ext a
      simp [counted, countedSet, and_assoc]
    change (((counted.filter fun a => i ∈ cert x a).card : ℕ) : ℝ) ≤ (d : ℝ)
    rw [h]
    exact_mod_cast degree x goodX i
  · have hsum : (∑ i, weight i) = ∑ a ∈ counted, ((cert x a).card : ℝ) := by
      simp_rw [weight, witnessDegree_eq_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp
    rw [hsum]
    calc
      _ ≤ ∑ _a ∈ counted, (r : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨hi, hx⟩ := Finset.mem_filter.mp ha
        exact_mod_cast size x goodX a hi hx
      _ = (r : ℝ) * countingStatistic items counts x := by
        simp [countingStatistic, counted, nsmul_eq_mul, mul_comm]
  · intro y goodY
    let still := countedSet items counts y
    let mismatch := fun i : Fin n => if y i ≠ x i then (1 : ℝ) else 0
    let perObject : A → ℝ := fun a => ∑ i,
      (if i ∈ cert x a then (1 : ℝ) else 0) * mismatch i
    have objectBound (a : A) (ha : a ∈ counted) :
        1 ≤ (if a ∈ still then (1 : ℝ) else 0) + perObject a := by
      have term_nonneg (i : Fin n) : 0 ≤
          (if i ∈ cert x a then (1 : ℝ) else 0) * mismatch i :=
        mul_nonneg (by split <;> norm_num) (by dsimp only [mismatch]; split <;> norm_num)
      by_cases remain : a ∈ still
      · have nonneg : 0 ≤ perObject a := Finset.sum_nonneg (fun i _ => term_nonneg i)
        simp [remain, nonneg]
      · have bad : ∃ i ∈ cert x a, y i ≠ x i := by
          by_contra! same
          obtain ⟨hi, hx⟩ := Finset.mem_filter.mp ha
          exact remain (Finset.mem_filter.mpr ⟨hi, keeps x y goodX goodY a hi hx same⟩)
        obtain ⟨i, hi, different⟩ := bad
        have one : 1 ≤ perObject a := by
          have h :=
            Finset.single_le_sum
              (s := (Finset.univ : Finset (Fin n)))
              (f := fun j => (if j ∈ cert x a then (1 : ℝ) else 0) * mismatch j)
              (fun j _ => term_nonneg j)
              (Finset.mem_univ i)
          simpa [perObject, mismatch, hi, different] using h
        simpa [remain] using one
    have surviveBound : (∑ a ∈ counted, if a ∈ still then (1 : ℝ) else 0) ≤ (still.card : ℝ) := by
      rw [← Finset.sum_filter]
      have hsub : counted.filter (fun a => a ∈ still) ⊆ still :=
        fun a h => (Finset.mem_filter.mp h).2
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card hsub
    have countMismatch : (∑ a ∈ counted, perObject a) = weightedMismatch x y weight := by
      unfold perObject weightedMismatch
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul]
      rw [show (∑ a ∈ counted, if i ∈ cert x a then (1 : ℝ) else 0) = weight i from
        (witnessDegree_eq_sum items counts cert x i).symm]
    have hCount :
        countingStatistic items counts x ≤ countingStatistic items counts y +
          weightedMismatch x y weight := by
      calc
        _ = ∑ _a ∈ counted, (1 : ℝ) := by simp [countingStatistic, counted]
        _ ≤ ∑ a ∈ counted, ((if a ∈ still then (1 : ℝ) else 0) + perObject a) :=
          Finset.sum_le_sum objectBound
        _ = (∑ a ∈ counted, if a ∈ still then (1 : ℝ) else 0) + weightedMismatch x y weight := by
          rw [Finset.sum_add_distrib, countMismatch]
        _ ≤ _ := add_le_add_left surviveBound _
    linarith

end CountingCertificates


end
end WeakTotalColoring.Talagrand
