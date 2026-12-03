import WeakTotalColoringMathlib.TalagrandCertificates

namespace WeakTotalColoring.Talagrand

noncomputable section

open scoped Classical
open RealFiniteProbability

universe u

variable {Ω : Type u}

private theorem mass_mono_event (P : RealFiniteProbability Ω) {a b : Ω → Prop}
    (h : ∀ x, a x → b x) : P.mass a ≤ P.mass b := by
  unfold RealFiniteProbability.mass
  apply P.expectation_mono_of_almostSure
  intro row _ _
  by_cases ha : a row.1
  · simp [ha, h row.1 ha]
  · by_cases hb : b row.1 <;> simp [ha, hb]

private theorem mass_disjoint_add (P : RealFiniteProbability Ω) (a b : Ω → Prop)
    (disjoint : ∀ x, a x → b x → False) :
    P.mass a + P.mass b = P.mass (fun x => a x ∨ b x) := by
  unfold RealFiniteProbability.mass
  rw [← P.expectation_add]
  apply congrArg P.expectation
  funext x
  by_cases ha : a x
  · have hb : ¬ b x := fun h => disjoint x ha h
    simp [ha, hb]
  · by_cases hb : b x <;> simp [ha, hb]

/-- The two tails at a gap t on the good outcomes have exponentially
small probability product. The tensor proof supplies this property. -/
def HasTailSeparation (P : RealFiniteProbability Ω) (X : Ω → ℝ) (good : Ω → Prop)
    (b : ℝ) : Prop :=
  ∀ s t, 0 < t → t ≤ s →
    P.mass (fun y => good y ∧ X y ≤ s - t) * P.mass (fun x => good x ∧ s ≤ X x) ≤
      Real.exp (-(t ^ 2 / (4 * b * s)))

private theorem mass_good_half (P : RealFiniteProbability Ω) (good event : Ω → Prop)
    {θ : ℝ} (exception : P.mass (fun x => ¬ good x) ≤ θ)
    (half : (1 : ℝ) / 2 ≤ P.mass event) :
    (1 : ℝ) / 2 - θ ≤ P.mass (fun x => good x ∧ event x) := by
  have bound : P.mass event ≤ P.mass (fun x => good x ∧ event x) +
      P.mass (fun x => ¬ good x) := by
    apply le_trans _ (P.mass_or_le _ _)
    apply mass_mono_event P
    intro x hx
    by_cases hg : good x
    · exact .inl ⟨hg,hx⟩
    · exact .inr hg
  linarith

/-- Delcourt–Postle's finite median-tail bound with exceptional outcomes.
The two good-tail inequalities are added before using that their total
mass is at most one, so no smallness assumption on the exceptional mass
is needed. -/
theorem median_tail_of_separation (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (good : Ω → Prop) {b m t θ : ℝ} (bpos : 0 < b)
    (nonneg : P.AlmostSure (fun x => 0 ≤ X x)) (mnonneg : 0 ≤ m)
    (tpos : 0 < t) (exception : P.mass (fun x => ¬ good x) ≤ θ)
    (median_below : (1 : ℝ) / 2 ≤ P.mass (fun x => X x ≤ m))
    (median_above : (1 : ℝ) / 2 ≤ P.mass (fun x => m ≤ X x))
    (separation : HasTailSeparation P X good b) :
    P.mass (fun x => t < |X x - m|) ≤
      4 * Real.exp (-(t ^ 2 / (4 * b * (m + t)))) + 3 * θ := by
  let lower := fun x => good x ∧ X x < m - t
  let upper := fun x => good x ∧ m + t < X x
  let belowMedian := fun x => good x ∧ X x ≤ m
  let aboveMedian := fun x => good x ∧ m ≤ X x
  let eps := Real.exp (-(t ^ 2 / (4 * b * (m + t))))
  have eps_nonneg : 0 ≤ eps := (Real.exp_pos _).le
  have theta_nonneg : 0 ≤ θ := (P.mass_nonneg _).trans exception
  have belowHalf : (1 : ℝ) / 2 - θ ≤ P.mass belowMedian :=
    mass_good_half P good _ exception median_below
  have aboveHalf : (1 : ℝ) / 2 - θ ≤ P.mass aboveMedian :=
    mass_good_half P good _ exception median_above
  have upperBound : ((1 : ℝ) / 2 - θ) * P.mass upper ≤ eps := by
    have h := separation (m + t) t tpos (by linarith)
    have e : m + t - t = m := by ring
    rw [e] at h
    calc
      _ ≤ P.mass belowMedian * P.mass upper :=
        mul_le_mul_of_nonneg_right belowHalf (P.mass_nonneg _)
      _ ≤ P.mass belowMedian * P.mass (fun x => good x ∧ m + t ≤ X x) :=
        mul_le_mul_of_nonneg_left (mass_mono_event P (fun _ h => ⟨h.1,h.2.le⟩))
          (P.mass_nonneg _)
      _ ≤ eps := h
  have lowerBound : ((1 : ℝ) / 2 - θ) * P.mass lower ≤ eps := by
    by_cases htm : t ≤ m
    · have mpos : 0 < m := tpos.trans_le htm
      have h := separation m t tpos htm
      have denom : 4 * b * m ≤ 4 * b * (m + t) := by
        apply mul_le_mul_of_nonneg_left (by linarith)
        positivity
      have smallDenom : 0 < 4 * b * m := by positivity
      have exponent : Real.exp (-(t ^ 2 / (4 * b * m))) ≤ eps := by
        apply Real.exp_le_exp.mpr
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) smallDenom denom)
      calc
        _ ≤ P.mass aboveMedian * P.mass lower :=
          mul_le_mul_of_nonneg_right aboveHalf (P.mass_nonneg _)
        _ = P.mass lower * P.mass aboveMedian := mul_comm _ _
        _ ≤ P.mass (fun x => good x ∧ X x ≤ m - t) * P.mass aboveMedian :=
          mul_le_mul_of_nonneg_right (mass_mono_event P (fun _ h => ⟨h.1,h.2.le⟩))
            (P.mass_nonneg _)
        _ ≤ Real.exp (-(t ^ 2 / (4 * b * m))) := h
        _ ≤ eps := exponent
    · have lowerZero : P.mass lower = 0 := by
        unfold RealFiniteProbability.mass
        rw [← P.expectation_const (0 : ℝ)]
        apply P.expectation_congr_of_almostSure
        intro row inSupport positive
        have hx := nonneg row inSupport positive
        have empty : ¬ lower row.1 := by
          intro hl
          exact htm (by linarith [hl.2])
        simp [empty]
      rw [lowerZero, mul_zero]
      exact eps_nonneg
  have disjoint : ∀ x, lower x → upper x → False := by
    intro x hl hu
    linarith [hl.2, hu.2]
  have goodTotal : P.mass lower + P.mass upper ≤ 1 := by
    rw [mass_disjoint_add P lower upper disjoint]
    exact P.mass_le_one _
  have goodBound : P.mass lower + P.mass upper ≤ 4 * eps + 2 * θ := by
    have both := add_le_add lowerBound upperBound
    have exceptionTerm : θ * (P.mass lower + P.mass upper) ≤ θ * 1 :=
      mul_le_mul_of_nonneg_left goodTotal theta_nonneg
    nlinarith only [both, exceptionTerm]
  have tailsBound : P.mass (fun x => t < |X x - m|) ≤
      (P.mass lower + P.mass upper) + P.mass (fun x => ¬ good x) := by
    have incl : ∀ x, t < |X x - m| → (lower x ∨ upper x) ∨ ¬ good x := by
      intro x hx
      by_cases hg : good x
      · refine .inl ?_
        by_cases hSign : 0 ≤ X x - m
        · rw [abs_of_nonneg hSign] at hx
          exact .inr ⟨hg, by linarith⟩
        · rw [abs_of_nonpos (not_le.mp hSign).le] at hx
          exact .inl ⟨hg, by linarith⟩
      · exact .inr hg
    calc
      _ ≤ P.mass (fun x => (lower x ∨ upper x) ∨ ¬ good x) := mass_mono_event P incl
      _ ≤ P.mass (fun x => lower x ∨ upper x) + P.mass (fun x => ¬ good x) := P.mass_or_le _ _
      _ = _ := by rw [← mass_disjoint_add P lower upper disjoint]
  change P.mass (fun x => t < |X x - m|) ≤ 4 * eps + 3 * θ
  linarith

/-- Feed certificate observability into the median-tail statement when
the tensor exponential moment is available for every positive lower event. -/
theorem hasTailSeparation_of_certificate_moments {n : Nat} {domain : Fin n → Type u}
    (P : RealFiniteProbability (Outcome domain))
    (X : Outcome domain → ℝ) (good : Outcome domain → Prop) {r d : ℝ}
    (observable : ObservableOn X good r d) (rpos : 0 < r) (dpos : 0 < d)
    (moments : ∀ s t, 0 < t → t ≤ s → 0 < P.mass (fun y => good y ∧ X y ≤ s - t) →
      ∃ near : Outcome domain → RealFiniteProbability (Outcome domain),
        (∀ x, (near x).AlmostSure (fun y => good y ∧ X y ≤ s - t)) ∧
        P.mass (fun y => good y ∧ X y ≤ s - t) *
          P.expectation (fun x => Real.exp (squaredMismatch x (near x) / 4)) ≤ 1) :
    HasTailSeparation P X good (r * d) := by
  intro s t tpos ht
  by_cases lowPos : 0 < P.mass (fun y => good y ∧ X y ≤ s - t)
  · obtain ⟨near, support, hm⟩ := moments s t tpos ht lowPos
    have bound :=
      event_product_bound_of_expMoment P X good observable rpos dpos tpos ht near support hm
    have hexp : -(t ^ 2 / (r * d * s) / 4) = -(t ^ 2 / (4 * (r * d) * s)) := by
      rw [div_div]
      congr 1
      ring_nf
    rw [one_mul, hexp] at bound
    exact bound
  · have empty : P.mass (fun y => good y ∧ X y ≤ s - t) = 0 :=
      le_antisymm (not_lt.mp lowPos) (P.mass_nonneg _)
    rw [empty, zero_mul]
    exact (Real.exp_pos _).le


end
end WeakTotalColoring.Talagrand
