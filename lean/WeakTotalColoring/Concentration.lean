import WeakTotalColoring.FiniteProbability

namespace WeakTotalColoring
namespace FiniteProbability

universe u

variable {Ω : Type u}

private theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, Rat.div_lt_iff hc, Rat.not_lt]

private theorem div_le_div_of_nonneg {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c⁻¹) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab hc

/-- Finite Markov bound for an event on which the statistic is at least `threshold`. -/
theorem mass_le_expectation_div (P : FiniteProbability Ω) (event : Ω → Bool) (f : Ω → Rat)
    (threshold : Rat) (hThreshold : 0 < threshold)
    (hNonneg : P.AlmostSure (fun ω => 0 ≤ f ω))
    (hThresholdOnEvent : P.AlmostSure (fun ω => event ω = true → threshold ≤ f ω)) :
    P.mass event ≤ P.expectation f / threshold := by
  have hpointwise : P.AlmostSure (fun ω => threshold * (if event ω then 1 else 0) ≤ f ω) := by
    intro row hrow hw
    rcases Bool.eq_false_or_eq_true (event row.1) with h | h
    · simpa [h] using hThresholdOnEvent row hrow hw h
    · simpa [h] using hNonneg row hrow hw
  have h := P.expectation_mono_of_almostSure hpointwise
  rw [expectation_mul_left, expectation_indicator] at h
  exact (le_div_iff_of_pos hThreshold).mpr (by simpa only [Rat.mul_comm] using h)

/-- Successive finite transitions. The state may contain the entire history. -/
def evolve (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω) :
    Nat → FiniteProbability Ω
  | 0 => start
  | n + 1 => (evolve start step n).bind (step n)

@[simp] theorem evolve_zero (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω) :
    start.evolve step 0 = start := rfl

theorem expectation_evolve_succ (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω)
    (n : Nat) (f : Ω → Rat) :
    (start.evolve step (n + 1)).expectation f =
      (start.evolve step n).expectation (fun ω => (step n ω).expectation f) :=
  (start.evolve step n).expectation_bind (step n) f

/-- A finite supermartingale with respect to the given transition process. -/
def IsSupermartingale (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω)
    (potential : Nat → Ω → Rat) (t : Nat) : Prop :=
  ∀ n < t, (start.evolve step n).AlmostSure
    (fun ω => (step n ω).expectation (potential (n + 1)) ≤ potential n ω)

/-- A supermartingale's final expectation is at most its initial expectation. -/
theorem expectation_final_le_initial (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω)
    (potential : Nat → Ω → Rat) (t : Nat) (h : start.IsSupermartingale step potential t) :
    (start.evolve step t).expectation (potential t) ≤ start.expectation (potential 0) := by
  induction t with
  | zero => exact Rat.le_refl
  | succ t ih =>
    rw [expectation_evolve_succ]
    exact Rat.le_trans ((start.evolve step t).expectation_mono_of_almostSure (h t (Nat.lt_succ_self t)))
      (ih fun n hn => h n (Nat.lt_trans hn (Nat.lt_succ_self t)))

/-- Terminal event bound from a nonnegative final supermartingale potential. -/
theorem mass_final_le_initial_div (start : FiniteProbability Ω) (step : Nat → Ω → FiniteProbability Ω)
    (potential : Nat → Ω → Rat) (t : Nat) (h : start.IsSupermartingale step potential t)
    (event : Ω → Bool) (threshold : Rat) (hThreshold : 0 < threshold)
    (hNonneg : (start.evolve step t).AlmostSure (fun ω => 0 ≤ potential t ω))
    (hThresholdOnEvent : (start.evolve step t).AlmostSure
      (fun ω => event ω = true → threshold ≤ potential t ω)) :
    (start.evolve step t).mass event ≤ start.expectation (potential 0) / threshold := by
  calc
    (start.evolve step t).mass event ≤ (start.evolve step t).expectation (potential t) / threshold :=
      (start.evolve step t).mass_le_expectation_div event (potential t) threshold hThreshold
        hNonneg hThresholdOnEvent
    _ ≤ _ := div_le_div_of_nonneg (start.expectation_final_le_initial step potential t h)
      (Rat.le_of_lt (Rat.inv_pos.mpr hThreshold))

/-- Product of a time-indexed sequence of moment bounds up to time `t`. -/
def momentProduct (bound : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => momentProduct bound n * bound n

private theorem one_le_rat_pow {r : Rat} (h : 1 ≤ r) (n : Nat) : 1 ≤ r ^ n := by
  have hn : 0 ≤ r := by grind
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.le_trans h (by simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right ih hn)

theorem rat_zpow_mono {r : Rat} (hr : 1 ≤ r) {a b : Int} (hab : a ≤ b) : r ^ a ≤ r ^ b := by
  have hpos : 0 < r := by grind
  have hgap : 0 ≤ b - a := Int.sub_nonneg.mpr hab
  have hp : 1 ≤ r ^ (b - a) := by
    rw [← Int.toNat_of_nonneg hgap, Rat.zpow_natCast]
    exact one_le_rat_pow hr (b - a).toNat
  calc
    r ^ a = r ^ a * 1 := (Rat.mul_one _).symm
    _ ≤ r ^ a * r ^ (b - a) := Rat.mul_le_mul_of_nonneg_left hp (Rat.zpow_nonneg (Rat.le_of_lt hpos))
    _ = r ^ b := by rw [← Rat.zpow_add (Rat.ne_of_gt hpos)]; congr 1; omega

/-- Bound the final exponential moment using bounds on the conditional increment moments. -/
theorem expectation_integer_exponential_le (start : FiniteProbability Ω)
    (step : Nat → Ω → FiniteProbability Ω) (score : Nat → Ω → Int)
    (r : Rat) (hr : 0 < r) (bound : Nat → Rat) (t : Nat)
    (hboundNonneg : ∀ n < t, 0 ≤ bound n)
    (hstep : ∀ n < t, (start.evolve step n).AlmostSure (fun ω =>
      (step n ω).expectation (fun ω' => r ^ (score (n + 1) ω' - score n ω)) ≤ bound n)) :
    (start.evolve step t).expectation (fun ω => r ^ score t ω) ≤
      start.expectation (fun ω => r ^ score 0 ω) * momentProduct bound t := by
  induction t with
  | zero => simp [momentProduct]
  | succ t ih =>
    rw [expectation_evolve_succ]
    have hbound := hboundNonneg t (Nat.lt_succ_self t)
    have hr0 := Rat.le_of_lt hr
    have hstep' : (start.evolve step t).AlmostSure (fun ω =>
        (step t ω).expectation (fun ω' => r ^ score (t + 1) ω') ≤ r ^ score t ω * bound t) := by
      intro row hrow hw
      have hfactor (ω' : Ω) : r ^ score (t + 1) ω' =
          r ^ score t row.1 * r ^ (score (t + 1) ω' - score t row.1) := by
        rw [← Rat.zpow_add (Rat.ne_of_gt hr)]; congr 1; omega
      rw [funext hfactor, expectation_mul_left]
      exact Rat.mul_le_mul_of_nonneg_left (hstep t (Nat.lt_succ_self t) row hrow hw)
        (Rat.zpow_nonneg hr0)
    calc
      _ ≤ (start.evolve step t).expectation (fun ω => r ^ score t ω * bound t) :=
        (start.evolve step t).expectation_mono_of_almostSure hstep'
      _ = (start.evolve step t).expectation (fun ω => r ^ score t ω) * bound t :=
        (start.evolve step t).expectation_mul_right _ _
      _ ≤ (start.expectation (fun ω => r ^ score 0 ω) * momentProduct bound t) * bound t :=
        Rat.mul_le_mul_of_nonneg_right
          (ih (fun n hn => hboundNonneg n (Nat.lt_trans hn (Nat.lt_succ_self t)))
            (fun n hn => hstep n (Nat.lt_trans hn (Nat.lt_succ_self t)))) hbound
      _ = _ := Rat.mul_assoc ..

/-- One-sided exponential tail reduction for a finite integer-valued process. -/
theorem integer_tail_le_of_increment_moments (start : FiniteProbability Ω)
    (step : Nat → Ω → FiniteProbability Ω) (score : Nat → Ω → Int)
    (r : Rat) (hr : 1 ≤ r) (bound : Nat → Rat) (t : Nat) (z : Int)
    (hboundNonneg : ∀ n < t, 0 ≤ bound n)
    (hstep : ∀ n < t, (start.evolve step n).AlmostSure (fun ω =>
      (step n ω).expectation (fun ω' => r ^ (score (n + 1) ω' - score n ω)) ≤ bound n)) :
    (start.evolve step t).mass (fun ω => decide (z ≤ score t ω)) ≤
      (start.expectation (fun ω => r ^ score 0 ω) * momentProduct bound t) / (r ^ z) := by
  have hrPos : 0 < r := by grind
  have hz : 0 < r ^ z := Rat.zpow_pos hrPos
  have hmass := (start.evolve step t).mass_le_expectation_div
    (fun ω => decide (z ≤ score t ω)) (fun ω => r ^ score t ω) (r ^ z) hz
    (fun _ _ _ => Rat.zpow_nonneg (Rat.le_of_lt hrPos))
    (fun row _ _ h => rat_zpow_mono hr (of_decide_eq_true h))
  exact Rat.le_trans hmass (div_le_div_of_nonneg
    (start.expectation_integer_exponential_le step score r hrPos bound t hboundNonneg hstep)
    (Rat.le_of_lt (Rat.inv_pos.mpr hz)))

private theorem geometric_upper (s : Rat) (hs : 0 ≤ s) (K n : Nat) (hn : n ≤ K) :
    (1 + s) ^ n ≤ 1 + (n : Rat) * s * (1 + s) ^ K := by
  let r : Rat := 1 + s
  have hr : 1 ≤ r := by dsimp [r]; grind
  change r ^ n ≤ 1 + (n : Rat) * s * r ^ K
  induction n with
  | zero => simp [Rat.add_zero]
  | succ n ih =>
    have htail := ih (Nat.le_of_succ_le hn)
    have hpow : r ^ n ≤ r ^ K := by
      rw [← Rat.zpow_natCast r n, ← Rat.zpow_natCast r K]
      exact rat_zpow_mono hr (by omega)
    have hscaled := Rat.mul_le_mul_of_nonneg_left hpow hs
    rw [Rat.pow_succ, show r = 1 + s from rfl]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    change r ^ n * (1 + s) ≤ 1 + ((n : Rat) + 1) * s * r ^ K
    grind

private theorem geometric_upper_quadratic (s : Rat) (hs : 0 ≤ s) (K n : Nat) (hn : n ≤ K) :
    (1 + s) ^ n ≤ 1 + (n : Rat) * s + ((n : Rat) * n) * (s * s * (1 + s) ^ K) := by
  let r : Rat := 1 + s
  let c : Rat := s * s * r ^ K
  have hr : 0 ≤ r := by dsimp [r]; grind
  have hc : 0 ≤ c := Rat.mul_nonneg (Rat.mul_nonneg hs hs) (Rat.pow_nonneg hr)
  change r ^ n ≤ 1 + (n : Rat) * s + ((n : Rat) * n) * c
  induction n with
  | zero => simp [Rat.add_zero]
  | succ n ih =>
    have hnTail := Nat.le_of_succ_le hn
    have htail := ih hnTail
    have hscaled := Rat.mul_le_mul_of_nonneg_left (geometric_upper s hs K n hnTail) hs
    have hextra := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hc
    rw [Rat.pow_succ, show r = 1 + s from rfl]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    change r ^ n * (1 + s) ≤ 1 + ((n : Rat) + 1) * s + (((n : Rat) + 1) * ((n : Rat) + 1)) * c
    dsimp [c, r] at htail hscaled hextra ⊢
    grind

private theorem negative_pow_step (r : Rat) (hr : 0 < r) (n : Nat) :
    r ^ (-(↑(n + 1) : Int)) * r = r ^ (-(n : Int)) := by
  rw [← Rat.zpow_add_one (Rat.ne_of_gt hr)]
  congr 1
  omega

private theorem negative_pow_lower (s : Rat) (hs : 0 ≤ s) (n : Nat) :
    1 - (n : Rat) * s ≤ (1 + s) ^ (-(n : Int)) := by
  let r : Rat := 1 + s
  have hr : 1 ≤ r := by dsimp [r]; grind
  have hrPos : 0 < r := by grind
  change 1 - (n : Rat) * s ≤ r ^ (-(n : Int))
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have hstep := negative_pow_step r hrPos n
    have hpow : r ^ (-(↑(n + 1) : Int)) ≤ 1 := by
      simpa only [Rat.zpow_zero] using rat_zpow_mono hr (show -(↑(n + 1) : Int) ≤ 0 by omega)
    have hscaled := Rat.mul_le_mul_of_nonneg_right hpow hs
    change 1 - ((n + 1 : Nat) : Rat) * s ≤ r ^ (-(↑(n + 1) : Int))
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    dsimp [r] at hstep ih hscaled ⊢
    grind

private theorem negative_pow_upper_quadratic (s : Rat) (hs : 0 ≤ s) (n : Nat) :
    (1 + s) ^ (-(n : Int)) ≤ 1 - (n : Rat) * s + ((n : Rat) * n) * (s * s) := by
  let r : Rat := 1 + s
  have hr : 0 < r := by dsimp [r]; grind
  change r ^ (-(n : Int)) ≤ 1 - (n : Rat) * s + ((n : Rat) * n) * (s * s)
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have hstep := negative_pow_step r hr n
    have hscaled := Rat.mul_le_mul_of_nonneg_right (negative_pow_lower s hs (n + 1)) hs
    have hextra := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hs hs)
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at hscaled
    change r ^ (-(↑(n + 1) : Int)) ≤ 1 - ((n + 1 : Nat) : Rat) * s +
      (((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat)) * (s * s)
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    dsimp [r] at hstep ih ⊢
    grind

private theorem zpow_le_quadratic (s : Rat) (hs : 0 ≤ s) (K : Nat) (z : Int) (hz : z ≤ K) :
    (1 + s) ^ z ≤ 1 + (z : Rat) * s + ((z : Rat) * z) * (s * s * (1 + s) ^ K) := by
  cases z with
  | ofNat n =>
    change (n : Int) ≤ (K : Int) at hz
    change (1 + s) ^ (n : Int) ≤ 1 + ((n : Int) : Rat) * s +
      (((n : Int) : Rat) * ((n : Int) : Rat)) * (s * s * (1 + s) ^ K)
    rw [Rat.zpow_natCast, Rat.intCast_natCast]
    exact geometric_upper_quadratic s hs K n (by omega)
  | negSucc n =>
    change (1 + s) ^ (-(↑(n + 1) : Int)) ≤
      1 + ((-(↑(n + 1) : Int)) : Rat) * s +
        (((-(↑(n + 1) : Int)) : Rat) * ((-(↑(n + 1) : Int)) : Rat)) * (s * s * (1 + s) ^ K)
    simp only [Rat.intCast_natCast]
    have h := negative_pow_upper_quadratic s hs (n + 1)
    have hr : 1 ≤ (1 + s : Rat) := by grind
    have hcoeff := Rat.mul_le_mul_of_nonneg_left (one_le_rat_pow hr K) (Rat.mul_nonneg hs hs)
    rw [Rat.mul_one] at hcoeff
    have hsq : 0 ≤ ((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) :=
      Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    have hlarge := Rat.mul_le_mul_of_nonneg_left hcoeff hsq
    grind

/-- A one-step geometric moment estimate for a centered, upper-bounded integer increment. -/
theorem expectation_geometric_of_centered (P : FiniteProbability Ω) (X : Ω → Int)
    (s : Rat) (hs : 0 ≤ s) (K : Nat) (hbound : P.AlmostSure (fun ω => X ω ≤ K))
    (hcenter : P.expectation (fun ω => (X ω : Rat)) = 0) :
    P.expectation (fun ω => (1 + s) ^ X ω) ≤
      1 + P.expectation (fun ω => (X ω : Rat) * X ω) * (s * s * (1 + s) ^ K) := by
  have h := P.expectation_mono_of_almostSure (f := fun ω => (1 + s) ^ X ω)
    (g := fun ω => 1 + (X ω : Rat) * s + ((X ω : Rat) * X ω) * (s * s * (1 + s) ^ K))
    (fun row hm hp => zpow_le_quadratic s hs K (X row.1) (hbound row hm hp))
  rw [expectation_add, expectation_add, expectation_const, expectation_mul_right,
    hcenter, Rat.zero_mul, Rat.add_zero, expectation_mul_right] at h
  exact h

/-- Expand the second moment around the expectation. -/
theorem expectation_centered_square (P : FiniteProbability Ω) (X : Ω → Rat) :
    P.expectation (fun ω => (X ω - P.expectation X) * (X ω - P.expectation X)) =
      P.expectation (fun ω => X ω * X ω) - P.expectation X * P.expectation X := by
  let μ := P.expectation X
  change P.expectation (fun ω => (X ω - μ) * (X ω - μ)) = _
  have expand (ω : Ω) : (X ω - μ) * (X ω - μ) = X ω * X ω + (-(2 * μ)) * X ω + μ * μ := by
    grind
  rw [funext expand, expectation_add, expectation_add, expectation_mul_left, expectation_const]
  change _ + -(2 * μ) * μ + μ * μ = _ - μ * μ
  grind

/-- The variance estimate used for each bounded nonnegative term in Lemma 3.5. -/
theorem expectation_centered_square_le_of_nonneg_le (P : FiniteProbability Ω) (X : Ω → Rat)
    (B : Rat) (h : P.AlmostSure (fun ω => 0 ≤ X ω ∧ X ω ≤ B)) :
    P.expectation (fun ω => (X ω - P.expectation X) * (X ω - P.expectation X)) ≤ B * P.expectation X := by
  have hμ : 0 ≤ P.expectation X := by
    simpa only [expectation_const] using P.expectation_mono_of_almostSure
      (f := fun _ => 0) (g := X) (h.mono fun _ hω => hω.1)
  have hsq := P.expectation_mono_of_almostSure (f := fun ω => X ω * X ω)
    (g := fun ω => B * X ω) (h.mono fun _ hω => Rat.mul_le_mul_of_nonneg_right hω.2 hω.1)
  rw [expectation_mul_left] at hsq
  rw [expectation_centered_square]
  have hn := Rat.mul_nonneg hμ hμ
  grind

end FiniteProbability
end WeakTotalColoring
