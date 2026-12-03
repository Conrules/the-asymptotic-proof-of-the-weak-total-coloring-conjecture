import WeakTotalColoring.Concentration

namespace WeakTotalColoring
namespace FiniteProbability

universe u

variable {Ω : Type u}

private def positivePart (x : Rat) : Rat :=
  if 0 ≤ x then x else 0

private theorem positivePart_nonneg (x : Rat) : 0 ≤ positivePart x := by
  unfold positivePart
  split
  · assumption
  · exact Rat.le_refl

private theorem positivePart_of_nonneg {x : Rat} (h : 0 ≤ x) : positivePart x = x := by
  simp [positivePart, h]

private theorem le_positivePart (x : Rat) : x ≤ positivePart x := by
  unfold positivePart
  split
  · exact Rat.le_refl
  · grind

private theorem pow_mono_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (m : Nat) :
    a ^ m ≤ b ^ m := by
  have hb := Rat.le_trans ha hab
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg hb))

private theorem mul_pow (a b : Rat) (m : Nat) : (a * b) ^ m = a ^ m * b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Rat.pow_succ, ih]
    grind

private theorem one_pow (m : Nat) : (1 : Rat) ^ m = 1 := by
  induction m <;> simp_all [Rat.pow_succ]

private theorem bernoulli_lower (b : Rat) (hb : 0 ≤ b) (m : Nat) :
    1 + (m : Rat) * b ≤ (1 + b) ^ m := by
  have hb' : 0 ≤ 1 + b := by grind
  induction m with
  | zero => simp [Rat.add_zero]
  | succ m ih =>
    have h := Rat.mul_le_mul_of_nonneg_right ih hb'
    have hn := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.mul_nonneg hb hb)
    simp only [Rat.pow_succ, Rat.natCast_add, Rat.natCast_ofNat]
    grind

private theorem reserveCompensates (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : Nat) :
    positivePart (1 - a - b) ^ m * (1 + (m : Rat) * b) ≤ positivePart (1 - a) ^ m := by
  let x := positivePart (1 - a - b)
  let y := positivePart (1 - a)
  have hx := positivePart_nonneg (1 - a - b)
  have hy := positivePart_nonneg (1 - a)
  have hprod : x * (1 + b) ≤ y := by
    by_cases h : 0 ≤ 1 - a - b
    · have h' : 0 ≤ 1 - a := by grind
      change positivePart (1 - a - b) * (1 + b) ≤ positivePart (1 - a)
      rw [positivePart_of_nonneg h, positivePart_of_nonneg h']
      have hnonneg := Rat.mul_nonneg hb (Rat.add_nonneg ha hb)
      grind
    · change positivePart (1 - a - b) * (1 + b) ≤ y
      simp only [positivePart, h, ↓reduceIte, Rat.zero_mul]
      exact hy
  have hprodNonneg : 0 ≤ x * (1 + b) := Rat.mul_nonneg hx (by grind)
  calc
    x ^ m * (1 + (m : Rat) * b) ≤ x ^ m * (1 + b) ^ m :=
      Rat.mul_le_mul_of_nonneg_left (bernoulli_lower b hb m) (Rat.pow_nonneg hx)
    _ = (x * (1 + b)) ^ m := (mul_pow x (1 + b) m).symm
    _ ≤ y ^ m := pow_mono_base hprodNonneg hprod m

/-- Increment of a finite integer-valued process between successive states. -/
def integerIncrement (score : Nat → Ω → Int) (n : Nat) (current next : Ω) : Int :=
  score (n + 1) next - score n current

/-- Conditional second moment of the next increment, equal to variance when centered. -/
def conditionalSecondMoment (step : Nat → Ω → FiniteProbability Ω) (score : Nat → Ω → Int)
    (n : Nat) (current : Ω) : Rat :=
  (step n current).expectation fun next =>
    (integerIncrement score n current next : Rat) * integerIncrement score n current next

private theorem conditionalSecondMoment_nonneg (step : Nat → Ω → FiniteProbability Ω)
    (score : Nat → Ω → Int) (n : Nat) (current : Ω) :
    0 ≤ conditionalSecondMoment step score n current := by
  apply (step n current).expectation_nonneg
  intro next
  let x : Rat := integerIncrement score n current next
  change 0 ≤ x * x
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hprod := Rat.mul_nonneg hn hn
    grind

/-- Conditions on each reachable state for the finite Freedman-style bound. -/
structure CenteredVarianceStep (step : Nat → Ω → FiniteProbability Ω)
    (score : Nat → Ω → Int) (usedVariance : Nat → Ω → Rat) (K n : Nat) (current : Ω) : Prop where
  centered : (step n current).expectation (fun next => (integerIncrement score n current next : Rat)) = 0
  bounded : (step n current).AlmostSure (fun next => integerIncrement score n current next ≤ K)
  update : (step n current).AlmostSure (fun next =>
    usedVariance (n + 1) next = usedVariance n current + conditionalSecondMoment step score n current)

/--
A rational, integer-increment alternative to Lemma 3.4. The conclusion bounds the
joint event of a large score and a small accumulated predictable variance, using
geometric powers in place of the real exponential.
-/
theorem finite_freedman_geometric (start : FiniteProbability Ω)
    (step : Nat → Ω → FiniteProbability Ω) (score : Nat → Ω → Int) (usedVariance : Nat → Ω → Rat)
    (t K : Nat) (V : Rat) (z : Int) (s : Rat) (m : Nat)
    (hs : 0 ≤ s) (hm : 0 < m) (hlimit : s * s * (1 + s) ^ K * V < (m : Rat))
    (hinit : start.AlmostSure (fun current => score 0 current = 0 ∧ usedVariance 0 current = 0))
    (hstep : ∀ n < t, (start.evolve step n).AlmostSure (CenteredVarianceStep step score usedVariance K n)) :
    (start.evolve step t).mass (fun current => decide (z ≤ score t current ∧ usedVariance t current ≤ V)) ≤
      1 / ((1 + s) ^ z * (1 - (s * s * (1 + s) ^ K / (m : Rat)) * V) ^ m) := by
  let r : Rat := 1 + s
  let c : Rat := s * s * r ^ K
  let scale : Rat := c / (m : Rat)
  have hr : 1 ≤ r := by dsimp [r]; grind
  have hrPos : 0 < r := by grind
  have hc : 0 ≤ c := Rat.mul_nonneg (Rat.mul_nonneg hs hs) (Rat.pow_nonneg (Rat.le_of_lt hrPos))
  have hmPos : 0 < (m : Rat) := Rat.natCast_pos.mpr hm
  have hscale : 0 ≤ scale := by
    rw [show scale = c / (m : Rat) from rfl, Rat.div_def]
    exact Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.mpr hmPos))
  have hscaleMul : (m : Rat) * scale = c := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hmPos)
  have hused : ∀ n ≤ t, (start.evolve step n).AlmostSure (fun current => 0 ≤ usedVariance n current) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact hinit.mono fun _ h => by rw [h.2]; exact Rat.le_refl
    | succ n ih =>
      intro hn
      change ((start.evolve step n).bind (step n)).AlmostSure (fun current => 0 ≤ usedVariance (n + 1) current)
      apply almostSure_bind
      intro row hrow hw
      have hpast := ih (by omega) row hrow hw
      have hnext := (hstep n (by omega) row hrow hw).update
      exact hnext.mono fun _ h => h ▸ Rat.add_nonneg hpast (conditionalSecondMoment_nonneg step score n row.1)
  let potential := fun n current => r ^ score n current * positivePart (1 - scale * usedVariance n current) ^ m
  have hSuper : start.IsSupermartingale step potential t := by
    intro n hn row hrow hw
    let current := row.1
    let law := step n current
    let X := integerIncrement score n current
    let past := usedVariance n current
    let variance := conditionalSecondMoment step score n current
    let a := scale * past
    let b := scale * variance
    have ha : 0 ≤ a := Rat.mul_nonneg hscale (hused n (Nat.le_of_lt hn) row hrow hw)
    have hb : 0 ≤ b := Rat.mul_nonneg hscale (conditionalSecondMoment_nonneg step score n current)
    have hlocal := hstep n hn row hrow hw
    have hstate (next : Ω) (hvariance : usedVariance (n + 1) next = past + variance) :
        potential (n + 1) next = r ^ score n current * (positivePart (1 - a - b) ^ m * r ^ X next) := by
      have hscore : r ^ score (n + 1) next = r ^ score n current * r ^ X next := by
        rw [← Rat.zpow_add (Rat.ne_of_gt hrPos)]
        congr 1
        simp only [X, integerIncrement]
        omega
      change r ^ score (n + 1) next * positivePart (1 - scale * usedVariance (n + 1) next) ^ m = _
      rw [hscore, hvariance, show 1 - scale * (past + variance) = 1 - a - b by dsimp [a, b]; grind]
      grind
    have hEq : law.AlmostSure (fun next => potential (n + 1) next =
        r ^ score n current * (positivePart (1 - a - b) ^ m * r ^ X next)) :=
      hlocal.update.mono hstate
    have hmoment : law.expectation (fun next => r ^ X next) ≤ 1 + (m : Rat) * b := by
      change law.expectation (fun next => r ^ X next) ≤ 1 + (m : Rat) * (scale * variance)
      rw [← Rat.mul_assoc, hscaleMul, Rat.mul_comm c variance]
      exact law.expectation_geometric_of_centered X s hs K hlocal.bounded hlocal.centered
    change law.expectation (potential (n + 1)) ≤ potential n current
    rw [law.expectation_congr_of_almostSure hEq, expectation_mul_left, expectation_mul_left]
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.zpow_nonneg (Rat.le_of_lt hrPos))
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hmoment (Rat.pow_nonneg (positivePart_nonneg _)))
      (reserveCompensates a b ha hb m)
  have hInitMean : start.expectation (potential 0) = 1 := by
    rw [start.expectation_congr_of_almostSure (g := fun _ => 1) (hinit.mono fun current h => by
      dsimp [potential]
      rw [h.1, h.2, Rat.mul_zero, Rat.zpow_zero]
      have hOne : (1 : Rat) - 0 = 1 := by grind
      rw [hOne, positivePart_of_nonneg (show (0 : Rat) ≤ 1 by decide)]
      rw [one_pow, Rat.mul_one]), expectation_const]
  let reserve : Rat := 1 - scale * V
  have hLimit' : scale * V < 1 := by
    rw [show scale * V = c * V / (m : Rat) by dsimp [scale]; simp only [Rat.div_def]; grind]
    exact (Rat.div_lt_iff hmPos).mpr (by simpa only [Rat.one_mul] using hlimit)
  have hReserve : 0 < reserve := by dsimp [reserve]; grind
  have hThreshold : 0 < r ^ z * reserve ^ m :=
    Rat.mul_pos (Rat.zpow_pos hrPos) (Rat.pow_pos hReserve)
  have h := start.mass_final_le_initial_div step potential t hSuper
    (fun current => decide (z ≤ score t current ∧ usedVariance t current ≤ V)) (r ^ z * reserve ^ m) hThreshold
    (fun _ _ _ => Rat.mul_nonneg (Rat.zpow_nonneg (Rat.le_of_lt hrPos))
      (Rat.pow_nonneg (positivePart_nonneg _))) (by
      intro row _ _ hevent
      obtain ⟨hscore, hvariance⟩ := of_decide_eq_true hevent
      have hvar := Rat.mul_le_mul_of_nonneg_left hvariance hscale
      have hres : reserve ≤ positivePart (1 - scale * usedVariance t row.1) :=
        Rat.le_trans (by dsimp [reserve]; grind) (le_positivePart _)
      exact Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (rat_zpow_mono hr hscore) (Rat.pow_nonneg (Rat.le_of_lt hReserve)))
        (Rat.mul_le_mul_of_nonneg_left (pow_mono_base (Rat.le_of_lt hReserve) hres m)
          (Rat.zpow_nonneg (Rat.le_of_lt hrPos))))
  rw [hInitMean] at h
  exact h

end FiniteProbability
end WeakTotalColoring
