import WeakTotalColoringMathlib.ExponentialFreedman
import WeakTotalColoringMathlib.FiniteRanges

namespace WeakTotalColoring
namespace RealFiniteProbability

universe u

noncomputable section

variable {Ω : Type u}

private def mgf (P : RealFiniteProbability Ω) (X : Ω → ℝ) (a : ℝ) : ℝ :=
  P.expectation fun x => Real.exp (a * X x)

private theorem mgf_ge_one (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (a : ℝ) : 1 ≤ mgf P X a := by
  have hbound := P.expectation_mono_of_almostSure (f := fun x => 1 + a * X x)
    (g := fun x => Real.exp (a * X x))
    (fun row _ _ => by simpa only [add_comm] using Real.add_one_le_exp (a * X row.1))
  rwa [expectation_add, expectation_const, expectation_mul, h, mul_zero, add_zero] at hbound

private theorem mgf_pos (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (a : ℝ) : 0 < mgf P X a :=
  zero_lt_one.trans_le (mgf_ge_one P X h a)

private theorem weightedSum_tilt (X f : Ω → ℝ) (a Z : ℝ) (rows : List (Ω × ℝ)) :
    weightedSum f (rows.map fun row => (row.1, row.2 * Real.exp (a * X row.1) / Z)) =
      weightedSum (fun x => Real.exp (a * X x) * f x) rows / Z := by
  induction rows with
  | nil => simp [weightedSum]
  | cons row rows ih =>
    rcases row with ⟨ω, w⟩
    simp only [List.map_cons, weightedSum]
    rw [ih]
    ring

private def tilt (P : RealFiniteProbability Ω) (X : Ω → ℝ) (h : P.expectation X = 0)
    (a : ℝ) : RealFiniteProbability Ω where
  support := P.support.map fun row => (row.1, row.2 * Real.exp (a * X row.1) / mgf P X a)
  nonneg := by
    intro row hm
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
    exact div_nonneg (mul_nonneg (P.nonneg source hs) (Real.exp_nonneg _)) (mgf_pos P X h a).le
  normalized := by
    rw [weightedSum_tilt, show (fun x => Real.exp (a * X x) * 1) = (fun x => Real.exp (a * X x)) by simp]
    change mgf P X a / mgf P X a = 1
    exact div_self (mgf_pos P X h a).ne'

private theorem expectation_tilt (P : RealFiniteProbability Ω) (X : Ω → ℝ) (h : P.expectation X = 0)
    (a : ℝ) (f : Ω → ℝ) : (tilt P X h a).expectation f =
      P.expectation (fun x => Real.exp (a * X x) * f x) / mgf P X a :=
  weightedSum_tilt X f a _ P.support

private def tiltMean (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (a : ℝ) : ℝ := (tilt P X h a).expectation X

private theorem tiltMean_zero (P : RealFiniteProbability Ω) (X : Ω → ℝ) (h : P.expectation X = 0) :
    tiltMean P X h 0 = 0 := by
  simp [tiltMean, expectation_tilt, mgf, h]

private theorem tilt_shift_numerator (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (a d m : ℝ) (f : Ω → ℝ) :
    (tilt P X h a).expectation (fun x => Real.exp (d * (X x - m)) * f x) =
      Real.exp (-(d * m)) * P.expectation (fun x => Real.exp ((a + d) * X x) * f x) / mgf P X a := by
  rw [expectation_tilt]
  have hsplit (x : Ω) : Real.exp (a * X x) * (Real.exp (d * (X x - m)) * f x) =
      Real.exp (-(d * m)) * (Real.exp ((a + d) * X x) * f x) := by
    rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [funext hsplit, expectation_mul]

private theorem tilt_shift_mgf (P : RealFiniteProbability Ω) (X : Ω → ℝ) (h : P.expectation X = 0)
    (a d m : ℝ) : (tilt P X h a).expectation (fun x => Real.exp (d * (X x - m))) =
      Real.exp (-(d * m)) * mgf P X (a + d) / mgf P X a := by
  simpa only [mul_one, mgf] using tilt_shift_numerator P X h a d m (fun _ => 1)

private theorem tilt_shift (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (a d m : ℝ) (f : Ω → ℝ) :
    (tilt P X h a).expectation (fun x => Real.exp (d * (X x - m)) * f x) =
      (tilt P X h a).expectation (fun x => Real.exp (d * (X x - m))) *
        (tilt P X h (a + d)).expectation f := by
  rw [tilt_shift_numerator, tilt_shift_mgf, expectation_tilt P X h (a + d)]
  field_simp [(mgf_pos P X h (a + d)).ne', (mgf_pos P X h a).ne']

private theorem tilt_mgf_step (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (c : ℝ) (hSpan : ∀ x y, X x ≤ X y + c)
    (a d : ℝ) (hd : 0 ≤ d) (hsmall : d * c ≤ 1 / 2) :
    mgf P X (a + d) ≤ mgf P X a * Real.exp (d * tiltMean P X h a + d ^ 2 * (c ^ 2 / 4)) := by
  let law := tilt P X h a
  let μ := tiltMean P X h a
  let Y := fun x => X x - μ
  have hY : law.expectation Y = 0 := by
    dsimp only [Y]
    rw [expectation_sub_const]
    exact sub_self μ
  have hBound : law.AlmostSure (fun x => |Y x| ≤ c) := fun row _ _ => centered_abs_le_of_span law X c hSpan row.1
  have hMoment := law.expectation_exp_le_of_centered Y c d hd (by linarith) hBound hY
  have hVar : law.expectation (fun x => Y x ^ 2) ≤ c ^ 2 / 4 := variance_le_quarter_sq_of_span law X c hSpan
  have hCoeff : d ^ 2 / (2 * (1 - d * c)) ≤ d ^ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * (1 - d * c))).mpr
    exact le_mul_of_one_le_right (sq_nonneg d) (by linarith)
  have hVarNonneg : 0 ≤ law.expectation (fun x => Y x ^ 2) := law.expectation_nonneg _ (fun row _ _ => sq_nonneg (Y row.1))
  have hFinal : law.expectation (fun x => Real.exp (d * Y x)) ≤ Real.exp (d ^ 2 * (c ^ 2 / 4)) :=
    hMoment.trans (Real.exp_le_exp.mpr (mul_le_mul hCoeff hVar hVarNonneg (sq_nonneg d)))
  have hCancel : Real.exp (d * μ) * Real.exp (-(d * μ)) = 1 := by rw [← Real.exp_add]; simp
  calc
    mgf P X (a + d) = mgf P X a * Real.exp (d * μ) * law.expectation (fun x => Real.exp (d * Y x)) := by
      change _ = mgf P X a * Real.exp (d * μ) * (tilt P X h a).expectation (fun x => Real.exp (d * (X x - μ)))
      rw [tilt_shift_mgf]
      have heq (e z : ℝ) : mgf P X a * Real.exp (d * μ) * (e * z / mgf P X a) =
          (Real.exp (d * μ) * e) * z := by
        field_simp [(mgf_pos P X h a).ne']
      rw [heq, hCancel, one_mul]
    _ ≤ mgf P X a * Real.exp (d * μ) * Real.exp (d ^ 2 * (c ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left hFinal (mul_nonneg (mgf_pos P X h a).le (Real.exp_nonneg _))
    _ = _ := by rw [Real.exp_add, mul_assoc]

private theorem tilt_mean_step (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (c : ℝ) (hc : 0 ≤ c) (hSpan : ∀ x y, X x ≤ X y + c)
    (a d : ℝ) (hd : 0 ≤ d) (hsmall : d * c ≤ 1) :
    tiltMean P X h (a + d) ≤ tiltMean P X h a + d * (1 + d * c) * (c ^ 2 / 4) := by
  let law := tilt P X h a
  let μ := tiltMean P X h a
  let Y := fun x => X x - μ
  have hY : law.expectation Y = 0 := by
    dsimp only [Y]
    rw [expectation_sub_const]
    exact sub_self μ
  have hBound (x : Ω) : |Y x| ≤ c := centered_abs_le_of_span law X c hSpan x
  have hPoint (x : Ω) : Real.exp (d * Y x) * Y x ≤ Y x + (d + d ^ 2 * c) * Y x ^ 2 := by
    have hx : |d * Y x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hd]
      exact (mul_le_mul_of_nonneg_left (hBound x) hd).trans hsmall
    have hRem := Real.abs_exp_sub_one_sub_id_le hx
    have hScaled := mul_le_mul (hBound x) hRem (abs_nonneg _) hc
    have he : (Real.exp (d * Y x) - 1 - d * Y x) * Y x ≤ c * (d * Y x) ^ 2 :=
      (le_abs_self _).trans (by simpa only [abs_mul, mul_comm] using hScaled)
    nlinarith only [he]
  have hMn := law.expectation_mono_of_almostSure (f := fun x => Real.exp (d * Y x) * Y x)
    (g := fun x => Y x + (d + d ^ 2 * c) * Y x ^ 2) (fun row _ _ => hPoint row.1)
  rw [expectation_add, expectation_mul, hY, zero_add] at hMn
  have hVar : law.expectation (fun x => Y x ^ 2) ≤ c ^ 2 / 4 := variance_le_quarter_sq_of_span law X c hSpan
  have hCoef : 0 ≤ d + d ^ 2 * c := add_nonneg hd (mul_nonneg (sq_nonneg d) hc)
  have hnum : law.expectation (fun x => Real.exp (d * Y x) * Y x) ≤ d * (1 + d * c) * (c ^ 2 / 4) := by
    have hb := hMn.trans (mul_le_mul_of_nonneg_left hVar hCoef)
    rw [show d * (1 + d * c) * (c ^ 2 / 4) = (d + d ^ 2 * c) * (c ^ 2 / 4) by ring]
    exact hb
  let Z := law.expectation fun x => Real.exp (d * Y x)
  have hZ : 1 ≤ Z := mgf_ge_one law Y hY d
  have hId : law.expectation (fun x => Real.exp (d * Y x) * Y x) = Z * (tiltMean P X h (a + d) - μ) := by
    change (tilt P X h a).expectation (fun x => Real.exp (d * (X x - μ)) * (X x - μ)) = _
    rw [tilt_shift P X h a d μ (fun x => X x - μ), expectation_sub_const]
    rfl
  have hR : 0 ≤ d * (1 + d * c) * (c ^ 2 / 4) := by positivity
  rw [hId] at hnum
  have hUp : Z * (tiltMean P X h (a + d) - μ) ≤ Z * (d * (1 + d * c) * (c ^ 2 / 4)) :=
    hnum.trans (le_mul_of_one_le_left hR hZ)
  have hb := le_of_mul_le_mul_left hUp (zero_lt_one.trans_le hZ)
  linarith only [hb]

private theorem mgf_subdivision (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (h : P.expectation X = 0) (c : ℝ) (hc : 0 ≤ c) (hSpan : ∀ x y, X x ≤ X y + c)
    (d : ℝ) (hd : 0 ≤ d) (hsmall : d * c ≤ 1 / 2) (n : ℕ) :
    mgf P X ((n : ℝ) * d) ≤ Real.exp
      (d ^ 2 * (1 + d * c) * (c ^ 2 / 4) * (n : ℝ) ^ 2 / 2 + d ^ 2 * (c ^ 2 / 4) * n) := by
  let L := d * (1 + d * c) * (c ^ 2 / 4)
  let Q := d ^ 2 * (c ^ 2 / 4)
  let A := d * L / 2
  have hA : 0 ≤ A := by dsimp [A, L]; positivity
  have hgrid (j : ℕ) : (j : ℝ) * d + d = ((j + 1 : ℕ) : ℝ) * d := by push_cast; ring
  have hMean (j : ℕ) : tiltMean P X h ((j : ℝ) * d) ≤ (j : ℝ) * L := by
    induction j with
    | zero => simp [tiltMean_zero]
    | succ j ih =>
      have hj' : tiltMean P X h ((j : ℝ) * d + d) ≤ tiltMean P X h ((j : ℝ) * d) + L :=
        tilt_mean_step P X h c hc hSpan ((j : ℝ) * d) d hd (by linarith)
      rw [hgrid j] at hj'
      calc
        _ ≤ tiltMean P X h ((j : ℝ) * d) + L := hj'
        _ ≤ (j : ℝ) * L + L := add_le_add ih le_rfl
        _ = _ := by push_cast; ring
  have hMoment (j : ℕ) : mgf P X ((j : ℝ) * d) ≤ Real.exp (A * (j : ℝ) ^ 2 + Q * j) := by
    induction j with
    | zero => simp [mgf]
    | succ j ih =>
      have hstep := tilt_mgf_step P X h c hSpan ((j : ℝ) * d) d hd hsmall
      rw [hgrid j] at hstep
      have hj := mul_le_mul_of_nonneg_left (hMean j) hd
      change mgf P X (↑(j + 1 : ℕ) * d) ≤ Real.exp (A * (↑(j + 1 : ℕ) : ℝ) ^ 2 + Q * ↑(j + 1 : ℕ))
      calc
        _ ≤ mgf P X ((j : ℝ) * d) * Real.exp (d * tiltMean P X h ((j : ℝ) * d) + Q) := hstep
        _ ≤ Real.exp (A * (j : ℝ) ^ 2 + Q * j) * Real.exp (d * tiltMean P X h ((j : ℝ) * d) + Q) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
        _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          push_cast
          dsimp only [A] at hA ⊢
          nlinarith only [hj, hA]
  have hExp : A * (n : ℝ) ^ 2 + Q * n =
      d ^ 2 * (1 + d * c) * (c ^ 2 / 4) * (n : ℝ) ^ 2 / 2 + d ^ 2 * (c ^ 2 / 4) * n := by
    dsimp only [A, L, Q]
    ring
  simpa only [hExp] using hMoment n

/-- Hoeffding's sharp exponential moment bound for a centered finite real random variable.
The proof subdivides the exponential parameter and uses the exact variance bound on every tilt. -/
theorem expectation_exp_le_of_centered_span (P : RealFiniteProbability Ω) (X : Ω → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hSpan : ∀ x y, X x ≤ X y + c) (hCenter : P.expectation X = 0)
    (lam : ℝ) (hLam : 0 ≤ lam) :
    P.expectation (fun x => Real.exp (lam * X x)) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  let D := c ^ 2 / 4
  let M := mgf P X lam
  let E := Real.exp (lam ^ 2 * D / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 < M := mgf_pos P X hCenter lam
  have hE : 0 < E := Real.exp_pos _
  have hEeq : E = Real.exp (lam ^ 2 * c ^ 2 / 8) := by dsimp [E, D]; congr 1; ring
  change M ≤ _
  rw [← hEeq]
  apply le_of_not_gt
  intro hstrict
  let eps := (M - E) / (2 * M)
  have hepsPos : 0 < eps := div_pos (sub_pos.mpr hstrict) (by positivity)
  have hepsLt : eps < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * M)).mpr
    linarith
  let R := lam ^ 2 * D * c / 2 + lam * D
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * lam * c) (lam * R / eps))
  have hmLeft : 2 * lam * c < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmRight : lam * R / eps < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmPos : 0 < (m : ℝ) := (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLam) hc).trans_lt hmLeft
  let d := lam / (m : ℝ)
  have hd : 0 ≤ d := div_nonneg hLam hmPos.le
  have hArg : (m : ℝ) * d = lam := by dsimp [d]; field_simp [hmPos.ne']
  have hsmall : d * c ≤ 1 / 2 := by
    have halg : d * c = (lam * c) / (m : ℝ) := by dsimp [d]; ring
    rw [halg]
    apply (div_le_iff₀ hmPos).mpr
    linarith only [hmLeft]
  have hErr : d * R ≤ eps := by
    have halg : d * R = lam * R / (m : ℝ) := by dsimp [d]; ring
    rw [halg]
    apply (div_le_iff₀ hmPos).mpr
    have hh := (div_lt_iff₀ hepsPos).mp hmRight
    nlinarith only [hh]
  have hExp : d ^ 2 * (1 + d * c) * (c ^ 2 / 4) * (m : ℝ) ^ 2 / 2 +
      d ^ 2 * (c ^ 2 / 4) * m = lam ^ 2 * D / 2 + d * R := by
    dsimp only [d, D, R]
    field_simp [hmPos.ne']; ring
  have hsub := mgf_subdivision P X hCenter c hc hSpan d hd hsmall m
  rw [hArg, hExp, Real.exp_add] at hsub
  have hFinal : M ≤ E / (1 - eps) := by
    calc
      M ≤ E * Real.exp (d * R) := hsub
      _ ≤ E * (1 / (1 - d * R)) := by
        gcongr
        exact Real.exp_bound_div_one_sub_of_interval (mul_nonneg hd hR) (hErr.trans_lt hepsLt)
      _ ≤ E * (1 / (1 - eps)) := by
        apply mul_le_mul_of_nonneg_left _ hE.le
        exact one_div_le_one_div_of_le (sub_pos.mpr hepsLt) (by linarith)
      _ = E / (1 - eps) := by ring
  have hCross := (le_div_iff₀ (sub_pos.mpr hepsLt)).mp hFinal
  have heq : M * (1 - eps) = (M + E) / 2 := by
    dsimp [eps]
    field_simp [hM.ne']; ring
  rw [heq] at hCross
  linarith only [hCross, hstrict]

/-- One-sided bound from conditional moment estimates with a deterministic compensator. -/
theorem mass_le_exponential_of_step_moments (initial : RealFiniteProbability Ω)
    (step : ℕ → Ω → RealFiniteProbability Ω) (score : ℕ → Ω → ℝ) (comp : ℕ → ℝ)
    (t : ℕ) (lam z : ℝ) (hLam : 0 ≤ lam) (hcomp : comp 0 = 0)
    (start : initial.AlmostSure (fun x => score 0 x = 0))
    (hStep : ∀ n < t, (initial.evolve step n).AlmostSure (fun x =>
      (step n x).expectation (fun y => Real.exp (lam * (score (n + 1) y - score n x))) ≤
        Real.exp (comp (n + 1) - comp n))) :
    (initial.evolve step t).mass (fun x => z ≤ score t x) ≤ Real.exp (comp t - lam * z) := by
  let potential := fun n x => Real.exp (lam * score n x - comp n)
  have hsuper : ∀ n < t, (initial.evolve step n).AlmostSure (fun x =>
      (step n x).expectation (potential (n + 1)) ≤ potential n x) := by
    intro n hn row hrow hw
    let x := row.1
    have ht : (step n x).expectation (fun y => Real.exp (lam * (score (n + 1) y - score n x))) ≤
      Real.exp (comp (n + 1) - comp n) := hStep n hn row hrow hw
    have heq (y : Ω) : potential (n + 1) y =
        Real.exp (lam * score n x - comp (n + 1)) * Real.exp (lam * (score (n + 1) y - score n x)) := by
      dsimp only [potential]
      rw [← Real.exp_add]
      congr 1
      ring
    change (step n x).expectation (potential (n + 1)) ≤ potential n x
    rw [funext heq, expectation_mul]
    calc
      _ ≤ Real.exp (lam * score n x - comp (n + 1)) * Real.exp (comp (n + 1) - comp n) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
      _ = _ := by dsimp only [potential]; rw [← Real.exp_add]; congr 1; ring
  have hmean := initial.expectation_final_le_initial step potential t hsuper
  have hstart : initial.expectation (potential 0) = 1 := by
    rw [initial.expectation_congr_of_almostSure (g := fun _ => 1)
        (start.mono fun x hx => by simp [potential, hx, hcomp]), expectation_const]
  rw [hstart] at hmean
  let cutoff := Real.exp (lam * z - comp t)
  have hCut : 0 < cutoff := Real.exp_pos _
  have hmass := (initial.evolve step t).mass_le_expectation_div (fun x => z ≤ score t x)
    (potential t) cutoff hCut (fun _ _ _ => Real.exp_nonneg _) (fun row _ _ h => by
      apply Real.exp_le_exp.mpr
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left h hLam) _)
  calc
    _ ≤ (initial.evolve step t).expectation (potential t) / cutoff := hmass
    _ ≤ 1 / cutoff := div_le_div_of_nonneg_right hmean hCut.le
    _ = _ := by dsimp only [cutoff]; rw [one_div, ← Real.exp_neg]; congr 1; ring

end
end RealFiniteProbability
end WeakTotalColoring
