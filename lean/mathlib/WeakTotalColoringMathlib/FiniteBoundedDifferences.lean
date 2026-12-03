import WeakTotalColoringMathlib.FiniteHoeffding

namespace WeakTotalColoring
namespace RealFiniteProbability

universe u

noncomputable section
open scoped Classical BigOperators

variable {Ω : Type u}

namespace BoundedDifferences

/-- Independent draws appended to an initially empty list, in chronological order. -/
def independentLaw (draws : ℕ → RealFiniteProbability Ω) (n : ℕ) : RealFiniteProbability (List Ω) :=
  (point []).evolve (fun j earlier => (draws j).map fun x => earlier ++ [x]) n

private def suffixLaw (draws : ℕ → RealFiniteProbability Ω) : ℕ → ℕ → RealFiniteProbability (List Ω)
  | _, 0 => point []
  | n, m + 1 => (draws n).bind fun x => (suffixLaw draws (n + 1) m).map (x :: ·)

private theorem suffixLaw_length (draws : ℕ → RealFiniteProbability Ω) (n m : ℕ) :
    (suffixLaw draws n m).AlmostSure (fun tail => tail.length = m) := by
  induction m generalizing n with
  | zero => exact almostSure_point rfl
  | succ m ih =>
    rw [suffixLaw]
    apply almostSure_bind
    intro row _ _
    apply almostSure_map
    exact (ih (n + 1)).mono (fun tail h => by simp [h])

private def continuationMean (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ)
    (t n : ℕ) (earlier : List Ω) : ℝ :=
  (suffixLaw draws n (t - n)).expectation (fun tail => f (earlier ++ tail))

private def nextMean (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ)
    (earlier : List Ω) (x : Ω) : ℝ :=
  continuationMean draws f t (n + 1) (earlier ++ [x])

private theorem expected_nextMean (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ)
    (t n : ℕ) (hn : n < t) (earlier : List Ω) :
    (draws n).expectation (nextMean draws f t n earlier) = continuationMean draws f t n earlier := by
  unfold nextMean continuationMean
  rw [show t - n = (t - (n + 1)) + 1 by omega, suffixLaw, expectation_bind]
  simp [List.append_assoc]

private theorem terminal_mean_eq (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ)
    (t : ℕ) (earlier : List Ω) : continuationMean draws f t t earlier = f earlier := by
  simp [continuationMean, suffixLaw]

/-- On inputs of length `t`, replacing the value at position `j` changes `f` by at most `c j`. -/
def HasBoundedDifferences (f : List Ω → ℝ) (c : ℕ → ℝ) (t : ℕ) : Prop :=
  ∀ (earlier tail : List Ω), earlier.length + 1 + tail.length = t → ∀ x y : Ω,
    f (earlier ++ x :: tail) ≤ f (earlier ++ y :: tail) + c earlier.length

private theorem nextMean_span (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (c : ℕ → ℝ)
    (t n : ℕ) (hn : n < t) (hf : HasBoundedDifferences f c t) (earlier : List Ω) (hp : earlier.length = n) :
    ∀ x y, nextMean draws f t n earlier x ≤ nextMean draws f t n earlier y + c n := by
  intro x y
  let S := suffixLaw draws (n + 1) (t - (n + 1))
  have hPoint : S.AlmostSure (fun tail => f ((earlier ++ [x]) ++ tail) ≤ f ((earlier ++ [y]) ++ tail) + c n) :=
    (suffixLaw_length draws (n + 1) (t - (n + 1))).mono fun tail htail => by
      simpa only [List.append_assoc, List.singleton_append, hp] using hf earlier tail (by omega) x y
  have he := S.expectation_mono_of_almostSure hPoint
  rw [expectation_add, expectation_const] at he
  exact he

/-- The deterministic bound on the sum of conditional variances. -/
def varianceBound (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => varianceBound c n + c n ^ 2 / 4

theorem varianceBound_eq_sum (c : ℕ → ℝ) (t : ℕ) :
    varianceBound c t = (∑ j ∈ Finset.range t, c j ^ 2) / 4 := by
  induction t with
  | zero => simp [varianceBound]
  | succ t ih => simp [varianceBound, Finset.sum_range_succ, ih, add_div]

private def stepVariance (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ)
    (earlier : List Ω) : ℝ :=
  (draws n).expectation fun x => (nextMean draws f t n earlier x - continuationMean draws f t n earlier) ^ 2

private theorem stepVariance_le (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (c : ℕ → ℝ)
    (t n : ℕ) (hn : n < t) (hf : HasBoundedDifferences f c t)
    (earlier : List Ω) (hp : earlier.length = n) : stepVariance draws f t n earlier ≤ c n ^ 2 / 4 := by
  unfold stepVariance
  rw [← expected_nextMean draws f t n hn earlier]
  exact variance_le_quarter_sq_of_span (draws n) _ (c n) (nextMean_span draws f c t n hn hf earlier hp)

private abbrev RevealState (Ω : Type u) := List Ω × ℝ

private def advance (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ)
    (s : RevealState Ω) (x : Ω) : RevealState Ω :=
  (s.1 ++ [x], s.2 + stepVariance draws f t n s.1)

private def revealStep (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ)
    (s : RevealState Ω) : RealFiniteProbability (RevealState Ω) :=
  (draws n).map (advance draws f t n s)

private def revealLaw (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ) :
    RealFiniteProbability (RevealState Ω) := (point ([], 0)).evolve (revealStep draws f t) n

private theorem expectation_projection (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ)
    (g : List Ω → ℝ) : (revealLaw draws f t n).expectation (g ∘ Prod.fst) = (independentLaw draws n).expectation g := by
  induction n generalizing g with
  | zero => simp [revealLaw, independentLaw, evolve]
  | succ n ih =>
    unfold revealLaw independentLaw
    rw [expectation_evolve_succ, expectation_evolve_succ]
    simp only [revealStep, expectation_map, advance, Function.comp_apply]
    exact ih (fun earlier => (draws n).expectation fun x => g (earlier ++ [x]))

private theorem mass_projection (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t n : ℕ)
    (event : List Ω → Prop) : (revealLaw draws f t n).mass (event ∘ Prod.fst) = (independentLaw draws n).mass event :=
  expectation_projection draws f t n (fun earlier => if event earlier then 1 else 0)

private theorem revealLaw_invariants (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ)
    (c : ℕ → ℝ) (t n : ℕ) (hn : n ≤ t) (hf : HasBoundedDifferences f c t) :
    (revealLaw draws f t n).AlmostSure
      (fun s => s.1.length = n ∧ s.2 ≤ varianceBound c n) := by
  induction n with
  | zero => exact almostSure_point ⟨rfl, le_refl _⟩
  | succ n ih =>
    have hnt : n < t := by omega
    change ((revealLaw draws f t n).bind (revealStep draws f t n)).AlmostSure
      (fun s => s.1.length = n + 1 ∧ s.2 ≤ varianceBound c (n + 1))
    apply almostSure_bind
    intro row hrow hw
    have hprev := ih (by omega) row hrow hw
    unfold revealStep
    apply almostSure_map
    intro trial _ _
    refine ⟨by simp [advance, hprev.1], ?_⟩
    exact add_le_add hprev.2 (stepVariance_le draws f c t n hnt hf row.1.1 hprev.1)

private theorem mean_preserved (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ)
    (t n : ℕ) (hn : n ≤ t) :
    (revealLaw draws f t n).expectation (continuationMean draws f t n ∘ Prod.fst) = continuationMean draws f t 0 [] := by
  induction n with
  | zero => exact expectation_point _ _
  | succ n ih =>
    unfold revealLaw
    rw [expectation_evolve_succ]
    simp only [revealStep, expectation_map, Function.comp_apply, advance]
    change ((point ([], 0)).evolve (revealStep draws f t) n).expectation
      (fun s => (draws n).expectation (nextMean draws f t n s.1)) = _
    simp only [expected_nextMean draws f t n (by omega : n < t)]
    exact ih (by omega)

private theorem initial_mean_eq (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (t : ℕ) :
    continuationMean draws f t 0 [] = (independentLaw draws t).expectation f := by
  rw [← mean_preserved draws f t t (le_refl _), ← expectation_projection draws f t t f]
  apply congrArg (revealLaw draws f t t).expectation
  funext s
  exact terminal_mean_eq draws f t s.1

private theorem suffixLaw_shift (draws : ℕ → RealFiniteProbability Ω) (offset n m : ℕ) :
    suffixLaw (fun j => draws (j + offset)) n m = suffixLaw draws (n + offset) m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [suffixLaw, ih]
    rw [show n + 1 + offset = n + offset + 1 by omega]

@[simp] theorem expectation_independentLaw_zero (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) :
    (independentLaw draws 0).expectation f = f [] := by
  simp [independentLaw, evolve]

/-- The expectation under chronological independent draws splits off the first coordinate. -/
theorem expectation_independentLaw_head_succ (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (n : ℕ) :
    (independentLaw draws (n + 1)).expectation f = (draws 0).expectation (fun x =>
      (independentLaw (fun j => draws (j + 1)) n).expectation (fun tail => f (x :: tail))) := by
  rw [← initial_mean_eq draws f (n + 1)]
  simp only [continuationMean, Nat.sub_zero, suffixLaw, expectation_bind, expectation_map, List.nil_append]
  apply congrArg (draws 0).expectation
  funext x
  rw [← initial_mean_eq (fun j => draws (j + 1)) (fun tail => f (x :: tail)) n]
  simp only [continuationMean, Nat.sub_zero, List.nil_append, suffixLaw_shift, Nat.zero_add]

private theorem one_sided_tail (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (c : ℕ → ℝ)
    (t : ℕ) (hf : HasBoundedDifferences f c t)
    {K z : ℝ} (hK : 0 < K) (hMax : ∀ j < t, c j ≤ K) (hV : 0 < varianceBound c t) (hz : 0 < z)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    (independentLaw draws t).mass (fun xs => z ≤ sign * (f xs - (independentLaw draws t).expectation f)) ≤
      Real.exp (-(z ^ 2) / (2 * (varianceBound c t + K * z))) := by
  have hsignAbs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsignSq : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  let score := fun (n : ℕ) (s : RevealState Ω) =>
    sign * (continuationMean draws f t n s.1 - continuationMean draws f t 0 [])
  let used := fun (_ : ℕ) (s : RevealState Ω) => s.2
  have hinit : (point (([], 0) : RevealState Ω)).AlmostSure (fun s => score 0 s = 0 ∧ used 0 s = 0) :=
    almostSure_point (by simp [score, used])
  have hstep : ∀ n < t, (revealLaw draws f t n).AlmostSure
      (CenteredVarianceStep (revealStep draws f t) score used K n) := by
    intro n hn row hrow hw
    let s := row.1
    have hlen : s.1.length = n := (revealLaw_invariants draws f c t n hn.le hf row hrow hw).1
    have hinc (x : Ω) : increment score n s (advance draws f t n s x) =
        sign * (nextMean draws f t n s.1 x - continuationMean draws f t n s.1) := by
      unfold increment nextMean
      dsimp only [score, advance]
      ring
    have hcentered : (revealStep draws f t n s).expectation (increment score n s) = 0 := by
      rw [revealStep, expectation_map, funext hinc, expectation_mul, expectation_sub_const,
        expected_nextMean draws f t n hn, sub_self, mul_zero]
    have hBounded : (revealStep draws f t n s).AlmostSure (fun next => |increment score n s next| ≤ K) := by
      unfold revealStep
      apply almostSure_map
      intro x _ _
      rw [hinc, abs_mul, hsignAbs, one_mul, ← expected_nextMean draws f t n hn]
      exact (centered_abs_le_of_span (draws n) _ _ (nextMean_span draws f c t n hn hf s.1 hlen) x.1).trans
        (hMax n hn)
    have hVar : conditionalSecondMoment (revealStep draws f t) score n s = stepVariance draws f t n s.1 := by
      rw [conditionalSecondMoment, revealStep, expectation_map]
      simp [hinc, mul_pow, hsignSq, stepVariance]
    refine ⟨hcentered, hBounded, ?_⟩
    unfold revealStep
    apply almostSure_map
    intro _ _ _
    change s.2 + stepVariance draws f t n s.1 = s.2 + conditionalSecondMoment (revealStep draws f t) score n s
    rw [hVar]
  have hvariance : (revealLaw draws f t t).AlmostSure (fun s => used t s ≤ varianceBound c t) :=
    (revealLaw_invariants draws f c t t (le_refl _) hf).mono fun _ h => h.2
  have htail := (point (([], 0) : RevealState Ω)).finite_freedman_of_variance_bound
    (revealStep draws f t) score used t hK hV hz hinit hstep hvariance
  let event := fun xs => z ≤ sign * (f xs - (independentLaw draws t).expectation f)
  have hevent : (fun s : RevealState Ω => z ≤ score t s) = event ∘ Prod.fst := by
    funext s
    simp [score, event, terminal_mean_eq, initial_mean_eq]
  change (revealLaw draws f t t).mass (fun s => z ≤ score t s) ≤ _ at htail
  rwa [hevent, mass_projection] at htail

/-- A finite independent-input bounded-differences bound via Freedman, using the
sum of per-coordinate variances bounded by `∑ cᵢ² / 4` and a maximum oscillation `K`. -/
theorem finite_bounded_differences_freedman (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ)
    (c : ℕ → ℝ) (t : ℕ) (hf : HasBoundedDifferences f c t)
    {K z : ℝ} (hK : 0 < K) (hMax : ∀ j < t, c j ≤ K) (hV : 0 < varianceBound c t) (hz : 0 < z) :
    (independentLaw draws t).mass (fun xs => z ≤ |f xs - (independentLaw draws t).expectation f|) ≤
      2 * Real.exp (-(z ^ 2) / (2 * (varianceBound c t + K * z))) := by
  let μ := (independentLaw draws t).expectation f
  let bound := Real.exp (-(z ^ 2) / (2 * (varianceBound c t + K * z)))
  have hUpper : (independentLaw draws t).mass (fun xs => z ≤ f xs - μ) ≤ bound := by
    simpa [μ, bound] using one_sided_tail draws f c t hf hK hMax hV hz 1 (Or.inl rfl)
  have hLower : (independentLaw draws t).mass (fun xs => z ≤ -(f xs - μ)) ≤ bound := by
    simpa [μ, bound] using one_sided_tail draws f c t hf hK hMax hV hz (-1) (Or.inr rfl)
  have hevent : (fun xs => z ≤ |f xs - μ|) = fun xs => z ≤ f xs - μ ∨ z ≤ -(f xs - μ) := by
    funext xs
    exact propext le_abs
  rw [hevent]
  calc
    _ ≤ (independentLaw draws t).mass (fun xs => z ≤ f xs - μ) +
        (independentLaw draws t).mass (fun xs => z ≤ -(f xs - μ)) := (independentLaw draws t).mass_or_le _ _
    _ ≤ bound + bound := add_le_add hUpper hLower
    _ = _ := by dsimp [bound]; ring

private theorem one_sided_mcdiarmid (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (c : ℕ → ℝ)
    (t : ℕ) (hf : HasBoundedDifferences f c t) (hc : ∀ n < t, 0 ≤ c n)
    (hV : 0 < varianceBound c t) {z : ℝ} (hz : 0 < z) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    (independentLaw draws t).mass (fun xs => z ≤ sign * (f xs - (independentLaw draws t).expectation f)) ≤
      Real.exp (-(z ^ 2) / (2 * varianceBound c t)) := by
  let lam := z / varianceBound c t
  let comp := fun n => lam ^ 2 * varianceBound c n / 2
  let score := fun n (s : RevealState Ω) =>
    sign * (continuationMean draws f t n s.1 - continuationMean draws f t 0 [])
  have hlam : 0 ≤ lam := div_nonneg hz.le hV.le
  have hcomp : comp 0 = 0 := by simp [comp, varianceBound]
  have hinit : (point (([], 0) : RevealState Ω)).AlmostSure (fun s => score 0 s = 0) :=
    almostSure_point (by simp [score])
  have hstep : ∀ n < t, (revealLaw draws f t n).AlmostSure (fun s =>
      (revealStep draws f t n s).expectation (fun next => Real.exp (lam * (score (n + 1) next - score n s))) ≤
        Real.exp (comp (n + 1) - comp n)) := by
    intro n hn row hrow hw
    let s := row.1
    let X := fun x => sign * (nextMean draws f t n s.1 x - continuationMean draws f t n s.1)
    have hlen : s.1.length = n := (revealLaw_invariants draws f c t n hn.le hf row hrow hw).1
    have hspan (x y : Ω) : X x ≤ X y + c n := by
      have hx := nextMean_span draws f c t n hn hf s.1 hlen x y
      have hy := nextMean_span draws f c t n hn hf s.1 hlen y x
      dsimp only [X]
      rcases hsign with hs | hs <;> rw [hs] <;> linarith
    have hcenter : (draws n).expectation X = 0 := by
      dsimp only [X]
      rw [expectation_mul, expectation_sub_const, expected_nextMean draws f t n hn, sub_self, mul_zero]
    have hincrement (x : Ω) : score (n + 1) (advance draws f t n s x) - score n s = X x := by
      dsimp [score, advance, X, nextMean]
      ring
    change (revealStep draws f t n s).expectation
      (fun next => Real.exp (lam * (score (n + 1) next - score n s))) ≤ _
    rw [revealStep, expectation_map]
    simp only [hincrement]
    rw [show comp (n + 1) - comp n = lam ^ 2 * c n ^ 2 / 8 by simp [comp, varianceBound]; ring]
    exact (draws n).expectation_exp_le_of_centered_span X (c n) (hc n hn) hspan hcenter lam hlam
  have htail := (point (([], 0) : RevealState Ω)).mass_le_exponential_of_step_moments
    (revealStep draws f t) score comp t lam z hlam hcomp hinit hstep
  have hExp : comp t - lam * z = -(z ^ 2) / (2 * varianceBound c t) := by
    dsimp [comp, lam]
    field_simp [hV.ne']; ring
  let event := fun xs => z ≤ sign * (f xs - (independentLaw draws t).expectation f)
  have hevent : (fun s : RevealState Ω => z ≤ score t s) = event ∘ Prod.fst := by
    funext s
    simp [score, event, terminal_mean_eq, initial_mean_eq]
  change (revealLaw draws f t t).mass (fun s => z ≤ score t s) ≤ _ at htail
  rwa [hevent, mass_projection, hExp] at htail

/-- Lemma 3.6 with the exact McDiarmid constant for finite independent real draws. -/
theorem finite_mcdiarmid (draws : ℕ → RealFiniteProbability Ω) (f : List Ω → ℝ) (c : ℕ → ℝ)
    (t : ℕ) (hf : HasBoundedDifferences f c t) (hc : ∀ n < t, 0 ≤ c n)
    (hVariance : 0 < ∑ j ∈ Finset.range t, c j ^ 2) {z : ℝ} (hz : 0 < z) :
    (independentLaw draws t).mass (fun xs => z ≤ |f xs - (independentLaw draws t).expectation f|) ≤
      2 * Real.exp (-(2 * z ^ 2) / (∑ j ∈ Finset.range t, c j ^ 2)) := by
  have hV : 0 < varianceBound c t := by rw [varianceBound_eq_sum]; exact div_pos hVariance (by norm_num)
  let μ := (independentLaw draws t).expectation f
  let bound := Real.exp (-(z ^ 2) / (2 * varianceBound c t))
  have hu : (independentLaw draws t).mass (fun xs => z ≤ f xs - μ) ≤ bound := by
    simpa [μ, bound] using one_sided_mcdiarmid draws f c t hf hc hV hz 1 (Or.inl rfl)
  have hl : (independentLaw draws t).mass (fun xs => z ≤ -(f xs - μ)) ≤ bound := by
    simpa [μ, bound] using one_sided_mcdiarmid draws f c t hf hc hV hz (-1) (Or.inr rfl)
  have hExponent : -(z ^ 2) / (2 * varianceBound c t) = -(2 * z ^ 2) / (∑ j ∈ Finset.range t, c j ^ 2) := by
    rw [varianceBound_eq_sum]
    field_simp [hVariance.ne']; ring
  have hevent : (fun xs => z ≤ |f xs - μ|) = fun xs => z ≤ f xs - μ ∨ z ≤ -(f xs - μ) := by
    funext xs
    exact propext le_abs
  rw [hevent]
  calc
    _ ≤ (independentLaw draws t).mass (fun xs => z ≤ f xs - μ) +
        (independentLaw draws t).mass (fun xs => z ≤ -(f xs - μ)) := (independentLaw draws t).mass_or_le _ _
    _ ≤ bound + bound := add_le_add hu hl
    _ = _ := by dsimp only [bound]; rw [hExponent]; exact (two_mul _).symm

end BoundedDifferences
end
end RealFiniteProbability
end WeakTotalColoring
