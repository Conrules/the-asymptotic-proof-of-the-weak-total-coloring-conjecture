import WeakTotalColoringMathlib.TalagrandDifference
import WeakTotalColoring.Nibble

namespace WeakTotalColoring.Talagrand.NibbleConcentration

noncomputable section

open scoped Classical BigOperators
open RealFiniteProbability

universe u v w

variable {n : Nat} {domain : Fin n → Type u} {I : Type v}

/-- The local positive witnesses and the coordinate multiplicity bound
used to invoke linear Talagrand for a row statistic. -/
structure LocalCertificates (row : Finset I)
    (counted : Outcome domain → I → Prop) (good : Outcome domain → Prop) (r d : Nat) where
  coordinateSet : Outcome domain → I → Finset (Fin n)
  size : ∀ x, good x → ∀ i ∈ row, counted x i → (coordinateSet x i).card ≤ r
  degree : ∀ x, good x → ∀ j,
    (row.filter (fun i => counted x i ∧ j ∈ coordinateSet x i)).card ≤ d
  persists : ∀ x y, good x → good y → ∀ i ∈ row, counted x i →
    (∀ j ∈ coordinateSet x i, y j = x j) → counted y i

theorem LocalCertificates.observable {row : Finset I}
    {counted : Outcome domain → I → Prop} {good : Outcome domain → Prop} {r d : Nat}
    (c : LocalCertificates row counted good r d) :
    ObservableOn (countingStatistic row counted) good (r : ℝ) (d : ℝ) :=
  observable_counting_statistic row counted good c.coordinateSet r d c.size c.degree c.persists

theorem count_bounds (row : Finset I) (counted : Outcome domain → I → Prop)
    (x : Outcome domain) : 0 ≤ countingStatistic row counted x ∧
      countingStatistic row counted x ≤ (row.card : ℝ) := by
  change 0 ≤ ((row.filter (counted x)).card : ℝ) ∧
    ((row.filter (counted x)).card : ℝ) ≤ (row.card : ℝ)
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_filter_le _ _⟩

private theorem expectation_count_bounds (P : RealFiniteProbability (Outcome domain))
    (row : Finset I) (counted : Outcome domain → I → Prop) :
    0 ≤ P.expectation (countingStatistic row counted) ∧
      P.expectation (countingStatistic row counted) ≤ (row.card : ℝ) := by
  constructor
  · exact P.expectation_nonneg _ (fun entry _ _ => (count_bounds row counted entry.1).1)
  · simpa using P.expectation_mono_of_almostSure
      (g := fun _ => (row.card : ℝ)) (fun entry _ _ => (count_bounds row counted entry.1).2)

/-- Apply the finite linear Talagrand theorem directly to a local
nonnegative count, such as B_v or an acceptance count, once its
positive certificates and their multiplicities are available. -/
theorem local_count_tail
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (row : Finset I) (counted : Outcome domain → I → Prop) (good : Outcome domain → Prop)
    {r d : Nat} (cert : LocalCertificates row counted good r d)
    (rpos : 0 < r) (dpos : 0 < d)
    {B θ t : ℝ} (row_bound : (row.card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : dpScalarCutoff ((r : ℝ) * (d : ℝ)) B B θ < t) :
    (independentTrials trials).mass
      (fun x => t < |countingStatistic row counted x -
        (independentTrials trials).expectation (countingStatistic row counted)|) ≤
      4 * Real.exp (-(t ^ 2 / (8 * ((r : ℝ) * (d : ℝ)) * (4 * B + t)))) + 4 * θ := by
  let P := independentTrials trials
  let Y := countingStatistic row counted
  have rr : 0 < (r : ℝ) := by exact_mod_cast rpos
  have dd : 0 < (d : ℝ) := by exact_mod_cast dpos
  have bpos := mul_pos rr dd
  have θ0 := (P.mass_nonneg _).trans exception
  have E0 := (expectation_count_bounds P row counted).1
  have EB := (expectation_count_bounds P row counted).2.trans row_bound
  have B0 : 0 ≤ B := (Nat.cast_nonneg _).trans row_bound
  have cutoff0 : 0 ≤ dpScalarCutoff ((r : ℝ) * (d : ℝ)) B B θ := by
    unfold dpScalarCutoff
    positivity
  have tpos := cutoff0.trans_lt large
  have cutoff_mono := dpScalarCutoff_mono bpos.le θ0 EB (le_refl B)
  have tail := finite_linear_talagrand trials Y good cert.observable rr dd
    (fun x => (count_bounds row counted x).1)
    (fun x => ((count_bounds row counted x).2).trans row_bound) exception
    (cutoff_mono.trans_lt large)
  have rate := scalar_rate_le bpos E0 EB tpos
  exact tail.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left rate (by norm_num : (0 : ℝ) ≤ 4)) _)

private theorem count_eq_indicator_sum (row : Finset I) (counted : Outcome domain → I → Prop)
    (x : Outcome domain) :
    countingStatistic row counted x = ∑ i ∈ row, if counted x i then (1 : ℝ) else 0 := by
  change ((row.filter (counted x)).card : ℝ) = _
  rw [← Finset.sum_filter]
  simp

private theorem count_eq_of_agree (row : Finset I) (a b : Outcome domain → I → Prop)
    (agree : ∀ x i, i ∈ row → (a x i ↔ b x i)) :
    countingStatistic row a = countingStatistic row b := by
  funext x
  rw [count_eq_indicator_sum, count_eq_indicator_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : b x i
  · simp [h, (agree x i hi).mpr h]
  · have hn : ¬ a x i := fun ha => h ((agree x i hi).mp ha)
    simp [h, hn]

/-- The row count after avoiding two possible failures is row size
minus each failure count plus the simultaneous failure count. -/
theorem count_neither_eq (row : Finset I)
    (slotFail trialFail : Outcome domain → I → Prop) (x : Outcome domain) :
    countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i) x =
      (row.card : ℝ) - countingStatistic row slotFail x - countingStatistic row trialFail x +
        countingStatistic row (fun y i => slotFail y i ∧ trialFail y i) x := by
  simp only [count_eq_indicator_sum]
  rw [show (row.card : ℝ) = ∑ _i ∈ row, (1 : ℝ) by simp]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : slotFail x i <;> by_cases ht : trialFail x i <;> norm_num [hs,ht]

private theorem centered_const_add (P : RealFiniteProbability (Outcome domain))
    (a : ℝ) (f : Outcome domain → ℝ) (x : Outcome domain) :
    (a + f x) - P.expectation (fun y => a + f y) = f x - P.expectation f := by
  rw [P.expectation_add, P.expectation_const]
  ring

private def failureCoefficients : Fin 3 → ℝ := ![-1,-1,1]

private def failureCounts (row : Finset I) (slotFail trialFail : Outcome domain → I → Prop) :
    Fin 3 → Outcome domain → ℝ :=
  ![countingStatistic row slotFail, countingStatistic row trialFail,
    countingStatistic row (fun y i => slotFail y i ∧ trialFail y i)]

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

private theorem centered_neither_deviation (P : RealFiniteProbability (Outcome domain))
    (row : Finset I) (slotFail trialFail : Outcome domain → I → Prop) (x : Outcome domain) :
    let A := countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i)
    A x - P.expectation A =
      linearCombination failureCoefficients (failureCounts row slotFail trialFail) x -
        P.expectation (linearCombination failureCoefficients (failureCounts row slotFail trialFail)) := by
  have hSum (y : Outcome domain) :
      linearCombination failureCoefficients (failureCounts row slotFail trialFail) y =
      -countingStatistic row slotFail y - countingStatistic row trialFail y +
        countingStatistic row (fun z i => slotFail z i ∧ trialFail z i) y := by
    simp [linearCombination, failureCoefficients, failureCounts, Fin.sum_univ_three, sub_eq_add_neg]
  have he : countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i) =
      (fun y => (row.card : ℝ) +
        linearCombination failureCoefficients (failureCounts row slotFail trialFail) y) := by
    funext y
    rw [count_neither_eq, hSum]
    ring
  dsimp only
  rw [he, centered_const_add]

/-- The clean count A_v is a signed sum of three nonnegative observable
counts after subtracting its mean. The three failure counts can have
separate lists of positive witnesses. -/
theorem clean_count_tail
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (row : Finset I) (slotFail trialFail : Outcome domain → I → Prop)
    (good : Outcome domain → Prop) {r d : Nat}
    (forSlot : LocalCertificates row slotFail good r d)
    (forTrial : LocalCertificates row trialFail good r d)
    (forBoth : LocalCertificates row (fun y i => slotFail y i ∧ trialFail y i) good r d)
    (rpos : 0 < r) (dpos : 0 < d)
    {B θ t : ℝ} (row_bound : (row.card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 3 * dpScalarCutoff ((r : ℝ) * (d : ℝ)) B B θ < t) :
    let P := independentTrials trials
    let A := countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i)
    P.mass (fun x => t < |A x - P.expectation A|) ≤
      12 * Real.exp (-(t ^ 2 / (72 * ((r : ℝ) * (d : ℝ)) * (4 * B + t)))) + 12 * θ := by
  let P := independentTrials trials
  let comp := failureCounts row slotFail trialFail
  let coeff := failureCoefficients
  have signs (i : Fin 3) : coeff i = 1 ∨ coeff i = -1 := by
    rcases finThree i with rfl | rfl | rfl <;> simp [coeff, failureCoefficients]
  have nonneg (i : Fin 3) (x : Outcome domain) : 0 ≤ comp i x := by
    rcases finThree i with rfl | rfl | rfl <;> exact (count_bounds row _ x).1
  have upper (i : Fin 3) (x : Outcome domain) : comp i x ≤ (row.card : ℝ) := by
    rcases finThree i with rfl | rfl | rfl <;> exact (count_bounds row _ x).2
  have observable (i : Fin 3) : ObservableOn (comp i) good (r : ℝ) (d : ℝ) := by
    rcases finThree i with rfl | rfl | rfl
    · exact forSlot.observable
    · exact forTrial.observable
    · exact forBoth.observable
  have mean_bound (i : Fin 3) : P.expectation (comp i) ≤ B := by
    have h := P.expectation_mono_of_almostSure (g := fun _ => B)
      (fun entry _ _ => (upper i entry.1).trans row_bound)
    simpa using h
  have h := finite_linear_talagrand_difference trials coeff comp good (fun _ => (row.card : ℝ))
    (by exact_mod_cast rpos) (by exact_mod_cast dpos) (by decide) signs observable nonneg
    upper mean_bound (fun _ => row_bound) exception (by simpa using large)
  dsimp only
  have he :
      (fun x => t < |countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i) x -
        P.expectation (countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i))|) =
      (fun x => t < |linearCombination coeff comp x - P.expectation (linearCombination coeff comp)|) := by
    funext x
    rw [centered_neither_deviation P row slotFail trialFail x]
  change P.mass _ ≤ _
  rw [he]
  convert h using 1
  push_cast
  ring_nf

private theorem sqrt_small_multiple_le (c x : ℝ) (c_le : c ≤ 4) (x0 : 0 ≤ x) :
    Real.sqrt (c * x) ≤ 2 * Real.sqrt x := by
  calc
    _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right c_le x0)
    _ = _ := by
      have h : Real.sqrt 4 = 2 := by
        convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1
        norm_num
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h]

private theorem centered_tail_zero_of_bound (P : RealFiniteProbability (Outcome domain))
    (Y : Outcome domain → ℝ) {B t : ℝ} (nonneg : ∀ x, 0 ≤ Y x)
    (upper : ∀ x, Y x ≤ B) (Bt : B ≤ t) :
    P.mass (fun x => t < |Y x - P.expectation Y|) = 0 := by
  have E0 : 0 ≤ P.expectation Y :=
    P.expectation_nonneg Y (fun entry _ _ => nonneg entry.1)
  have EB : P.expectation Y ≤ B := by
    simpa using P.expectation_mono_of_almostSure
      (g := fun _ => B) (fun entry _ _ => upper entry.1)
  have he : (fun x => t < |Y x - P.expectation Y|) = fun _ => False := by
    funext x
    apply propext
    have hx : |Y x - P.expectation Y| ≤ B := abs_le.mpr
      ⟨by linarith [nonneg x], by linarith [upper x]⟩
    exact iff_false_intro (not_lt_of_ge (hx.trans Bt))
  rw [he]
  simp

/-- The joint local failure bound used for a root row in Section 13.
A is the three-term complement count, and B is a directly certifiable
count. The parameter W controls the selected certificate incidences. -/
theorem joint_row_failure_le
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (row : Finset I) (slotFail trialFail deferred : Outcome domain → I → Prop)
    (good : Outcome domain → Prop) {W : Nat} (Wpos : 0 < W)
    (forSlot : LocalCertificates row slotFail good 2 W)
    (forTrial : LocalCertificates row trialFail good 2 W)
    (forBoth : LocalCertificates row (fun y i => slotFail y i ∧ trialFail y i) good 2 W)
    (forDeferred : LocalCertificates row deferred good 3 W)
    {B θ t : ℝ} (row_bound : (row.card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 1000 * Real.sqrt ((W : ℝ) * B) + 2000 * (W : ℝ) + 1000 * θ * B < t) :
    let P := independentTrials trials
    let A := countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i)
    let D := countingStatistic row deferred
    P.mass (fun x => t < |A x - P.expectation A| ∨ t < |D x - P.expectation D|) ≤
      100 * Real.exp (-(t ^ 2 / (10000 * (W : ℝ) * B))) + 100 * θ := by
  dsimp only
  let P := independentTrials trials
  let A := countingStatistic row (fun y i => ¬ slotFail y i ∧ ¬ trialFail y i)
  let D := countingStatistic row deferred
  let w : ℝ := W
  let target := Real.exp (-(t ^ 2 / (10000 * w * B)))
  have wpos : 0 < w := by
    change 0 < (W : ℝ)
    exact_mod_cast Wpos
  have B0 : 0 ≤ B := (Nat.cast_nonneg _).trans row_bound
  have θ0 := (P.mass_nonneg _).trans exception
  have tpos : 0 < t := (show 0 ≤ 1000 * Real.sqrt (w * B) + 2000 * w + 1000 * θ * B
    by positivity).trans_lt large
  have A_nonneg (x : Outcome domain) : 0 ≤ A x := (count_bounds row _ x).1
  have A_upper (x : Outcome domain) : A x ≤ B := ((count_bounds row _ x).2).trans row_bound
  have D_nonneg (x : Outcome domain) : 0 ≤ D x := (count_bounds row deferred x).1
  have D_upper (x : Outcome domain) : D x ≤ B := ((count_bounds row deferred x).2).trans row_bound
  change P.mass (fun x => t < |A x - P.expectation A| ∨ t < |D x - P.expectation D|) ≤
    100 * target + 100 * θ
  have union := P.mass_or_le (fun x => t < |A x - P.expectation A|)
    (fun x => t < |D x - P.expectation D|)
  by_cases tLe : t ≤ B
  · have hsqrt2 : Real.sqrt (2 * w * B) ≤ 2 * Real.sqrt (w * B) := by
      rw [mul_assoc]
      exact sqrt_small_multiple_le 2 (w*B) (by norm_num) (mul_nonneg wpos.le B0)
    have hsqrt3 : Real.sqrt (3 * w * B) ≤ 2 * Real.sqrt (w * B) := by
      rw [mul_assoc]
      exact sqrt_small_multiple_le 3 (w*B) (by norm_num) (mul_nonneg wpos.le B0)
    have largeA : 3 * dpScalarCutoff (2*w) B B θ < t := by
      unfold dpScalarCutoff
      linarith [Real.sqrt_nonneg (w*B), mul_nonneg θ0 B0]
    have largeD : dpScalarCutoff (3*w) B B θ < t := by
      unfold dpScalarCutoff
      linarith [Real.sqrt_nonneg (w*B), mul_nonneg θ0 B0]
    have aTail : P.mass (fun x => t < |A x - P.expectation A|) ≤
        12 * Real.exp (-(t ^ 2 / (72 * (2*w) * (4*B+t)))) + 12*θ := by
      exact clean_count_tail trials row slotFail trialFail good forSlot forTrial forBoth
        (by decide) Wpos row_bound exception largeA
    have dTail : P.mass (fun x => t < |D x - P.expectation D|) ≤
        4 * Real.exp (-(t ^ 2 / (8 * (3*w) * (4*B+t)))) + 4*θ := by
      exact local_count_tail trials row deferred good forDeferred (by decide) Wpos row_bound
        exception largeD
    have denom_compare (a : ℝ) (a0 : 0 ≤ a) (a_le : 5*a ≤ 10000) :
        a * w * (4 * B + t) ≤ 10000 * w * B := by
      calc
        _ ≤ a * w * (5 * B) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg a0 wpos.le)
        _ = (5*a) * w * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right a_le wpos.le) B0
    have aRate : Real.exp (-(t ^ 2 / (72 * (2*w) * (4*B+t)))) ≤ target := by
      have h := denom_compare 144 (by norm_num) (by norm_num)
      have hcomp : 72 * (2*w) * (4*B+t) ≤ 10000*w*B := by linarith
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t)
        (by positivity) hcomp))
    have dRate : Real.exp (-(t ^ 2 / (8 * (3*w) * (4*B+t)))) ≤ target := by
      have h := denom_compare 24 (by norm_num) (by norm_num)
      have hcomp : 8 * (3*w) * (4*B+t) ≤ 10000*w*B := by linarith
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t)
        (by positivity) hcomp))
    linarith [show 0 ≤ target from (Real.exp_pos _).le]
  · have Bt : B ≤ t := le_of_lt (lt_of_not_ge tLe)
    rw [centered_tail_zero_of_bound P A A_nonneg A_upper Bt,
      centered_tail_zero_of_bound P D D_nonneg D_upper Bt] at union
    exact union.trans (by
      rw [add_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num) θ0))


section FixedSlot

variable {Slot : Type w} {R : Nibble.Relations I}
variable (state : Nibble.State R) (incident : I → Slot → Prop)
variable (items : Finset I) (input : Outcome domain → Nibble.RoundInput I) (slot : Slot)

/-- The live items currently incident to the fixed slot. -/
def slotRow : Finset I := items.filter (fun i => state.live i ∧ incident i slot)

/-- A proposal obstructs the item at an incident slot away from the root. -/
def slotTestFails (x : Outcome domain) (i : I) : Prop :=
  ∃ z j, z ≠ slot ∧ incident i z ∧ incident j z ∧ state.Proposed (input x).proposal j

/-- A rejected trial or a conflicting proposal puts the item in F. -/
def trialTestFails (x : Outcome domain) (i : I) : Prop :=
  ¬ state.OutsideF (input x).proposal (input x).trial i

/-- The count A_v for an actual round input at the fixed slot. -/
def cleanRowCount : Outcome domain → ℝ :=
  countingStatistic (slotRow state incident items slot)
    (fun x => state.CleanAt incident (input x).proposal (input x).trial slot)

/-- The count B_v for an actual round input at the fixed slot. -/
def deferredRowCount : Outcome domain → ℝ :=
  countingStatistic (slotRow state incident items slot)
    (fun x => state.DeferredAt incident (input x).proposal (input x).trial slot)

/-- The accepted proposals incident to the fixed slot. -/
def acceptedRowCount : Outcome domain → ℝ :=
  countingStatistic (slotRow state incident items slot)
    (fun x => state.Accepted (input x).proposal (input x).trial)

theorem cleanRowCount_eq : cleanRowCount state incident items input slot =
    countingStatistic (slotRow state incident items slot)
      (fun x i => ¬ slotTestFails state incident input slot x i ∧ ¬ trialTestFails state input x i) := by
  apply count_eq_of_agree
  intro x i hi
  have root := (Finset.mem_filter.mp hi).2
  constructor
  · intro h
    refine ⟨?_, fun ht => ht h.2.2.1⟩
    rintro ⟨z, j, hz, hzi, hzj, proposed⟩
    exact h.2.2.2 z hz hzi j hzj proposed
  · intro h
    exact ⟨root.1, root.2, Classical.not_not.mp h.2, fun z hz hzi j hzj proposed =>
      h.1 ⟨z, j, hz, hzi, hzj, proposed⟩⟩

/-- The joint local bound for the manuscript's actual A_v and B_v. -/
theorem fixed_slot_failure_le
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (good : Outcome domain → Prop) {W : Nat} (Wpos : 0 < W)
    (forSlot : LocalCertificates (slotRow state incident items slot)
      (slotTestFails state incident input slot) good 2 W)
    (forTrial : LocalCertificates (slotRow state incident items slot)
      (trialTestFails state input) good 2 W)
    (forBoth : LocalCertificates (slotRow state incident items slot)
      (fun x i => slotTestFails state incident input slot x i ∧ trialTestFails state input x i)
      good 2 W)
    (forDeferred : LocalCertificates (slotRow state incident items slot)
      (fun x => state.DeferredAt incident (input x).proposal (input x).trial slot) good 3 W)
    {B θ t : ℝ} (row_bound : ((slotRow state incident items slot).card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 1000 * Real.sqrt ((W : ℝ) * B) + 2000 * (W : ℝ) + 1000 * θ * B < t) :
    let P := independentTrials trials
    let A := cleanRowCount state incident items input slot
    let D := deferredRowCount state incident items input slot
    P.mass (fun x => t < |A x - P.expectation A| ∨ t < |D x - P.expectation D|) ≤
      100 * Real.exp (-(t ^ 2 / (10000 * (W : ℝ) * B))) + 100 * θ := by
  simp only [cleanRowCount_eq, deferredRowCount]
  exact joint_row_failure_le trials _ _ _ _ good Wpos forSlot forTrial forBoth forDeferred
    row_bound exception large

/-- The fixed-slot acceptance count has the scalar bound whenever its
chosen coordinate witnesses persist on good outcomes. -/
theorem fixed_slot_accepted_count_tail
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (good : Outcome domain → Prop) {r W : Nat} (rpos : 0 < r) (Wpos : 0 < W)
    (forAccepted : LocalCertificates (slotRow state incident items slot)
      (fun x => state.Accepted (input x).proposal (input x).trial) good r W)
    {B θ t : ℝ} (row_bound : ((slotRow state incident items slot).card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : dpScalarCutoff ((r : ℝ) * (W : ℝ)) B B θ < t) :
    let P := independentTrials trials
    let Y := acceptedRowCount state incident items input slot
    P.mass (fun x => t < |Y x - P.expectation Y|) ≤
      4 * Real.exp (-(t ^ 2 / (8 * ((r : ℝ) * (W : ℝ)) * (4 * B + t)))) + 4 * θ :=
  local_count_tail trials _ _ good forAccepted rpos Wpos row_bound exception large

private theorem restricted_count_eq_state_count
    (active : I → Prop) [DecidablePred active] (counted : Outcome domain → I → Prop)
    (within : ∀ x i, counted x i → active i) (x : Outcome domain) :
    countingStatistic (items.filter active) counted x =
      (Nibble.State.count items.toList (counted x) : ℝ) := by
  change (((items.filter active).filter (counted x)).card : ℝ) = _
  have hf : ((items.filter active).filter (counted x)) = items.filter (counted x) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun hi => ⟨hi.1.1, hi.2⟩, fun hi => ⟨⟨hi.1, within x i hi.2⟩, hi.2⟩⟩
  rw [hf]
  unfold Nibble.State.count
  have h := items.nodup_toList.card_eq_countP (P := counted x)
  rw [Finset.toList_toFinset, List.countP_eq_length_filter] at h
  exact_mod_cast h

/-- The degree of the selected slot in the next live host. -/
def nextDegree (x : Outcome domain) : ℝ :=
  Nibble.State.count items.toList (fun i =>
    (state.round (input x).proposal (input x).trial).live i ∧ incident i slot)

/-- The real-valued counts in the concentration estimates satisfy the
deterministic degree window for an uncovered slot. -/
theorem fixed_slot_degree_window
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (x : Outcome domain) (uncovered : ¬ state.Covered incident (input x).proposal (input x).trial slot) :
    cleanRowCount state incident items input slot x ≤ nextDegree state incident items input slot x ∧
      nextDegree state incident items input slot x ≤
        cleanRowCount state incident items input slot x + deferredRowCount state incident items input slot x := by
  unfold cleanRowCount deferredRowCount slotRow nextDegree
  rw [restricted_count_eq_state_count items (fun i => state.live i ∧ incident i slot)
      (fun x => state.CleanAt incident (input x).proposal (input x).trial slot)
      (fun _ _ h => ⟨h.1, h.2.1⟩) x,
    restricted_count_eq_state_count items (fun i => state.live i ∧ incident i slot)
      (fun x => state.DeferredAt incident (input x).proposal (input x).trial slot)
      (fun _ _ h => ⟨h.1, h.2.1⟩) x]
  have window := state.degree_window incident (input x).proposal (input x).trial intersection
    items.toList slot uncovered
  exact_mod_cast window

/-- A surviving slot falls outside the degree interval only if at least
one of its two row counts fails to concentrate. -/
theorem fixed_slot_degree_failure_le
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (good : Outcome domain → Prop) {W : Nat} (Wpos : 0 < W)
    (forSlot : LocalCertificates (slotRow state incident items slot)
      (slotTestFails state incident input slot) good 2 W)
    (forTrial : LocalCertificates (slotRow state incident items slot)
      (trialTestFails state input) good 2 W)
    (forBoth : LocalCertificates (slotRow state incident items slot)
      (fun x i => slotTestFails state incident input slot x i ∧ trialTestFails state input x i)
      good 2 W)
    (forDeferred : LocalCertificates (slotRow state incident items slot)
      (fun x => state.DeferredAt incident (input x).proposal (input x).trial slot) good 3 W)
    {B θ t : ℝ} (row_bound : ((slotRow state incident items slot).card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 1000 * Real.sqrt ((W : ℝ) * B) + 2000 * (W : ℝ) + 1000 * θ * B < t) :
    let P := independentTrials trials
    let EA := P.expectation (cleanRowCount state incident items input slot)
    let ED := P.expectation (deferredRowCount state incident items input slot)
    P.mass (fun x => ¬ state.Covered incident (input x).proposal (input x).trial slot ∧
      (nextDegree state incident items input slot x < EA - t ∨
        EA + ED + 2*t < nextDegree state incident items input slot x)) ≤
      100 * Real.exp (-(t ^ 2 / (10000 * (W : ℝ) * B))) + 100 * θ := by
  let P := independentTrials trials
  let A := cleanRowCount state incident items input slot
  let D := deferredRowCount state incident items input slot
  have tail := fixed_slot_failure_le state incident items input slot trials good Wpos
    forSlot forTrial forBoth forDeferred row_bound exception large
  apply le_trans (P.mass_mono_of_almostSure ?_) tail
  intro entry _ _ h
  have window := fixed_slot_degree_window state incident items input slot intersection entry.1 h.1
  by_cases hA : t < |A entry.1 - P.expectation A|
  · exact .inl hA
  by_cases hD : t < |D entry.1 - P.expectation D|
  · exact .inr hD
  exfalso
  have a := abs_le.mp (le_of_not_gt hA)
  have d := abs_le.mp (le_of_not_gt hD)
  rcases h.2 with low | high
  · linarith [a.1, window.1]
  · linarith [a.2, d.2, window.2]

end FixedSlot

section FixedItem

variable {Slot : Type w} {R : Nibble.Relations I}
variable (state : Nibble.State R) (incident : I → Slot → Prop)
variable (items : Finset I) (input : Outcome domain → Nibble.RoundInput I) (root : I)

/-- The live conflict neighbors of the fixed item. -/
def conflictRow : Finset I := items.filter (fun i => state.live i ∧ R.conflicts root i)

def conflictSlotTestFails (x : Outcome domain) (i : I) : Prop :=
  ∃ z j, incident i z ∧ incident j z ∧ state.Proposed (input x).proposal j

/-- The failure of the F test when the root proposal is set to false,
with unchanged trial outcomes. -/
def conflictTrialTestFails (x : Outcome domain) (i : I) : Prop :=
  ¬ state.OutsideF (fun j => j ≠ root ∧ (input x).proposal j) (input x).trial i

def conflictDeferred (x : Outcome domain) (i : I) : Prop :=
  ∃ z, incident i z ∧ state.Disturbed incident (input x).proposal (input x).trial z

/-- The manuscript's clean conflict count A_e. -/
def cleanConflictCount : Outcome domain → ℝ :=
  countingStatistic (conflictRow state items root) (fun x i =>
    ¬ conflictSlotTestFails state incident input x i ∧ ¬ conflictTrialTestFails state input root x i)

/-- The manuscript's deferred conflict count B_e. -/
def deferredConflictCount : Outcome domain → ℝ :=
  countingStatistic (conflictRow state items root) (conflictDeferred state incident input)

/-- The conflict degree of the item in the next live host. -/
def nextConflictDegree : Outcome domain → ℝ :=
  countingStatistic (conflictRow state items root)
    (fun x => (state.round (input x).proposal (input x).trial).live)

private theorem count_le_sum_of_imp (row : Finset I)
    (a b c : Outcome domain → I → Prop) (x : Outcome domain)
    (imp : ∀ i, a x i → b x i ∨ c x i) :
    countingStatistic row a x ≤ countingStatistic row b x + countingStatistic row c x := by
  have sub : row.filter (a x) ⊆ row.filter (b x) ∪ row.filter (c x) := by
    intro i hi
    have h := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    rcases imp i h.2 with hb | hc
    · exact .inl (Finset.mem_filter.mpr ⟨h.1, hb⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨h.1, hc⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold countingStatistic
  exact_mod_cast h

/-- Every next-round conflict neighbor is counted by A_e or B_e.
For a survivor, a touching proposal must have been rejected. -/
theorem fixed_item_conflict_degree_le
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (x : Outcome domain) :
    nextConflictDegree state items input root x ≤
      cleanConflictCount state incident items input root x +
        deferredConflictCount state incident items input root x := by
  apply count_le_sum_of_imp
  intro i survivor
  by_cases hs : conflictSlotTestFails state incident input x i
  · obtain ⟨z, j, hi, hj, proposed⟩ := hs
    exact .inr ⟨z, hi, j, hj, proposed, fun accepted =>
      survivor.2.2 j accepted ((intersection j i).mpr ⟨z, hj, hi⟩)⟩
  · left
    refine ⟨hs, fun hf => hf ⟨survivor.2.1.1, ?_⟩⟩
    intro j conflict proposed
    exact survivor.2.1.2 j conflict ⟨proposed.1, proposed.2.2⟩

/-- The conflict-degree bound at an item root fails only if its clean
or deferred count deviates from its mean. -/
theorem fixed_item_degree_failure_le
    (trials : (i : Fin n) → RealFiniteProbability (domain i))
    (intersection : ∀ i j, R.intersects i j ↔ ∃ z, incident i z ∧ incident j z)
    (good : Outcome domain → Prop) {W : Nat} (Wpos : 0 < W)
    (forSlot : LocalCertificates (conflictRow state items root)
      (conflictSlotTestFails state incident input) good 2 W)
    (forTrial : LocalCertificates (conflictRow state items root)
      (conflictTrialTestFails state input root) good 2 W)
    (forBoth : LocalCertificates (conflictRow state items root)
      (fun x i => conflictSlotTestFails state incident input x i ∧
        conflictTrialTestFails state input root x i) good 2 W)
    (forDeferred : LocalCertificates (conflictRow state items root)
      (conflictDeferred state incident input) good 3 W)
    {B θ t : ℝ} (row_bound : ((conflictRow state items root).card : ℝ) ≤ B)
    (exception : (independentTrials trials).mass (fun x => ¬ good x) ≤ θ)
    (large : 1000 * Real.sqrt ((W : ℝ) * B) + 2000 * (W : ℝ) + 1000 * θ * B < t) :
    let P := independentTrials trials
    let EA := P.expectation (cleanConflictCount state incident items input root)
    let ED := P.expectation (deferredConflictCount state incident items input root)
    P.mass (fun x => EA + ED + 2*t < nextConflictDegree state items input root x) ≤
      100 * Real.exp (-(t ^ 2 / (10000 * (W : ℝ) * B))) + 100 * θ := by
  let P := independentTrials trials
  let A := cleanConflictCount state incident items input root
  let D := deferredConflictCount state incident items input root
  have tail : P.mass (fun x => t < |A x - P.expectation A| ∨ t < |D x - P.expectation D|) ≤ _ :=
    joint_row_failure_le trials _ _ _ _ good Wpos forSlot forTrial forBoth forDeferred
      row_bound exception large
  apply le_trans (P.mass_mono_of_almostSure ?_) tail
  intro entry _ _ h
  have window := fixed_item_conflict_degree_le state incident items input root intersection entry.1
  by_cases hA : t < |A entry.1 - P.expectation A|
  · exact .inl hA
  by_cases hD : t < |D entry.1 - P.expectation D|
  · exact .inr hD
  exfalso
  have a := (abs_le.mp (le_of_not_gt hA)).2
  have d := (abs_le.mp (le_of_not_gt hD)).2
  linarith

end FixedItem

end
end WeakTotalColoring.Talagrand.NibbleConcentration
