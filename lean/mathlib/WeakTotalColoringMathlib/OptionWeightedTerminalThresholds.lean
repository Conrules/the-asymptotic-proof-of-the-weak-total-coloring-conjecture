import WeakTotalColoringMathlib.OptionWeightedFamily

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u
variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def coefficientBands (cap : Nat) : Finset Nat := Finset.range (cap.log2+1)

def coefficientBandAllocation (cap j : Nat) (threshold : ℚ) : ℚ :=
  threshold / (((cap.log2 : ℚ)+1)*(2 : ℚ)^(j+1))

def coefficientBandCount (cap j : Nat) (threshold : ℚ) : Nat :=
  ⌊coefficientBandAllocation cap j threshold⌋₊+1

theorem coefficientBands_cover (cap c : Nat) (bound : c ≤ cap) (c0 : 0 < c) :
    c.log2 ∈ coefficientBands cap :=
  Finset.mem_range.mpr ((Nat.log2_lt c0.ne').mpr (bound.trans_lt Nat.lt_log2_self))

private theorem coefficientBand_power_le {H j : Nat} (H0 : 0 < H) (band : j ∈ coefficientBands H) :
    (2 : ℚ)^j ≤ H := by
  have jLe : j ≤ H.log2 := by have h := Finset.mem_range.mp band; omega
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) jLe).trans (Nat.log2_self_le H0.ne')

theorem coefficientBandCount_sum_le (H : Nat) (threshold : ℚ) (threshold0 : 0 ≤ threshold) :
    ((∑ j ∈ coefficientBands H, (coefficientBandCount H j threshold-1)*(2^(j+1)-1) : Nat) : ℚ) ≤ threshold := by
  let K := (H.log2 : ℚ)+1
  have K0 : 0 < K := by dsimp [K]; positivity
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ coefficientBands H, threshold/K := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Nat.cast_mul, coefficientBandCount, Nat.add_sub_cancel]
      have h := Nat.floor_le (show 0 ≤ coefficientBandAllocation H j threshold by
        unfold coefficientBandAllocation
        exact div_nonneg threshold0 (by positivity))
      have small : ((2^(j+1)-1 : Nat) : ℚ) ≤ (2 : ℚ)^(j+1) := by
        exact_mod_cast Nat.sub_le (2^(j+1) : Nat) 1
      calc
        _ ≤ coefficientBandAllocation H j threshold * (2 : ℚ)^(j+1) :=
          mul_le_mul h small (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h)
        _ = threshold/K := by unfold coefficientBandAllocation K; rw [div_mul_eq_mul_div]; field_simp
    _ = threshold := by
      simp only [Finset.sum_const, nsmul_eq_mul, coefficientBands, Finset.card_range, Nat.cast_add, Nat.cast_one]
      change K*(threshold/K) = threshold
      field_simp [K0.ne']

theorem option_exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := 1) (n := 4) (by norm_num) (by norm_num) (by decide)
  exact h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem terminal_threshold_band {H k : Nat} (H0 : 0 < H) (k0 : 0 < k)
    (coeff : A.Id → Nat) (threshold : ℚ) (j : Nat) (band : j ∈ coefficientBands H)
    (large : 2*((H.log2 : ℚ)+1)*(H : ℚ)*((k : ℚ)+1) ≤ threshold)
    (mean : 48*((H.log2 : ℚ)+1)*A.weightedOptionMass (fun e => (coeff e : ℚ)) ≤ threshold) :
    k+1 ≤ coefficientBandCount H j threshold ∧
      (2*Real.exp 1*(A.bucketMass (A.dyadicScoreBucket coeff j) : ℝ))/
        ((coefficientBandCount H j threshold-1 : Nat) : ℝ) ≤ 1/2 := by
  let K := (H.log2 : ℚ)+1
  let d := K*(2 : ℚ)^(j+1)
  let z := threshold/d
  let m := ⌊z⌋₊
  let u := A.bucketMass (A.dyadicScoreBucket coeff j)
  have K0 : 0 < K := by dsimp [K]; positivity
  have d0 : 0 < d := by dsimp [d]; positivity
  have dCap : d ≤ 2*K*(H : ℚ) := by
    calc
      _ = (2 : ℚ)^j*(2*K) := by dsimp [d]; rw [pow_succ]; ring
      _ ≤ (H : ℚ)*(2*K) := mul_le_mul_of_nonneg_right (coefficientBand_power_le H0 band) (by positivity)
      _ = _ := by ring
  have klb : (k : ℚ) ≤ z := by
    apply (le_div_iff₀ d0).mpr
    have grow : (k : ℚ) ≤ (k : ℚ)+1 := by linarith
    exact (mul_le_mul grow dCap d0.le (by positivity)).trans
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using large)
  have km : k ≤ m := Nat.le_floor klb
  have m1 : (1 : ℚ) ≤ m := by exact_mod_cast (k0.trans_le km)
  have floorBound : z/2 ≤ (m : ℚ) := by
    have h : z < (m : ℚ)+1 := Nat.lt_floor_add_one z
    linarith only [h,m1]
  have uBound := A.dyadicScoreBucket_mass_le coeff j
  have q : 12*u ≤ (m : ℚ) := by
    have hz : 12*u ≤ threshold/(2*d) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) d0)).mpr
      calc
        _ = (48*K)*((2 : ℚ)^j*u) := by dsimp [d]; rw [pow_succ]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left uBound (by positivity)).trans mean
    exact hz.trans ((show threshold/(2*d) = z/2 by dsimp [z]; rw [div_div,mul_comm d 2]).le.trans floorBound)
  have u0 : (0 : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun e _ => (A.terminal_weight_pos e).le :
      0 ≤ ∑ e ∈ A.dyadicScoreBucket coeff j, A.weight e)
  have mR : (0 : ℝ) < m := by exact_mod_cast k0.trans_le km
  have qR : 12*(u : ℝ) ≤ (m : ℝ) := by exact_mod_cast q
  refine ⟨Nat.succ_le_succ km,?_⟩
  change (2*Real.exp 1*(u : ℝ))/((m+1-1 : Nat) : ℝ) ≤ 1/2
  rw [Nat.add_sub_cancel]
  apply (div_le_iff₀ mR).mpr
  have eBound := mul_le_mul_of_nonneg_right option_exp_one_le_three u0
  linarith only [qR,eBound]

/-- Use explicit portions of a test threshold for its dyadic intervals.
Only scalar mass, coefficient size, and incidence inequalities are needed. -/
theorem WeightedTestFamily.exists_terminal_thresholds {I : Type u} {T : Finset I}
    {P : WeightedTestParameters I q} {coeff : I → A.Id → Nat}
    (family : A.WeightedTestFamily T P coeff) (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50)
    {D k : Nat} (k0 : 0 < k) (degrees : ∀ x, G.degree x ≤ D)
    (threshold : I → ℚ) (capPositive : ∀ t ∈ T, 0 < P.cap t)
    (large : ∀ t ∈ T, 2*(((P.cap t).log2 : ℚ)+1)*(P.cap t : ℚ)*((k : ℚ)+1) ≤ threshold t)
    (mean : ∀ t ∈ T, 48*(((P.cap t).log2 : ℚ)+1)*
      A.weightedOptionMass (fun e => (coeff t e : ℚ)) ≤ threshold t)
    (budget : (D : ℝ)*P.multiplicity*(2*(1/2 : ℝ)^k) ≤ 1/100) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ t ∈ T, (A.selectedScore choice (coeff t) : ℚ) ≤ threshold t := by
  let bands := fun t => coefficientBands (P.cap t)
  let counts := fun t j => coefficientBandCount (P.cap t) j (threshold t)
  have checks (t : I) (tm : t ∈ T) (j : Nat) (jm : j ∈ bands t) :=
    A.terminal_threshold_band (capPositive t tm) k0 (coeff t) (threshold t) j jm (large t tm) (mean t tm)
  obtain ⟨choice,compatible,scores⟩ := A.exists_terminal_selection_with_numeric_scores J heads colors T coeff bands counts
    k0 degrees family.incidence (fun t tm j jm => (checks t tm j jm).1)
    (fun t tm e h => coefficientBands_cover (P.cap t) (coeff t e) (family.cap t tm e) h)
    (fun t tm j jm => (checks t tm j jm).2) budget
  refine ⟨choice,compatible,?_⟩
  intro t tm
  have T0 : 0 ≤ threshold t := (by positivity : 0 ≤ 2*(((P.cap t).log2 : ℚ)+1)*(P.cap t : ℚ)*((k : ℚ)+1)).trans (large t tm)
  exact (show (A.selectedScore choice (coeff t) : ℚ) ≤
    ((∑ j ∈ bands t, (counts t j-1)*(2^(j+1)-1) : Nat) : ℚ) by exact_mod_cast scores t tm).trans
    (coefficientBandCount_sum_le (P.cap t) (threshold t) T0)

end

end WeakTotalColoring.OptionTable
