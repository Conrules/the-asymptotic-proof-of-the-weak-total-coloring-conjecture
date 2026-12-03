import WeakTotalColoringMathlib.OptionScaledConcentration
import WeakTotalColoringMathlib.OptionCalibratedLaw

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

def narrowingRate : ℚ := 3/32
def narrowingSlackPenalty (R : Nat) : ℚ := 88/(R : ℚ)^14
def narrowingTrim (R : Nat) : ℚ := 1/(R : ℚ)
def narrowingLoadError (R : Nat) : ℚ := 200/(R : ℚ)

private theorem scaled_localLemma_budget {R D q : Nat} (large : 8 ≤ R)
    (degree : D ≤ R^16) (palette : q ≤ D+1) :
    4*(1/(R : ℚ)^192)*((narrowingDependencyCap D q : ℚ)+1) ≤ 1 := by
  let a := (R : ℚ)
  have a8 : 8 ≤ a := by dsimp [a]; exact_mod_cast large
  have a0 : 0 < a := by linarith only [a8]
  have a1 : 1 ≤ a := by linarith only [a8]
  have un : 1 ≤ a^16 := one_le_pow₀ a1
  have d : (D : ℚ) ≤ a^16 := by dsimp [a]; exact_mod_cast degree
  have c : (q : ℚ) ≤ (D : ℚ)+1 := by exact_mod_cast palette
  have low : (3 : ℚ) ≤ a := by linarith only [a8]
  have growth : 3*a^16 ≤ a^17 := by
    rw [pow_succ a 16]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left low (pow_nonneg a0.le _)
  have G : 2*(D : ℚ)+1 ≤ a^17 := (by linarith only [d, un] : _ ≤ 3*a^16).trans growth
  have C : (q : ℚ)+2 ≤ a^17 := by
    have grow : 4*a^16 ≤ a^17 := by
      calc
        _ ≤ a*a^16 := mul_le_mul_of_nonneg_right (by linarith only [a8]) (pow_nonneg a0.le _)
        _ = _ := by ring
    exact (by linarith only [d, c, un] : _ ≤ 4*a^16).trans grow
  have dep : (narrowingDependencyCap D q : ℚ) ≤ a^187 := by
    unfold narrowingDependencyCap
    push_cast
    calc
      _ ≤ (a^17)^10*a^17 := mul_le_mul (pow_le_pow_left₀ (by positivity) G _) C (by positivity) (by positivity)
      _ = _ := by ring
  have add : (narrowingDependencyCap D q : ℚ)+1 ≤ 2*a^187 := by
    have one : 1 ≤ a^187 := one_le_pow₀ a1
    linarith only [dep, one]
  have den : 0 < a^192 := pow_pos a0 _
  have bound : 8*a^187 ≤ a^192 := by
    have m : (8 : ℚ) ≤ a^5 := a8.trans (by
      calc
        _ = a^1 := (pow_one a).symm
        _ ≤ _ := pow_le_pow_right₀ a1 (by decide : 1 ≤ 5))
    calc
      _ ≤ a^5*a^187 := mul_le_mul_of_nonneg_right m (pow_nonneg a0.le _)
      _ = _ := by ring
  change 4*(1/a^192)*((narrowingDependencyCap D q : ℚ)+1) ≤ 1
  rw [show 4*(1/a^192)*((narrowingDependencyCap D q : ℚ)+1) =
    (4*((narrowingDependencyCap D q : ℚ)+1))/a^192 by ring]
  exact (div_le_one den).mpr ((mul_le_mul_of_nonneg_left add (by norm_num)).trans_eq
    (by ring : 4*(2*a^187)=8*a^187) |>.trans bound)

private theorem scaled_small_inverse {R : Nat} (large : 8 ≤ R) :
    (45 : ℚ)/(R : ℚ)^14 ≤ (1/(R : ℚ))/100 ∧
      (1 : ℚ)/(R : ℚ)^192 ≤ (1/(R : ℚ))/100 := by
  let a := (R : ℚ)
  have a8 : 8 ≤ a := by dsimp [a]; exact_mod_cast large
  have a0 : 0 < a := by linarith only [a8]
  have a1 : 1 ≤ a := by linarith only [a8]
  have cube : (4500 : ℚ) ≤ a^5 := by
    exact (show (4500:ℚ) ≤ 8^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) a8 5)
  have big : (4500 : ℚ) ≤ a^13 := cube.trans (pow_le_pow_right₀ a1 (by decide))
  have bigger : (100 : ℚ) ≤ a^191 :=
    (show (100:ℚ) ≤ 4500 by norm_num).trans (big.trans (pow_le_pow_right₀ a1 (by decide)))
  have right : 0 < a*100 := by positivity
  have conv : (1/a)/100 = 1/(a*100) := by ring
  change 45/a^14 ≤ (1/a)/100 ∧ 1/a^192 ≤ (1/a)/100
  rw [conv]
  constructor
  · apply (div_le_div_iff₀ (pow_pos a0 _) right).mpr
    calc
      _ = a*4500 := by ring
      _ ≤ a*a^13 := mul_le_mul_of_nonneg_left big a0.le
      _ = _ := by ring
  · apply (div_le_div_iff₀ (pow_pos a0 _) right).mpr
    calc
      _ = a*100 := by ring
      _ ≤ a*a^191 := mul_le_mul_of_nonneg_left bigger a0.le
      _ = _ := by ring

theorem scaled_load_allowances {R : Nat} (large : 8 ≤ R) {r : ℚ}
    (lower : 3/50 ≤ r) (top : r ≤ 1) :
    let ρ := narrowingRate
    let sR := 1-ρ*r
    let sP := 1-ρ*r-narrowingSlackPenalty R
    let δ := ρ*(45/(R : ℚ)^14)
    let f := 1/(R : ℚ)^192
    let ξ := narrowingTrim R
    let E := narrowingLoadError R
    0 < sR ∧ 0 < sP ∧
      r*((1-ρ)*sP + δ/sR) + 2*ξ + r*f/sR ≤ r*sP*(1-ρ+E) ∧
      r*((1-ρ)*sR + δ) + ξ ≤ r*sR*(1-ρ+E) := by
  let ρ := narrowingRate
  let sR := 1-ρ*r
  let sP := 1-ρ*r-narrowingSlackPenalty R
  let δ := ρ*(45/(R : ℚ)^14)
  let f := 1/(R : ℚ)^192
  let ξ := narrowingTrim R
  let E := narrowingLoadError R
  have a8 : (8:ℚ) ≤ R := by exact_mod_cast large
  have a0 : (0:ℚ) < R := by linarith only [a8]
  have a1 : (1:ℚ) ≤ R := by linarith only [a8]
  have r0 : 0 ≤ r := by linarith only [lower]
  have rate : 0 ≤ ρ ∧ ρ ≤ 1/4 := by norm_num [ρ, narrowingRate]
  have halfR : 1/2 ≤ sR := by
    have h := mul_le_mul_of_nonneg_left top rate.1
    dsimp [sR]
    linarith only [h, rate.2]
  have halfP : 1/2 ≤ sP := by
    have huge : ((R : ℚ)^14) ≥ 512 :=
      (show (512:ℚ) = 8^3 by norm_num).trans_le
        ((pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 8) a8 3).trans (pow_le_pow_right₀ a1 (by decide)))
    have penalty : narrowingSlackPenalty R ≤ 1/4 := by
      unfold narrowingSlackPenalty
      exact (div_le_iff₀ (pow_pos a0 _)).mpr (by linarith only [huge])
    have m := mul_le_mul_of_nonneg_left top rate.1
    change 1/2 ≤ 1 - ρ * r - narrowingSlackPenalty R
    linarith only [m, rate.2, penalty]
  have sR0 : 0 < sR := by linarith only [halfR]
  have sP0 : 0 < sP := by linarith only [halfP]
  have δ0 : 0 ≤ δ := mul_nonneg rate.1 (by positivity)
  have f0 : 0 ≤ f := by positivity
  have ξ0 : 0 ≤ ξ := by unfold ξ narrowingTrim; positivity
  have E0 : 0 ≤ E := by unfold E narrowingLoadError; positivity
  have hf := (scaled_small_inverse large).2
  have hδ : δ ≤ ξ/100 := by
    refine (show δ ≤ (45:ℚ)/(R : ℚ)^14 by
      dsimp [δ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith only [rate.2])
        (show 0 ≤ (45:ℚ)/(R : ℚ)^14 by positivity)).trans (scaled_small_inverse large).1
  have hMean : r*(δ/sR) ≤ ξ/50 := by
    have div := div_le_div_of_nonneg_left (show 0 ≤ ξ/100 by positivity) (by norm_num : (0:ℚ) < 1/2) halfR
    have p := (div_le_div_of_nonneg_right hδ sR0.le).trans div
    have x := mul_le_mul top p (div_nonneg δ0 sR0.le) zero_le_one
    linarith only [x]
  have hTail : r*f/sR ≤ ξ/50 := by
    have rf := mul_le_mul top hf f0 zero_le_one
    rw [one_mul] at rf
    refine (div_le_div_of_nonneg_right rf sR0.le).trans ?_
    have h := div_le_div_of_nonneg_left (show 0 ≤ ξ/100 by positivity) (by norm_num : (0:ℚ) < 1/2) halfR
    exact h.trans_eq (by ring)
  have colorMean : r*δ ≤ ξ/100 := by
    simpa only [one_mul] using mul_le_mul top hδ δ0 zero_le_one
  have budget (z : ℚ) (largeZ : 1/2 ≤ z) : 6*ξ ≤ r*z*E := by
    have prod := mul_le_mul lower largeZ (by norm_num : (0:ℚ) ≤ 1/2) r0
    have h := mul_le_mul_of_nonneg_right prod E0
    change 6*ξ ≤ r*z*E
    exact (show 6*ξ = ((3/50:ℚ)*(1/2))*E by dsimp [ξ,E,narrowingTrim,narrowingLoadError]; ring).trans_le h
  refine ⟨sR0,sP0,?_,?_⟩
  · change r*((1-ρ)*sP+δ/sR)+2*ξ+r*f/sR ≤ r*sP*(1-ρ+E)
    have h := budget sP halfP
    nlinarith only [hMean,hTail,h,ξ0]
  · change r*((1-ρ)*sR+δ)+ξ ≤ r*sR*(1-ρ+E)
    have h := budget sR halfR
    nlinarith only [colorMean,h,ξ0]

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def scaledProposalRate : ℚ := 1/8

theorem scaledProposalRate_nonneg : 0 ≤ scaledProposalRate := by norm_num [scaledProposalRate]

theorem scaledProposalRate_le_one : scaledProposalRate ≤ 1 := by norm_num [scaledProposalRate]

def scaledNarrowingLaw (acceptance : A.Id → FiniteProbability Bool)
    (heads : Fin n → FiniteProbability Bool) (colors : A.Id → FiniteProbability Bool) :
    FiniteProbability A.NarrowingDraw :=
  A.narrowingLaw (A.acceptanceRound acceptance scaledProposalRate
    scaledProposalRate_nonneg scaledProposalRate_le_one) heads colors

def scaledErrorCorrelation (R : Nat) : ℚ :=
  narrowingRate*(45/(R : ℚ)^14)

structure ScaledNarrowingCalibration (J : Graph (Fin n)) (R : Nat) (r : ℚ) where
  acceptance : A.Id → FiniteProbability Bool
  heads : Fin n → FiniteProbability Bool
  colors : A.Id → FiniteProbability Bool
  headChance : ∀ y, (A.scaledNarrowingLaw acceptance heads colors).mass
    (fun ω => A.headSurvives J ω y) = 1-narrowingRate*r
  bothChance : ∀ f, (A.scaledNarrowingLaw acceptance heads colors).mass
    (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f) =
      (1-narrowingRate*r)*(1-narrowingRate*r-narrowingSlackPenalty R)
  headCorrelation : ∀ f, let Q := A.scaledNarrowingLaw acceptance heads colors
    |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) && A.headSurvives J ω (A.head f)) -
      (1-narrowingRate)*Q.mass (fun ω => A.headSurvives J ω (A.head f))| ≤ scaledErrorCorrelation R
  bothCorrelation : ∀ f, let Q := A.scaledNarrowingLaw acceptance heads colors
    |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
      (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) -
      (1-narrowingRate)*Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)| ≤
        scaledErrorCorrelation R

theorem exists_scaled_narrowing_calibration (J : Graph (Fin n)) {R : Nat} (large : 8 ≤ R)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    {r : ℚ} (lower : 3/50 ≤ r) (top : r ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ r) :
    Nonempty (A.ScaledNarrowingCalibration J R r) := by
  let p := scaledProposalRate
  let L := R^14
  have p0 : 0 < p := by norm_num [p,scaledProposalRate]
  have p1 : p ≤ 1 := scaledProposalRate_le_one
  have small : p ≤ 1/4 := by norm_num [p,scaledProposalRate]
  have rho : p*(1-2*p) = narrowingRate := by norm_num [p,scaledProposalRate,narrowingRate]
  have l0 : 0 < L := pow_pos (show 0 < R by omega) _
  have heads (y : Fin n) := (headCap y).trans top
  have colors (x : Fin n) (c : Fin q) := (colorCap x c).trans top
  have scalar := scaled_load_allowances large lower top
  have pen : 88/(L : ℚ) = narrowingSlackPenalty R := by simp [L,narrowingSlackPenalty]
  have sP : 0 < 1-(p*(1-2*p))*r-88/(L : ℚ) := by rw [rho,pen]; exact scalar.2.1
  obtain ⟨acceptance,head,color,marginal,headsAccepted,bothAccepted⟩ :=
    A.exists_calibrated_narrowing_law J p0 p1 small top top headCap colorCap l0 sizes sP
  have headCorr (f : A.Id) :=
    A.narrowed_head_clean_source J p0 p1 acceptance small l0 sizes heads colors marginal head color
      (A.source f) (A.head f) (Nat.zero_lt_of_lt f.2.isLt)
  have bothCorr (f : A.Id) :=
    A.narrowed_both_clean_source J p0 p1 acceptance small l0 sizes heads colors marginal head color f
  simp only [rho,pen] at headsAccepted bothAccepted headCorr bothCorr
  refine ⟨⟨acceptance,head,color,headsAccepted,bothAccepted,?_ ,?_⟩⟩
  · intro e
    simpa only [scaledNarrowingLaw, scaledErrorCorrelation, p, L, Nat.cast_pow] using headCorr e
  · intro e
    simpa only [scaledNarrowingLaw, scaledErrorCorrelation, p, L, Nat.cast_pow] using bothCorr e

/-- Once a sample avoids the three core deviation tests, its
calibrated statistics give the scaled narrowing load estimates. -/
theorem estimates_of_scaled_narrowing (J : Graph (Fin n)) {R D : Nat} (large : 8 ≤ R)
    (degree : D ≤ R^16) (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^649)
    {r : ℚ} (lower : 3/50 ≤ r) (top : r ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ r)
    (law : A.ScaledNarrowingCalibration J R r) (sample : A.NarrowingDraw)
    (good : ∀ test, A.narrowingDeviationBad J scaledProposalRate_nonneg scaledProposalRate_le_one
      law.acceptance law.heads law.colors (R^14) (narrowingTrim R)
      (narrowingTrim R) test (A.statistic J sample test) = false) :
    A.NarrowingEstimates J sample narrowingRate r r
      (narrowingSlackPenalty R) (narrowingTrim R) (narrowingLoadError R) := by
  have scalar := scaled_load_allowances large lower top
  dsimp only at scalar
  have d0 : 0 ≤ scaledErrorCorrelation R := by unfold scaledErrorCorrelation narrowingRate; positivity
  have tr : 0 ≤ narrowingTrim R := by unfold narrowingTrim; positivity
  have rLe : narrowingRate ≤ 1 := by norm_num [narrowingRate]
  refine A.narrowingEstimates_of_deviations J scaledProposalRate_nonneg scaledProposalRate_le_one
    law.acceptance law.heads law.colors sizes tr tr d0 rLe headCap colorCap scalar.1 scalar.2.1.le
    scalar.2.2.1 scalar.2.2.2 law.headChance law.bothChance law.headCorrelation law.bothCorrelation ?_
    sample good
  dsimp only
  intro test
  exact A.scaled_narrowing_statistic_tail J large degree dG dJ sizes
    (fun y => (headCap y).trans top) (fun x c => (colorCap x c).trans top) expSmall
    law.acceptance law.heads law.colors test

/-- The unweighted narrowing round has an actual successful sample
at every sufficiently large scale, with an explicit load recurrence. -/
theorem exists_scaled_narrowing_round (J : Graph (Fin n)) {R D : Nat} (large : 8 ≤ R)
    (degree : D ≤ R^16) (palette : q ≤ D+1)
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length)
    (expSmall : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^649)
    {r : ℚ} (lower : 3/50 ≤ r) (top : r ≤ 1)
    (headCap : ∀ y, A.headLoad y ≤ r) (colorCap : ∀ x c, A.conflictLoad J x c ≤ r) :
    ∃ sample : A.NarrowingDraw, A.NarrowingEstimates J sample narrowingRate r r
      (narrowingSlackPenalty R) (narrowingTrim R) (narrowingLoadError R) := by
  let p : ℚ := 1/8
  let L := R^14
  let δ := narrowingRate*(45/(L : ℚ))
  let fail := 1/(R : ℚ)^192
  have p0 : 0 < p := by norm_num [p]
  have p1 : p ≤ 1 := by norm_num [p]
  have small : p ≤ 1/4 := by norm_num [p]
  have rho : p*(1-2*p) = narrowingRate := by norm_num [p,narrowingRate]
  have l0 : 0 < L := pow_pos (show 0 < R by omega) _
  have heads (y : Fin n) := (headCap y).trans top
  have colors (x : Fin n) (c : Fin q) := (colorCap x c).trans top
  have scalar := scaled_load_allowances large lower top
  dsimp only at scalar
  have pen : 88/(L : ℚ) = narrowingSlackPenalty R := by simp [L,narrowingSlackPenalty]
  have sP : 0 < 1-(p*(1-2*p))*r-88/(L : ℚ) := by rw [rho,pen]; exact scalar.2.1
  obtain ⟨acceptance,head,color,marginal,headsAccepted,bothAccepted⟩ :=
    A.exists_calibrated_narrowing_law J p0 p1 small top top headCap colorCap l0 sizes sP
  have headCorr (f : A.Id) :=
    A.narrowed_head_clean_source J p0 p1 acceptance small l0 sizes heads colors marginal head color
      (A.source f) (A.head f) (Nat.zero_lt_of_lt f.2.isLt)
  have bothCorr (f : A.Id) :=
    A.narrowed_both_clean_source J p0 p1 acceptance small l0 sizes heads colors marginal head color f
  simp only [rho,pen] at headsAccepted bothAccepted headCorr bothCorr
  have d0 : 0 ≤ δ := by dsimp [δ,narrowingRate]; positivity
  have tr : 0 ≤ narrowingTrim R := by unfold narrowingTrim; positivity
  have rLe : narrowingRate ≤ 1 := by norm_num [narrowingRate]
  exact A.exists_narrowing_estimates_of_tail J p0.le p1 acceptance head color dG dJ sizes tr tr d0 rLe headCap colorCap
    scalar.1 scalar.2.1.le (scaled_localLemma_budget large degree palette)
    scalar.2.2.1 scalar.2.2.2 headsAccepted bothAccepted headCorr bothCorr
    (fun test => A.scaled_narrowing_statistic_tail J large degree dG dJ sizes heads colors expSmall
      acceptance head color test)

end

end WeakTotalColoring.OptionTable

