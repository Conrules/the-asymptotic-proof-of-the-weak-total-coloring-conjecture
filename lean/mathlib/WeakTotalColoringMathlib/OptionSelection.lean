import WeakTotalColoringMathlib.OptionScaledRound
import WeakTotalColoringMathlib.OptionNarrowingIteration

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

private theorem one_add_nat_mul_le_pow {g : ℚ} (g0 : 0 ≤ g) (k : Nat) :
    1 + (k : ℚ)*g ≤ (1+g)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have more : 0 ≤ (k : ℚ)*g*g := by positivity
    exact (show 1+((k : ℚ)+1)*g ≤ (1+(k : ℚ)*g)*(1+g) by nlinarith only [more]).trans
      (mul_le_mul_of_nonneg_right ih (by positivity))

private theorem half_slack_gain :
    1/400 ≤ (1/(1-narrowingRate*(3/50))-1)/2 := by
  norm_num [narrowingRate]

private theorem narrowing_gain_512 :
    (2 : ℚ) ≤ (slackMultiplier narrowingRate (3/50))^512 := by
  let g := (1/(1-narrowingRate*(3/50))-1)/2
  have nonneg : 0 ≤ g := by
    exact le_trans (by norm_num : (0:ℚ) ≤ 1/400) half_slack_gain
  have first : (2 : ℚ) ≤ 1 + 512*g := by norm_num [g,narrowingRate]
  exact first.trans (one_add_nat_mul_le_pow nonneg 512)

def optionScaleExponent (D : Nat) : Nat := D.log2/16+2

/-- A dyadic lower slack that permits a fixed number of narrowing
rounds while retaining power-sized lists. -/
def optionSlackLower (D : Nat) : ℚ := 1/(2 : ℚ)^(optionScaleExponent D/2048)

theorem narrowingDegreeScale {D : Nat} (D0 : 0 < D) :
    2*D ≤ (2^optionScaleExponent D)^16 := by
  let m := optionScaleExponent D
  have hi : D < 2^(D.log2+1) := (Nat.log2_lt D0.ne').mp (Nat.lt_succ_self _)
  have log : D.log2+2 ≤ m*16 := by dsimp [m,optionScaleExponent]; omega
  calc
    _ ≤ 2*2^(D.log2+1) := Nat.mul_le_mul_left 2 hi.le
    _ = 2^(D.log2+2) := by ring
    _ ≤ 2^(m*16) := Nat.pow_le_pow_right (by decide) log
    _ = _ := by rw [pow_mul]

theorem narrowingInitialSize {D Rounds : Nat} (D0 : 0 < D)
    (mLarge : 4096 ≤ optionScaleExponent D)
    (definition : Rounds = 512*(optionScaleExponent D/2048+1)) :
    10*(8^Rounds*(2^optionScaleExponent D)^14) ≤ D := by
  let m := optionScaleExponent D
  let k := m/2048
  have mk : 2048*k ≤ m := by dsimp [k]; omega
  have base : 16*(m-2) ≤ D.log2 := by dsimp [m,optionScaleExponent]; omega
  have exponents : 3*Rounds+14*m+4 ≤ 16*(m-2) := by
    change Rounds = 512*(k+1) at definition
    change 4096 ≤ m at mLarge
    omega
  calc
    _ ≤ 16*(8^Rounds*(2^m)^14) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(3*Rounds+14*m+4) := by
      rw [show (16 : Nat) = 2^4 by decide, show (8 : Nat) = 2^3 by decide]
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2^(16*(m-2)) := Nat.pow_le_pow_right (by decide) exponents
    _ ≤ _ := (Nat.pow_le_pow_right (by decide) base).trans (Nat.log2_self_le D0.ne')

theorem narrowingLossUpper {R : Nat} (large : 720 ≤ R) :
    narrowingSlackPenalty R+narrowingTrim R+1/((R^14 : Nat) : ℚ) ≤ 1/8 := by
  have r : (720 : ℚ) ≤ R := by exact_mod_cast large
  have r0 : (0 : ℚ) < R := by linarith only [r]
  have r1 : (1 : ℚ) ≤ R := by linarith only [r]
  have odds : 1/(R : ℚ)^14 ≤ 1/(R : ℚ) :=
    div_le_div_of_nonneg_left zero_le_one r0 (by
      calc
        (R : ℚ) = (R : ℚ)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ r1 (by decide : 1 ≤ 14))
  have pen : 88/(R : ℚ)^14 ≤ 88/(R : ℚ) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left odds (show (0:ℚ) ≤ 88 by norm_num)
  simp only [narrowingSlackPenalty,narrowingTrim,Nat.cast_pow]
  have m : (90 : ℚ)/(R : ℚ) ≤ 1/8 := (div_le_iff₀ r0).mpr (by linarith only [r])
  calc
    _ ≤ 88/(R : ℚ)+1/(R : ℚ)+1/(R : ℚ) := add_le_add (add_le_add pen le_rfl) odds
    _ = 90/(R : ℚ) := by ring
    _ ≤ _ := m

private theorem narrowingErrorUpper {R : Nat} (large : 1 ≤ R) :
    8*narrowingLoadError R+32*(narrowingSlackPenalty R+narrowingTrim R+1/((R^14 : Nat) : ℚ)) ≤
      4500/(R : ℚ) := by
  have r1 : (1 : ℚ) ≤ R := by exact_mod_cast large
  have r0 : (0 : ℚ) < R := zero_lt_one.trans_le r1
  have h : (R : ℚ) ≤ (R : ℚ)^14 := by
    calc
      _ = (R : ℚ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ r1 (by decide : 1 ≤ 14)
  have a := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 88 by norm_num) r0 h
  have b := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by norm_num) r0 h
  simp only [narrowingLoadError,narrowingSlackPenalty,narrowingTrim,Nat.cast_pow]
  calc
    _ ≤ 8*(200/(R : ℚ))+32*(88/(R : ℚ)+1/(R : ℚ)+1/(R : ℚ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a le_rfl) b) (by norm_num))
    _ = 4480/(R : ℚ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) r0.le

theorem narrowingSlackBudget {D : Nat} (mLarge : 4096 ≤ optionScaleExponent D) {s : ℚ}
    (slack : optionSlackLower D ≤ s) :
    let R := 2^optionScaleExponent D
    8*narrowingLoadError R+32*(narrowingSlackPenalty R+narrowingTrim R+1/((R^14 : Nat) : ℚ)) ≤
      ((1/(1-narrowingRate*(3/50))-1)/2)*s := by
  let m := optionScaleExponent D
  let k := m/2048
  let R : Nat := 2^m
  have m0 : 1 ≤ R := by exact Nat.one_le_pow _ _ (by decide)
  have r0 : (0:ℚ) < R := by exact_mod_cast (show 0 < R by omega)
  have space : k+32 ≤ m := by dsimp [k]; change 4096 ≤ m at mLarge; omega
  have room : (1800000 : ℚ)*(2 : ℚ)^k ≤ (R : ℚ) := by
    have factor : (1800000 : ℚ) ≤ 2^32 := by norm_num
    rw [show (R : ℚ) = (2 : ℚ)^m by dsimp [R]; push_cast; norm_num]
    calc
      _ ≤ (2 : ℚ)^32*(2 : ℚ)^k := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = (2 : ℚ)^(k+32) := by rw [pow_add, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) space
  have s0 : 0 ≤ s := (by unfold optionSlackLower; positivity : 0 ≤ optionSlackLower D).trans slack
  change _ ≤ ((1/(1-narrowingRate*(3/50))-1)/2)*s
  calc
    _ ≤ 4500/(R : ℚ) := narrowingErrorUpper m0
    _ ≤ (1/400 : ℚ)*(1/(2 : ℚ)^k) := by
      rw [show (1/400 : ℚ)*(1/(2 : ℚ)^k) = 1/(400*(2 : ℚ)^k) by ring]
      apply (div_le_div_iff₀ r0 (by positivity)).mpr
      exact (show (4500:ℚ)*(400*2^k)=1800000*2^k by ring).trans_le
        (by simpa only [one_mul] using room)
    _ ≤ (1/400 : ℚ)*s := mul_le_mul_of_nonneg_left slack (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right half_slack_gain s0

theorem narrowingFuel {D : Nat} {s : ℚ} (slack : optionSlackLower D ≤ s) :
    1 - (3/50 : ℚ) < (slackMultiplier narrowingRate (3/50))^(512*(optionScaleExponent D/2048+1))*s := by
  let k := optionScaleExponent D/2048
  let gain := slackMultiplier narrowingRate (3/50)
  have s0 : 0 ≤ s := (by unfold optionSlackLower; positivity : 0 ≤ optionSlackLower D).trans slack
  have h : (2 : ℚ)^(k+1) ≤ gain^(512*(k+1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) narrowing_gain_512 _
  have b : (2 : ℚ) ≤ (2 : ℚ)^(k+1)*s := by
    rw [pow_succ]
    have hk := mul_le_mul_of_nonneg_left slack (show 0 ≤ (2 : ℚ)^k*2 by positivity)
    change (2 : ℚ)^k*2*(1/(2 : ℚ)^k) ≤ _ at hk
    exact (show (2:ℚ) = (2 : ℚ)^k*2*(1/2^k) by field_simp).trans_le hk
  exact (show 1-(3/50:ℚ) < 2 by norm_num).trans_le (b.trans (mul_le_mul_of_nonneg_right h s0))

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}

/-- Unweighted selection in Section 6. The minimum slack is explicit
and decays as a fixed dyadic power of the degree. -/
theorem eventually_choose_options :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ {D : Nat}, D₀ ≤ D →
      ∀ (A : OptionTable old) (J : Graph (Fin n)),
      (∀ x, G.degree x ≤ D) → (∀ x, J.degree x ≤ 2*D) → q ≤ D+1 →
      (∀ x, 0 < (A.row x).length → D ≤ 10*(A.row x).length) →
      ∀ {s : ℚ}, optionSlackLower D ≤ s → s ≤ 1 →
        (∀ y, A.headLoad y ≤ 1-s) → (∀ x c, A.conflictLoad J x c ≤ 1-s) →
        ∃ choice : A.Outcome, A.CompatibleSelection J choice := by
  let threshold : Nat := max 4096 (2*(650:Nat).factorial)
  let cutoff : Nat := 2^(16*threshold)
  have cutoff0 : 0 < cutoff := by dsimp [cutoff]; positivity
  refine ⟨cutoff,cutoff0,?_⟩
  intro D large A J dG dJ palette initialSize s slack s1 heads colors
  let m := optionScaleExponent D
  let R : Nat := 2^m
  let rounds := 512*(m/2048+1)
  have d0 : 0 < D := cutoff0.trans_le large
  have log : 16*threshold ≤ D.log2 := (Nat.le_log2 d0.ne').mpr large
  have toM : threshold ≤ m := by dsimp [m,optionScaleExponent]; omega
  have mLarge : 4096 ≤ m := (le_max_left _ _).trans toM
  have baseR : m ≤ R := (Nat.lt_two_pow_self (n := m)).le
  have rLarge : 720 ≤ R := (by omega : 720 ≤ m).trans baseR
  have eight : 8 ≤ R := by omega
  have positiveR : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have reach : (2 : ℝ)*((650:Nat).factorial : ℝ) ≤ R := by
    exact_mod_cast ((le_max_right 4096 (2*(650:Nat).factorial)).trans (toM.trans baseR))
  have capExp : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^649 := by
    apply two_exp_neg_le_inverse_power_of_scale
      (D := (R : ℝ)) (u := (R : ℝ)) (alpha := 1) positiveR positiveR zero_lt_one 1 649
    · simp
    · simp
    · simpa only [one_mul, one_pow, div_one] using reach
  have s0 : 0 < s := (by unfold optionSlackLower; positivity : 0 < optionSlackLower D).trans_le slack
  have sizeForRounds (x : Fin n) (hx : 0 < (A.row x).length) :
      8^rounds * R^14 ≤ (A.row x).length := by
    have b := narrowingInitialSize d0 mLarge (show rounds = 512*(optionScaleExponent D/2048+1) from rfl)
    have h : 10*(8^rounds*R^14) ≤ 10*(A.row x).length := b.trans (initialSize x hx)
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have existence (B : OptionTable old) (r : ℚ) (lo : 3/50 < r) (hi : r ≤ 1-s)
      (h : ∀ y, B.headLoad y ≤ r) (c : ∀ x k, B.conflictLoad J x k ≤ r)
      (sz : ∀ x, 0 < (B.row x).length → R^14 ≤ (B.row x).length) :
      ∃ draw : B.NarrowingDraw, B.NarrowingEstimates J draw narrowingRate r r
        (narrowingSlackPenalty R) (narrowingTrim R) (narrowingLoadError R) :=
    B.exists_scaled_narrowing_round J eight (narrowingDegreeScale d0) (by omega)
      (fun x => (dG x).trans (by omega)) dJ sz capExp lo.le (by linarith only [hi,s0]) h c
  have minLarge : 8 ≤ R^14 := by
    have m := Nat.pow_le_pow_right (by omega : 0 < R) (show 1 ≤ 14 by decide)
    simpa only [pow_one] using eight.trans (by simpa only [pow_one] using m : R ≤ R^14)
  have pen0 : 0 ≤ narrowingSlackPenalty R := by unfold narrowingSlackPenalty; positivity
  have trim0 : 0 ≤ narrowingTrim R := by unfold narrowingTrim; positivity
  have error0 : 0 ≤ narrowingLoadError R := by unfold narrowingLoadError; positivity
  apply A.exists_selection_of_narrowing_rounds J (ρ := narrowingRate) (startSlack := s)
    (penalty := narrowingSlackPenalty R) (trimming := narrowingTrim R) (error := narrowingLoadError R)
    (L := R^14) (by norm_num [narrowingRate]) (by norm_num [narrowingRate]) s0 pen0 trim0 error0
    minLarge (narrowingLossUpper rLarge) (narrowingSlackBudget mLarge slack) existence rounds
    (load := 1-s) (sub_nonneg.mpr s1) le_rfl heads colors sizeForRounds
  simpa only [sub_sub_cancel] using narrowingFuel slack

end

end WeakTotalColoring.OptionTable

