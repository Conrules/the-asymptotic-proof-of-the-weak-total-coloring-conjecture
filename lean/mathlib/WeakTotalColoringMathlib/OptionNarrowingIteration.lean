import WeakTotalColoringMathlib.OptionNarrowingRecurrence
import WeakTotalColoringMathlib.OptionNarrowingSelection

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem narrowingFactor_ge_quarter {ρ z penalty trimming loss : ℚ}
    (rho : 0 ≤ ρ) (rhoUpper : ρ ≤ 1/4) (z1 : z ≤ 1)
    (pen0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming) (loss0 : 0 ≤ loss)
    (small : penalty + trimming + loss ≤ 1/8) :
    1/4 ≤ narrowingFactor ρ z z penalty trimming := by
  let R := 1 - ρ * z
  have low : 3/4 ≤ R := by
    dsimp [R]
    linarith only [rhoUpper, mul_le_mul_of_nonneg_left z1 rho]
  have lower : 5/8 ≤ R - penalty := by linarith only [low, small, trim0, loss0]
  have product := mul_le_mul low lower (show 0 ≤ (5/8 : ℚ) by norm_num)
    (show 0 ≤ R by linarith only [low])
  change 1/4 ≤ R * (R - penalty) - trimming
  linarith only [product, small, pen0, loss0]

private theorem narrowed_size_ge_eighth (J : Graph (Fin n)) (sample : A.NarrowingDraw)
    {factor : ℚ} (factorLower : 1/4 ≤ factor)
    (enough : ∀ x, A.sourceTaken J x sample.proposals = false →
      ⌊((A.row x).length : ℚ) * factor⌋₊ ≤ (A.twoTestIndices J sample x).length)
    (x : Fin n) (nonempty : 0 < ((A.narrowed J sample factor).row x).length)
    (oldLarge : 8 ≤ (A.row x).length) :
    (A.row x).length ≤ 8 * ((A.narrowed J sample factor).row x).length := by
  have size := A.narrowed_size J sample factor enough x
  have notTaken : A.sourceTaken J x sample.proposals = false := by
    cases h : A.sourceTaken J x sample.proposals
    · rfl
    · have quota : A.roundQuota J sample factor x = 0 := by
        unfold roundQuota
        rw [if_pos h]
      exact False.elim ((Nat.ne_of_gt nonempty) (size.trans quota))
  simp only [roundQuota, notTaken, Bool.false_eq_true, if_false] at size
  have oldSize : (8 : ℚ) ≤ (A.row x).length := by exact_mod_cast oldLarge
  have smallFloor := Nat.lt_floor_add_one ((A.row x).length * factor)
  rw [← size] at smallFloor
  have smallFactor := mul_le_mul_of_nonneg_left factorLower (show 0 ≤ ((A.row x).length : ℚ) by positivity)
  have bound : ((A.row x).length : ℚ) ≤ 8 * ((A.narrowed J sample factor).row x).length := by
    linarith only [oldSize, smallFloor, smallFactor]
  exact_mod_cast bound

/-- Iterated narrowing carries a per-stage state and additional
conditions on the selection, while preserving completeness and noncompetition. -/
theorem exists_selection_of_narrowing_rounds_with_state (J : Graph (Fin n))
    (State : OptionTable old → Nat → Type*)
    (successful : ∀ (B : OptionTable old) k, State B k → B.Outcome → Prop)
    {ρ startSlack penalty trimming error : ℚ} {L : Nat}
    (rho0 : 0 < ρ) (rhoUpper : ρ ≤ 1/4) (initialSlack : 0 < startSlack)
    (pen0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming) (error0 : 0 ≤ error)
    (large : 8 ≤ L)
    (small : penalty + trimming + 1 / (L : ℚ) ≤ 1/8)
    (budget : 8 * error + 32 * (penalty + trimming + 1 / (L : ℚ)) ≤
      ((1 / (1 - ρ * (3/50)) - 1) / 2) * startSlack)
    (finish : ∀ (B : OptionTable old) k (state : State B k),
      (∀ y, B.headLoad y ≤ 3/50) → (∀ x c, B.conflictLoad J x c ≤ 3/50) →
      ∃ choice : B.Outcome, B.CompatibleSelection J choice ∧ successful B k state choice)
    (samples : ∀ (B : OptionTable old) z, 3/50 < z → z ≤ 1 - startSlack →
      (∀ y, B.headLoad y ≤ z) → (∀ x c, B.conflictLoad J x c ≤ z) →
      (∀ x, 0 < (B.row x).length → L ≤ (B.row x).length) →
      ∀ k (state : State B (k+1)),
      ∃ ω : B.NarrowingDraw, B.NarrowingEstimates J ω ρ z z penalty trimming error ∧
        let f := narrowingFactor ρ z z penalty trimming
        let C := B.narrowed J ω f
        ∃ next : State C k, ∀ later : C.Outcome, successful C k next later →
          successful B (k+1) state (B.extendNarrowedChoice J ω f later))
    (rounds : Nat) {load : ℚ} (load0 : 0 ≤ load) (load1 : load ≤ 1 - startSlack)
    (heads : ∀ y, A.headLoad y ≤ load) (colors : ∀ x c, A.conflictLoad J x c ≤ load)
    (sizes : ∀ x, 0 < (A.row x).length → 8 ^ rounds * L ≤ (A.row x).length)
    (fuel : 1 - (3/50 : ℚ) < (slackMultiplier ρ (3/50)) ^ rounds * (1 - load))
    (state : State A rounds) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧ successful A rounds state choice := by
  let level := (3/50 : ℚ)
  let gain := slackMultiplier ρ level
  let E := 8 * error + 32 * (penalty + trimming + 1 / (L : ℚ))
  have l0 : 0 < L := by omega
  have lrat : (8 : ℚ) ≤ L := by exact_mod_cast large
  have rho1 : ρ < 1 := by linarith only [rhoUpper]
  have gain1 : 1 < gain := slackMultiplier_gt_one rho0 rho1 (by norm_num) (by norm_num)
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have all (remaining : Nat) : ∀ (B : OptionTable old) (z : ℚ),
      0 ≤ z → z ≤ 1 - startSlack →
      (∀ y, B.headLoad y ≤ z) → (∀ x c, B.conflictLoad J x c ≤ z) →
      (∀ x, 0 < (B.row x).length → 8 ^ remaining * L ≤ (B.row x).length) →
      1 - level < gain ^ remaining * (1 - z) →
      ∀ current : State B remaining,
      ∃ choice : B.Outcome, B.CompatibleSelection J choice ∧ successful B remaining current choice := by
    induction remaining with
    | zero =>
      intro B z _ _ h c _ enough current
      have zLe : z ≤ level := by simp only [pow_zero, one_mul] at enough; linarith only [enough]
      exact finish B _ current (fun y => (h y).trans zLe)
        (fun x col => (c x col).trans zLe)
    | succ k ih =>
      intro B z z0 zBound h c rowLarge quality current
      by_cases zLe : z ≤ level
      · exact finish B _ current (fun y => (h y).trans zLe)
          (fun x col => (c x col).trans zLe)
      have zgt : level < z := lt_of_not_ge zLe
      have z1 : z ≤ 1 := by linarith only [zBound, initialSlack]
      have nonempty_size (x : Fin n) (hn : 0 < (B.row x).length) : L ≤ (B.row x).length := by
        have eight : 1 ≤ 8 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        have base := Nat.mul_le_mul_right L eight
        simpa only [one_mul] using base.trans (rowLarge x hn)
      obtain ⟨ω, estimates, nextState, liftCertificate⟩ := samples B z zgt zBound h c nonempty_size k current
      let f := narrowingFactor ρ z z penalty trimming
      let C := B.narrowed J ω f
      let next := loadStep ρ z + E
      have lowerF : 1/4 ≤ f := narrowingFactor_ge_quarter rho0.le rhoUpper z1 pen0 trim0 (by positivity) small
      have absolute : (1 : ℚ) / L ≤ 1/8 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) lrat
      have fpos : 0 < f - 1 / (L : ℚ) := by linarith only [lowerF, absolute]
      have update := B.narrowed_load_recurrence J ω estimates rho0.le rhoUpper z0 z1 z0 z1 pen0 trim0 error0
        l0 nonempty_size small
      have hnext : ∀ y, C.headLoad y ≤ next := update.1
      have cnext : ∀ x col, C.conflictLoad J x col ≤ next := update.2
      have grow : gain * (1 - z) ≤ 1 - next :=
        load_slack_growth rho0 rho1 (by norm_num : 0 < level) zgt.le zBound initialSlack
          (by rfl : next ≤ loadStep ρ z + E) budget
      have zslack : 0 ≤ 1 - z := sub_nonneg.mpr z1
      have nextBound : next ≤ 1 - startSlack := by
        have h := mul_le_mul_of_nonneg_right gain1.le zslack
        simp only [one_mul] at h
        linarith only [h, grow, zBound]
      have next0 : 0 ≤ next := by
        have denom : 0 ≤ 1 - ρ * z := by linarith only [mul_le_mul_of_nonneg_left z1 rho0.le, rhoUpper]
        have numerator : 0 ≤ z * (1 - ρ) := mul_nonneg z0 (by linarith only [rhoUpper])
        exact add_nonneg (div_nonneg numerator denom) E0
      have rowNext (x : Fin n) (hn : 0 < (C.row x).length) : 8 ^ k * L ≤ (C.row x).length := by
        let j : Fin (C.row x).length := ⟨0, hn⟩
        have oldPos : 0 < (B.row x).length :=
          Nat.zero_lt_of_lt (B.narrowedEmbedding J ω f (⟨x,j⟩ : C.Id)).2.isLt
        have comp := B.narrowed_size_ge_eighth J ω lowerF estimates.enough x hn (large.trans (nonempty_size x oldPos))
        have base := (rowLarge x oldPos).trans comp
        rw [Nat.pow_succ', Nat.mul_assoc] at base
        exact Nat.le_of_mul_le_mul_left base (by decide)
      have qualityNext : 1 - level < gain ^ k * (1 - next) := by
        rw [pow_succ, mul_assoc] at quality
        exact quality.trans_le (mul_le_mul_of_nonneg_left grow (pow_nonneg (zero_le_one.trans gain1.le) _))
      obtain ⟨later, selected, certificate⟩ := ih C next next0 nextBound hnext cnext rowNext qualityNext nextState
      exact ⟨B.extendNarrowedChoice J ω f later,
        B.extend_narrowed_selection J ω f later selected l0 nonempty_size fpos estimates.enough,
        liftCertificate later certificate⟩
  exact all rounds A load load0 load1 heads colors sizes fuel state

/-- Once a good sample exists whenever the current loads are above
the target, fixed many narrowing rounds and one terminal rounding
produce a compatible choice on every original nonempty row. -/
theorem exists_selection_of_narrowing_rounds (J : Graph (Fin n))
    {ρ startSlack penalty trimming error : ℚ} {L : Nat}
    (rho0 : 0 < ρ) (rhoUpper : ρ ≤ 1/4) (initialSlack : 0 < startSlack)
    (pen0 : 0 ≤ penalty) (trim0 : 0 ≤ trimming) (error0 : 0 ≤ error)
    (large : 8 ≤ L)
    (small : penalty + trimming + 1 / (L : ℚ) ≤ 1/8)
    (budget : 8 * error + 32 * (penalty + trimming + 1 / (L : ℚ)) ≤
      ((1 / (1 - ρ * (3/50)) - 1) / 2) * startSlack)
    (samples : ∀ (B : OptionTable old) z, 3/50 < z → z ≤ 1 - startSlack →
      (∀ y, B.headLoad y ≤ z) → (∀ x c, B.conflictLoad J x c ≤ z) →
      (∀ x, 0 < (B.row x).length → L ≤ (B.row x).length) →
      ∃ ω : B.NarrowingDraw, B.NarrowingEstimates J ω ρ z z penalty trimming error)
    (rounds : Nat) {load : ℚ} (load0 : 0 ≤ load) (load1 : load ≤ 1 - startSlack)
    (heads : ∀ y, A.headLoad y ≤ load) (colors : ∀ x c, A.conflictLoad J x c ≤ load)
    (sizes : ∀ x, 0 < (A.row x).length → 8 ^ rounds * L ≤ (A.row x).length)
    (fuel : 1 - (3/50 : ℚ) < (slackMultiplier ρ (3/50)) ^ rounds * (1 - load)) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice := by
  have finish (B : OptionTable old) (k : Nat) (_ : Unit)
      (h : ∀ y, B.headLoad y ≤ 3/50) (c : ∀ x col, B.conflictLoad J x col ≤ 3/50) :
      ∃ choice : B.Outcome, B.CompatibleSelection J choice ∧ True := by
    obtain ⟨choice,valid⟩ := B.exists_terminal_selection J h c
    exact ⟨choice,valid,trivial⟩
  have sample (B : OptionTable old) z (lo : 3/50 < z) (hi : z ≤ 1-startSlack)
      (h : ∀ y, B.headLoad y ≤ z) (c : ∀ x col, B.conflictLoad J x col ≤ z)
      (sz : ∀ x, 0 < (B.row x).length → L ≤ (B.row x).length) (k : Nat) (_ : Unit) :
      ∃ ω : B.NarrowingDraw, B.NarrowingEstimates J ω ρ z z penalty trimming error ∧
        ∃ _ : Unit, ∀ _ : (B.narrowed J ω (narrowingFactor ρ z z penalty trimming)).Outcome,
          True → True := by
    obtain ⟨ω,estimates⟩ := samples B z lo hi h c sz
    exact ⟨ω,estimates,(),fun _ h => h⟩
  obtain ⟨choice,valid,_⟩ := A.exists_selection_of_narrowing_rounds_with_state J
    (fun _ _ => Unit) (fun _ _ _ _ => True) rho0 rhoUpper initialSlack pen0 trim0 error0
    large small budget finish sample rounds load0 load1 heads colors sizes fuel ()
  exact ⟨choice,valid⟩

end

end WeakTotalColoring.OptionTable

