import WeakTotalColoringMathlib.OptionWeightedAsymptoticConclusion

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u

set_option maxHeartbeats 850000 in
set_option exponentiation.threshold 512 in
/-- Weighted Section 6 at the common dyadic scale. The exponents
correspond to a = 400/scale and ζ = 20/scale. The degree cutoff
depends only on the scale and the fixed bounds for the score tests. -/
theorem eventually_choose_weighted_options (scale C incidencePower logPower : Nat) (scaleLarge : 6560 ≤ scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧
      ∀ {D n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)}, D₀ ≤ D →
      ∀ (A : OptionTable old) (J : Graph (Fin n)), (∀ x, G.degree x ≤ D) →
      (∀ x, J.degree x ≤ 2*D) → q ≤ D+1 →
      (∀ x, 0 < (A.row x).length → D ≤ 10*(A.row x).length) →
      ∀ {s : ℚ}, optionSlackLower D ≤ s → s ≤ 1 →
      (∀ y, A.headLoad y ≤ 1-s) → (∀ x c, A.conflictLoad J x c ≤ 1-s) →
      ∀ {I : Type u} (T : Finset I) (P : WeightedTestParameters I q) (coeff : I → A.Id → Nat),
        A.WeightedTestFamily T P coeff → P.multiplicity ≤ D^incidencePower →
        (∀ t ∈ T, 0 < P.cap t) →
        (∀ t ∈ T, P.total t*(dyadicDegreeRoot D scale)^400 ≤ C*D^2) →
        (∀ t ∈ T, if (P.color t).isSome then P.cap t*(dyadicDegreeRoot D scale)^20 ≤ (C+1)*D
          else P.cap t ≤ (D.log2+1)^logPower) →
        ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
          ∀ t ∈ T, A.selectedScore choice (coeff t) ≤ (dyadicDegreeRoot D scale)^(scale-8) := by
  let power := weightedOptionFailurePower incidencePower
  let core := 49+(power+power)
  let cutoff := max 4096 (2*(core+1).factorial)
  let cutoffDegree := 2^(16*cutoff)
  let proposal := scale*power+1
  let proposalRoom := max 2 (2*proposal.factorial*8^proposal)
  let roomFactor := 10000*(C+incidencePower+20)
  have scale0 : 0 < scale := by omega
  obtain ⟨D₁,D₁pos,poly⟩ := eventually_log2_power_le_dyadicDegreeRoot scale (2^scale*roomFactor)
    (logPower+3) scale0
  obtain ⟨D₂,_,rootLarge⟩ := eventually_dyadicDegreeRoot_ge scale proposalRoom scale0
  refine ⟨max (max D₁ D₂) cutoffDegree, D₁pos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro D n q G old enough A J dG dJ palette initialRows s slack s1 heads colors I T P coeff family incidence cap0 total shapes
  let r := dyadicDegreeRoot D scale
  let U := weightedOptionRoot D scale
  let m := optionScaleExponent D
  let R : Nat := 2^m
  let rounds := weightedOptionRounds D
  let M := weightedOptionInitialMass D scale C
  let incr := weightedOptionMassIncrement D scale C
  let threshold := fun t => weightedOptionThreshold D scale C (P.color t).isSome
  have Dpos : 0 < D := D₁pos.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans enough))
  have mCutoff : cutoff ≤ m := by
    have hDegree := (le_max_right (max D₁ D₂) cutoffDegree).trans enough
    have h := (Nat.le_log2 Dpos.ne').mpr hDegree
    change 16*cutoff ≤ D.log2 at h
    dsimp [m,optionScaleExponent]
    omega
  have mLarge : 4096 ≤ m := (le_max_left _ _).trans mCutoff
  have mReach : m ≤ R := (Nat.lt_two_pow_self (n := m)).le
  have Rlarge : 720 ≤ R := (by omega : 720 ≤ m).trans mReach
  have Rpos : 0 < R := by omega
  have rootBig : proposalRoom ≤ r := rootLarge D ((le_max_right _ _).trans ((le_max_left _ _).trans enough))
  have r2 : 2 ≤ r := (le_max_left _ _).trans rootBig
  have rPos : 0 < r := by omega
  have roomFull : (2^scale*roomFactor)*(D.log2+1)^(logPower+3) ≤ r :=
    poly D ((le_max_left _ _).trans ((le_max_left _ _).trans enough))
  have rU : r ≤ U := by
    change r ≤ r^10
    simpa only [pow_one] using Nat.pow_le_pow_right rPos (show 1 ≤ 10 by decide)
  have room : roomFactor*(D.log2+1)^(logPower+3) ≤ U := by
    have powRoom : roomFactor ≤ 2^scale*roomFactor := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right roomFactor (Nat.one_le_pow _ _ (by decide : 0 < (2 : Nat)))
    exact (Nat.mul_le_mul_right _ powRoom).trans (roomFull.trans rU)
  have Upos : 0 < U := weightedOptionRoot_pos D scale
  have Ubound : U^1 ≤ U^41 := Nat.pow_le_pow_right Upos (by decide)
  have UleR : U ≤ R := (by simpa only [pow_one] using Ubound : U ≤ U^41).trans
    (weightedOptionRoot_le_scale D scale scaleLarge)
  have deg : 2*D ≤ R^16 := narrowingDegreeScale Dpos
  have headDeg (x : Fin n) : G.degree x ≤ 2*D := (dG x).trans (by omega)
  have Rroot : R ≤ U^scale := weightedOption_scale_le_root_pow Dpos scale0 mLarge r2
  have pow0 : 300 ≤ power := by dsimp [power,weightedOptionFailurePower]; omega
  have rowSizes (x : Fin n) (live : 0 < (A.row x).length) : 8^rounds*R^14 ≤ (A.row x).length := by
    have a := narrowingInitialSize Dpos mLarge (show rounds = 512*(optionScaleExponent D/2048+1) by rfl)
    exact Nat.le_of_mul_le_mul_left (a.trans (initialRows x live)) (by decide)
  have expCore : 2*Real.exp (-(R : ℝ)) ≤ 1/(R : ℝ)^core := by
    have r0 : (0 : ℝ) < R := by exact_mod_cast Rpos
    apply two_exp_neg_le_inverse_power_of_scale (D := (R : ℝ)) (u := (R : ℝ)) (alpha := 1)
      r0 r0 zero_lt_one 1 core
    · simp
    · simp
    · have reach : 2*(core+1).factorial ≤ R := (le_max_right _ _).trans (mCutoff.trans mReach)
      simpa only [one_mul,one_pow,div_one] using (show (2 : ℝ)*((core+1).factorial : ℝ) ≤ R by exact_mod_cast reach)
  have expProp : 2*Real.exp (-((U : ℝ)/8)) ≤ 1/(R : ℝ)^power := by
    have r0 : (0 : ℝ) < R := by exact_mod_cast Rpos
    have u0 : (0 : ℝ) < U := by exact_mod_cast Upos
    apply two_exp_neg_le_inverse_power_of_scale (D := (R : ℝ)) (u := (U : ℝ)) (alpha := 1/8)
      r0 u0 (by norm_num) scale power
    · exact_mod_cast Rroot
    · rw [show (1/8 : ℝ)*(U : ℝ) = (U : ℝ)/8 by ring]
    · have h : 2*proposal.factorial*8^proposal ≤ U := (le_max_right _ _).trans (rootBig.trans rU)
      rw [← show proposal = scale*power+1 by rfl, div_pow, one_pow, div_div_eq_mul_div,div_one]
      exact_mod_cast h
  have totalU (t : I) (tm : t ∈ T) : P.total t*U^40 ≤ C*D^2 := by
    simpa only [U,weightedOptionRoot,← pow_mul] using total t tm
  have totalCoarse (t : I) (tm : t ∈ T) : P.total t ≤ C*D^2 := by
    have h : 1 ≤ U^40 := Nat.one_le_pow _ _ Upos
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (P.total t) h).trans (totalU t tm)
  have CLe : C ≤ R := by
    have h := weightedOption_polylog_room room (a := C) (j := 0) (by omega) (by omega)
    exact (by simpa only [pow_zero,mul_one] using h : C ≤ U).trans UleR
  have rowsCap (t : I) (tm : t ∈ T) : P.total t ≤ R^34 := by
    have dn : D ≤ R^16 := (by omega : D ≤ 2*D).trans deg
    calc
      _ ≤ C*D^2 := totalCoarse t tm
      _ ≤ R*(R^16)^2 := Nat.mul_le_mul CLe (Nat.pow_le_pow_left dn _)
      _ = R^33 := by rw [← pow_mul, mul_comm R (R^32), ← pow_succ R 32]
      _ ≤ _ := Nat.pow_le_pow_right Rpos (by decide)
  have shapesU (t : I) (tm : t ∈ T) :
      if (P.color t).isSome then P.cap t*U^2 ≤ (C+1)*D else P.cap t ≤ (D.log2+1)^logPower := by
    simpa only [U,weightedOptionRoot,← pow_mul] using shapes t tm
  have bands (t : I) (tm : t ∈ T) := weightedOptionThreshold_inputs Dpos (cap0 t tm) scaleLarge room
    (P.color t).isSome (shapesU t tm)
  have mean (t : I) (tm : t ∈ T) :
      48*(((P.cap t).log2 : ℚ)+1)*weightedMassAllowance rounds (fun _ => M) (fun _ => incr) 0 t ≤ threshold t :=
    (mul_le_mul_of_nonneg_left (weightedOption_max_mass (scale := scale) (C := C) mLarge t) (by positivity)).trans
      (bands t tm).2.2.1
  have init (t : I) (tm : t ∈ T) : A.weightedOptionMass (fun e => (coeff t e : ℚ)) ≤ M :=
    A.weightedOption_initial_mass_le (coeff t) Dpos initialRows
      ((Nat.mul_le_mul_right (U^40) (family.total t tm)).trans (totalU t tm))
  have gain (t : I) (tm : t ∈ T) := weightedOption_growth_budget P t Dpos scaleLarge mLarge room
    (weightedOption_deviation_le P t Dpos Rpos (totalCoarse t tm) (bands t tm).1 (cap0 t tm)
      (fun h => by simpa only [h,Bool.false_eq_true,if_false] using shapesU t tm))
  have expTest (t : I) (tm : t ∈ T) :
      Real.exp (-(threshold t : ℝ)/(8*(P.cap t : ℝ))) ≤ (3*(1/(R : ℚ)^power) : ℚ) := by
    have hp : (0 : ℝ) < (P.cap t : ℝ) := by exact_mod_cast cap0 t tm
    have h : (U : ℝ)*(P.cap t : ℝ) ≤ (threshold t : ℝ) := by exact_mod_cast (bands t tm).2.2.2
    have rate : (U : ℝ)/8 ≤ (threshold t : ℝ)/(8*(P.cap t : ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 8*(P.cap t : ℝ))).mpr
      exact (show ((U : ℝ)/8)*(8*(P.cap t : ℝ)) = (U : ℝ)*(P.cap t : ℝ) by ring).trans_le h
    have dec := Real.exp_le_exp.mpr (neg_le_neg rate)
    rw [← neg_div] at dec
    refine dec.trans ?_
    push_cast
    linarith only [expProp,Real.exp_nonneg (-((U : ℝ)/8))]
  have s0 : 0 < s := (by unfold optionSlackLower; positivity : 0 < optionSlackLower D).trans_le slack
  have incD : P.multiplicity ≤ (2*D)^incidencePower :=
    incidence.trans (Nat.pow_le_pow_left (by omega) _)
  have budget := weightedOption_local_budget (I := incidencePower) (rows := R^34)
    (by omega : 8 ≤ R) deg (by omega : q ≤ 2*D+1) incD le_rfl
  obtain ⟨choice,valid,chosen⟩ := family.exists_selection_with_thresholds A J
    (by omega : 0 < 2*D) Rlarge pow0 deg (by dsimp [weightedOptionAtomSize]; omega) headDeg dJ
    rowSizes expCore s0 s1 heads colors (narrowingSlackBudget mLarge slack) (narrowingFuel slack)
    (fun _ => M) (fun _ => incr) threshold cap0 rowsCap (fun _ _ => by dsimp [incr,weightedOptionMassIncrement,weightedOptionInitialMass]; positivity)
    init gain budget (weightedOption_atom_budget Dpos incidence) (fun t tm => (bands t tm).2.1) mean expTest
  refine ⟨choice,valid,?_⟩
  intro t tm
  have bound := weightedOption_threshold_score_le_root Dpos scaleLarge mLarge roomFull (P.color t).isSome
  exact_mod_cast (chosen t tm).trans bound

end

end WeakTotalColoring.OptionTable
