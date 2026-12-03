import WeakTotalColoringMathlib.SparseStartupNeutralInfluence
import WeakTotalColoringMathlib.VirtualExposurePlan
import WeakTotalColoringMathlib.VirtualExposureBudget
import WeakTotalColoringMathlib.FiniteLipschitzExtension

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open AdaptiveExposure FiniteProbability VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (x : Fin n)

set_option hygiene false in
local notation "takeRaw" => rowExposureRaw (G := G) (D := D) (M := M) (P := P) bits
set_option hygiene false in
local notation "design" => rowExposureDesign (G := G) missing bits x

inductive RowStatistic where
  | ordinary
  | extraBeforeCoins
  | ordinaryNeutralCharge
  | extraNeutralBeforeCoins

def rowStatistic (s : RowStatistic) (ω : OptionSample G bits D M P) : Rat :=
  match s with
  | .ordinary => (ordinaryOptions old R bits owner ω x).card
  | .extraBeforeCoins => (extraBeforeCoins old bits owner x ω).card
  | .ordinaryNeutralCharge => ordinaryNeutralCharge old R missing bits x ω
  | .extraNeutralBeforeCoins => (extraNeutralBeforeCoins old R missing bits x ω).card

theorem rowStatistic_read (s : RowStatistic) (a b : OptionSample G bits D M P)
    (first : (design).PrimaryAgreement old bits takeRaw a b)
    (second : (design).SecondaryAgreement old bits takeRaw a b) :
    rowStatistic old R missing bits owner x s b = rowStatistic old R missing bits owner x s a := by
  cases s
  · simp only [rowStatistic,rowExposure_ordinary old R missing bits owner x a b first second]
  · simp only [rowStatistic,rowExposure_extra old missing bits owner x a b first second]
  · simp only [rowStatistic,rowExposure_ordinaryNeutral old R missing bits x a b first second]
  · simp only [rowStatistic,rowExposure_extraNeutral old R missing bits x a b first second]

theorem rowStatistic_abs_le (s : RowStatistic) (ω : OptionSample G bits D M P) (regular : G.Regular D) :
    |rowStatistic old R missing bits owner x s ω| ≤ (D : Rat) := by
  have cells := crossingOptionSites_card old bits x
  have rowSize : (crossingOptionSites old bits x).card ≤ D :=
    cells.trans_le (List.filter_sublist.length_le.trans (regular x).le)
  have neutralSites : (neutralOptionSites old missing bits x).card ≤ D := by
    rw [neutralOptionSites_card]
    exact List.filter_sublist.length_le.trans (regular x).le
  cases s with
  | ordinary =>
    have includeSites : ordinaryOptions old R bits owner ω x ⊆ crossingOptionSites old bits x := by
      intro e he
      obtain ⟨cell,cut,_,_⟩ := (ordinaryOptions_mem old R bits owner ω x e).mp he
      exact (mem_crossingOptionSites old bits x e).mpr ⟨cell,cut⟩
    rw [rowStatistic,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_le_card includeSites).trans rowSize
  | extraBeforeCoins =>
    rw [rowStatistic,abs_of_nonneg (Nat.cast_nonneg _)]
    have leSites : (extraBeforeCoins old bits owner x ω).card ≤ (crossingOptionSites old bits x).card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    exact_mod_cast leSites.trans rowSize
  | ordinaryNeutralCharge =>
    rw [rowStatistic,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans neutralSites
  | extraNeutralBeforeCoins =>
    rw [rowStatistic,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans ((neighbors_card G x).trans_le (regular x).le)

def rowCapGood (H J : Nat) (ω : OptionSample G bits D M P) : Prop :=
  ((design).candidates old bits takeRaw ω).card ≤ H ∧
    ∀ k, (keyCandidates old bits takeRaw ((design).candidates old bits takeRaw ω) ω k).card ≤ J

def rowLipschitzConstant (K J : Nat) : Nat := (9+6*K)*(1+8*J)+K

private theorem changed_card_eq_hamming (a b : OptionSample G bits D M P) :
    ((changedCoordinates a b).card : Rat) = hammingDistance a b := by
  rw [hammingDistance,changedCoordinates]
  calc
    _ = ∑ i : Fin n, if a i ≠ b i then (1 : Rat) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : a i = b i <;> simp [h]

theorem rowStatistic_lipschitz (s : RowStatistic) {K H J : Nat}
    (missingCap : ∀ y c, ((neighbors G y).filter (fun u => missing u = c)).card ≤ K)
    (a b : OptionSample G bits D M P)
    (capA : rowCapGood old missing bits x H J a) (capB : rowCapGood old missing bits x H J b) :
    |rowStatistic old R missing bits owner x s a - rowStatistic old R missing bits owner x s b| ≤
      (rowLipschitzConstant K J : Rat)*hammingDistance a b := by
  let ca := (design).candidates old bits takeRaw a
  let cb := (design).candidates old bits takeRaw b
  let keys := affectedKeys old bits takeRaw ca cb a b
  let dirty := affectedCandidates old bits takeRaw ca cb a b
  let gap := (changedCoordinates a b).card
  have dirtyCap : dirty.card ≤ (1+8*J)*gap :=
    affectedCandidates_card_le old bits takeRaw ca cb a b J capA.2 capB.2
  have keyCap : keys.card ≤ 4*dirty.card :=
    affectedKeys_card_le old bits takeRaw ca cb a b
  have neutralCap := affectedNeutralRoots_card_le old missing bits x a b K missingCap
  change _ ≤ (1+2*K)*dirty.card + K*gap at neutralCap
  have original : 2*keys.card ≤ rowLipschitzConstant K J*gap := by
    calc
      _ ≤ 2*(4*dirty.card) := Nat.mul_le_mul_left _ keyCap
      _ = 8*dirty.card := by ring
      _ ≤ 8*((1+8*J)*gap) := Nat.mul_le_mul_left 8 dirtyCap
      _ = (8*(1+8*J))*gap := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold rowLipschitzConstant; nlinarith)
  have neutral : (affectedNeutralRoots old missing bits x a b).card + keys.card*K ≤
      rowLipschitzConstant K J*gap := by
    have keyK := Nat.mul_le_mul_right K keyCap
    calc
      _ ≤ ((1+2*K)*dirty.card+K*gap)+(4*dirty.card)*K := Nat.add_le_add neutralCap keyK
      _ = (1+6*K)*dirty.card+K*gap := by ring
      _ ≤ (1+6*K)*((1+8*J)*gap)+K*gap := Nat.add_le_add (Nat.mul_le_mul_left _ dirtyCap) le_rfl
      _ = ((1+6*K)*(1+8*J)+K)*gap := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold rowLipschitzConstant; nlinarith)
  have ordinaryRat : ((2*keys.card : Nat) : Rat) ≤ (rowLipschitzConstant K J : Rat)*hammingDistance a b := by
    rw [← changed_card_eq_hamming bits a b]
    exact_mod_cast original
  have neutralRat :
      (((affectedNeutralRoots old missing bits x a b).card + keys.card*K : Nat) : Rat) ≤
        (rowLipschitzConstant K J : Rat)*hammingDistance a b := by
    rw [← changed_card_eq_hamming bits a b]
    exact_mod_cast neutral
  cases s
  · exact (ordinaryOptions_affected_bound old R missing bits owner x a b).trans ordinaryRat
  · exact (extraBeforeCoins_affected_bound old missing bits owner x a b).trans ordinaryRat
  · exact (ordinaryNeutralCharge_affected_bound old R missing bits x a b K (missingCap x)).trans neutralRat
  · exact (extraNeutralBeforeCoins_affected_bound old R missing bits x a b).trans
      ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans neutralRat)

variable (trials : Trials (fun u => StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) u))

set_option maxHeartbeats 1000000 in
/-- One row uses the exact adaptive plan and the finite concentration
bound. The cap event concerns observed candidates and their color and
head multiplicities. No neighborhood-size variance bound is used. -/
theorem rowStatistic_abs_tail (regular : G.Regular D) {K H J : Nat}
    (missingCap : ∀ y c, ((neighbors G y).filter (fun u => missing u = c)).card ≤ K)
    {ρ : Rat} (rho0 : 0 ≤ ρ)
    (headMarginal : ∀ i y, (trials i).mass (headQuery bits takeRaw y i) ≤ ρ)
    (colorMarginal : ∀ i c, (trials i).mass (fun a => decide (drawnColor old bits i (takeRaw i a) = c)) ≤ ρ)
    (s : RowStatistic) (budget z t : ℝ) (budget0 : 0 < budget) (z0 : 0 < z) (t0 : 0 < t)
    (budgetBound : (8 : ℝ)*((((K+1 : Nat) : ℝ)*(D : ℝ))+((2*D : Nat) : ℝ)*((D : ℝ)*(ρ : ℝ)) +
      (H : ℝ)*(2*(D : ℝ)*(ρ : ℝ))) ≤ budget) :
    let Q := independentTrials trials
    let θ := Q.toReal.mass (fun ω => ¬ rowCapGood old missing bits x H J ω)
    let L : ℝ := rowLipschitzConstant K J
    Q.toReal.mass (fun ω =>
      z + 2*(D : ℝ)*(θ+t) ≤
        |(rowStatistic old R missing bits owner x s ω : ℝ) - (Q.expectation (rowStatistic old R missing bits owner x s) : ℝ)|) ≤
      2*Real.exp (-(z^2)/(2*(L^2*budget+L*z)))+θ/t+θ := by
  let Q := independentTrials trials
  let A := (design).plan old bits takeRaw trials
  let X : OptionSample G bits D M P → Rat := rowStatistic old R missing bits owner x s
  let good (ω : OptionSample G bits D M P) := rowCapGood old missing bits x H J ω ∧
    ∃ w : Rat, (ω,w) ∈ Q.support ∧ 0 < w
  have law : A.law = Q := (design).plan_law old bits takeRaw trials
  have hX : A.law.AlmostSure (fun ω => |X ω| ≤ (D : Rat)) :=
    fun row _ _ => rowStatistic_abs_le old R missing bits owner x s row.1 regular
  have coefficient : (0 : Rat) < (rowLipschitzConstant K J : Rat) := by
    exact_mod_cast (show 0 < rowLipschitzConstant K J by unfold rowLipschitzConstant; positivity)
  have determines (a : OptionSample G bits D M P) (ha : good a) (b : OptionSample G bits D M P) (_ : good b)
      (passes : transcriptEvent (A.terminalTranscript a) b = true) : X b = X a := by
    obtain ⟨w,supported,positive⟩ := ha.2
    rw [(design).plan_terminal old bits takeRaw trials a supported positive] at passes
    obtain ⟨first,second⟩ := (design).history_reads old bits takeRaw trials a b passes
    exact rowStatistic_read old R missing bits owner x s a b first second
  have primary := (design).primary_mass_sum_le old bits takeRaw trials
    (fun u => (regular u).le) rho0 headMarginal colorMarginal
  have firstCost : (∑ i, (trials i).mass ((design).primaryTest old bits takeRaw i)) ≤
      (((K+1)*D : Nat) : Rat)+((2*D : Nat) : Rat)*((D : Rat)*ρ) := by
    have direct := rowExposure_direct_card_le missing bits x regular (fun u => missingCap u (missing u))
    have heads := rowExposure_heads_card_le missing bits x regular
    have colors := rowExposure_colors_card_le missing bits x regular
    refine primary.trans (add_le_add (Nat.cast_le.mpr direct)
      (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) rho0)))
    exact_mod_cast (Nat.add_le_add heads colors).trans (by omega)
  have hitBudget : A.law.toReal.AlmostSure (fun ω => good ω → (A.hitBudget ω : ℝ) ≤ budget) := by
    rw [law,almostSure_toReal]
    intro row supported positive cap
    have planBound := (design).plan_hitBudget old bits takeRaw trials row.1 supported positive
    have secondBase := competition_mass_sum_le old bits takeRaw trials
      (fun u => (regular u).le) rho0 headMarginal colorMarginal ((design).candidates old bits takeRaw row.1) row.1
    have second : (∑ i, (trials i).mass ((design).secondTest old bits takeRaw row.1 i)) ≤
        (H : Rat)*(2*(D : Rat)*ρ) := secondBase.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap.1.1) (by positivity))
    have total := planBound.trans (add_le_add
      (mul_le_mul_of_nonneg_left firstCost (by norm_num)) (mul_le_mul_of_nonneg_left second (by norm_num)))
    have totalReal : (A.hitBudget row.1 : ℝ) ≤
        8*((((K+1 : Nat) : ℝ)*(D : ℝ))+((2*D : Nat) : ℝ)*((D : ℝ)*(ρ : ℝ))+
          (H : ℝ)*(2*(D : ℝ)*(ρ : ℝ))) := by
      have h := (Rat.cast_le (K := ℝ)).mpr total
      push_cast at h ⊢
      change (A.hitBudget row.1 : ℝ) ≤ _ at h
      linarith only [h]
    exact totalReal.trans budgetBound
  have tail := A.statistic_abs_tail X good (D : Rat) (rowLipschitzConstant K J : Rat) (by positivity)
    coefficient hX (fun a ha b hb => rowStatistic_lipschitz old R missing bits owner x s missingCap a b ha.1 hb.1)
    determines budget z t budget0 z0 t0 hitBudget
  have badEq : A.law.toReal.mass (fun ω => ¬good ω) =
      Q.toReal.mass (fun ω => ¬ rowCapGood old missing bits x H J ω) := by
    rw [law]
    unfold RealFiniteProbability.mass
    apply Q.toReal.expectation_congr_of_almostSure
    rw [almostSure_toReal]
    intro row supported positive
    have member : ∃ w : Rat, (row.1,w) ∈ Q.support ∧ 0 < w := ⟨row.2,supported,positive⟩
    simp [good,member]
  dsimp only at tail ⊢
  rw [badEq,law] at tail
  simpa only [X,Rat.cast_natCast] using tail

end
end WeakTotalColoring.SparseStartup
