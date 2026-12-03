import WeakTotalColoringMathlib.VirtualObservedHeadRates

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)
  (c : Fin (D+1)) (root : Fin n) (outer : (w : Fin n) → RawDraw G bits M w)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "posterior" => afterColorObservation old bits nonempty timePositive c root outer
local notation "Carrier" => ColorCarrier old bits c root outer
local notation "carriers" => colorCarriers old bits c root outer
local notation "unconditioned" => unconditionedHeadRate old bits nonempty timePositive c root outer
local notation "conditioned" => conditionedHeadRate old bits nonempty timePositive c root outer
local notation "sites" => headRequestSites old bits c root outer
local notation "grid" => gridHeadRate old bits c root outer

def conditionedHeadApproval (a : Carrier) : ℝ :=
  ∏ w, (1-conditioned a w)

variable {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
  (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)

include ρ0 small marginal

theorem conditionedHeadRate_error (a : Carrier) (w : Fin n) :
    |conditioned a w-unconditioned a w| ≤
      (if w ∈ carriers then ρ else 0)+(if w ∈ sites a then 2*ρ^2 else 0) := by
  have r0 : 0 ≤ unconditioned a w := (mass_interval _ _).1
  have rUpper : unconditioned a w ≤ ρ :=
    (unconditionedHeadRate_le old bits nonempty timePositive c root outer a w).trans (marginal w)
  by_cases marked : w ∈ carriers
  · rw [conditionedHeadRate_eq_zero_of_carrier old bits nonempty timePositive c root outer a w marked,
      zero_sub,abs_neg,abs_of_nonneg r0,if_pos marked]
    exact rUpper.trans (le_add_of_nonneg_right (by split <;> positivity))
  · rw [if_neg marked,zero_add]
    by_cases support : w ∈ sites a
    · rw [if_pos support]
      by_cases near : G.Adj root w
      · rw [conditionedHeadRate,afterColorObservation_unmarked_mass old bits nonempty timePositive c root outer near marked _
          (fun draw hit => carrierHeadRequest_not_color old bits c root outer a w draw hit)]
        change |unconditioned a w/(1-colorMarkRate old bits c w)-unconditioned a w| ≤ _
        let p := colorMarkRate old bits c w
        have p0 : 0 ≤ p := by
          dsimp only [p]
          rw [← colorTime_mark_mass old bits nonempty timePositive c w]
          exact (mass_interval _ _).1
        have pUpper : p ≤ ρ := (colorMarkRate_le old bits c w).trans (marginal w)
        have den : 1/2 ≤ 1-p := by linarith only [small,pUpper]
        have denPos : 0 < 1-p := lt_of_lt_of_le (by norm_num) den
        change |unconditioned a w/(1-p)-unconditioned a w| ≤ _
        rw [show unconditioned a w/(1-p)-unconditioned a w = unconditioned a w*p/(1-p) by
          field_simp [denPos.ne']; ring,abs_of_nonneg (div_nonneg (mul_nonneg r0 p0) denPos.le)]
        apply (div_le_iff₀ denPos).mpr
        calc
          _ ≤ ρ*ρ := mul_le_mul rUpper pUpper p0 ρ0
          _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr den)]
      · rw [conditionedHeadRate,afterColorObservation_mass_outside old bits nonempty timePositive c root outer near]
        change |unconditioned a w-unconditioned a w| ≤ _
        simp [sq_nonneg]
    · rw [if_neg support,conditionedHeadRate_zero_outside old bits nonempty timePositive c root outer a w support,
        unconditionedHeadRate_eq]
      have base : grid a w = 0 := by simp [gridHeadRate,support]
      simp [base]

theorem conditionedHeadApproval_error_from_grid (a : Carrier) (degrees : ∀ w, G.degree w ≤ D) :
    |conditionedHeadApproval old bits nonempty timePositive c root outer a - ∏ w, (1-grid a w)| ≤
      ((carriers).card:ℝ)*ρ+2*(D:ℝ)*ρ^2+ρ := by
  let conditional := conditionedHeadApproval old bits nonempty timePositive c root outer a
  let original := ∏ w, (1-unconditioned a w)
  let ideal := ∏ w, (1-grid a w)
  have cond (w : Fin n) : 0 ≤ conditioned a w ∧ conditioned a w ≤ 1 := mass_interval _ _
  have reg (w : Fin n) : 0 ≤ unconditioned a w ∧ unconditioned a w ≤ 1 := mass_interval _ _
  have gridBounds (w : Fin n) : 0 ≤ grid a w ∧ grid a w ≤ 1 := ⟨
    gridHeadRate_nonneg old bits c root outer a w,
    ((gridHeadRate_le old bits timePositive c root outer a w).trans (marginal w)).trans (by linarith only [small])⟩
  have changed : |conditional-original| ≤ ((carriers).card:ℝ)*ρ+2*(D:ℝ)*ρ^2 := by
    unfold conditional conditionedHeadApproval original
    refine (prob_prod_abs_diff_le Finset.univ (fun w => 1-conditioned a w)
      (fun w => 1-unconditioned a w) (fun w _ => by have h := cond w; constructor <;> linarith)
        (fun w _ => by have h := reg w; constructor <;> linarith)).trans ?_
    have marksEq : (Finset.univ.filter (fun w => w ∈ carriers)) = carriers := by ext; simp
    have scopeEq : (Finset.univ.filter (fun w => w ∈ sites a)) = sites a := by ext; simp
    calc
      _ ≤ ∑ w : Fin n, ((if w ∈ carriers then ρ else 0)+(if w ∈ sites a then 2*ρ^2 else 0)) := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        rw [show (1-conditioned a w)-(1-unconditioned a w) = -(conditioned a w-unconditioned a w) by ring,abs_neg]
        exact conditionedHeadRate_error old bits nonempty timePositive c root outer ρ0 small marginal a w
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,marksEq,scopeEq]
        simp only [Finset.sum_const,nsmul_eq_mul]
        have card : ((sites a).card:ℝ) ≤ D := by exact_mod_cast headRequestSites_card_le old bits c root outer a degrees
        nlinarith only [mul_le_mul_of_nonneg_right card (show 0 ≤ 2*ρ^2 by positivity)]
  have self : |original-ideal| ≤ ρ := by
    unfold original ideal
    refine (prob_prod_abs_diff_le Finset.univ (fun w => 1-unconditioned a w)
      (fun w => 1-grid a w) (fun w _ => by have h := reg w; constructor <;> linarith)
        (fun w _ => by have h := gridBounds w; constructor <;> linarith)).trans ?_
    calc
      _ ≤ ∑ w : Fin n, if w = a.1 then ρ else 0 := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        rw [unconditionedHeadRate_eq]
        split
        · simp only [sub_zero,sub_sub_cancel,abs_of_nonneg (gridBounds w).1]
          exact (gridHeadRate_le old bits timePositive c root outer a w).trans (marginal w)
        · simp
      _ = _ := by simp [Finset.sum_ite_eq']
  exact (abs_sub_le conditional original ideal).trans (add_le_add changed self)

omit ρ0 small marginal in
include timePositive in
theorem gridHeadApproval_error (a : Carrier) (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (large : 8 ≤ D) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4) :
    |(∏ w, (1-grid a w))-Real.exp (-( (outer a.1).2.val : ℝ)/(M:ℝ))| ≤
      20*E/D + 66/(D:ℝ) + 8/(M:ℝ) := by
  let request (w : Fin n) : ℝ := if w ∈ sites a then 2 else 0
  let value := ((outer a.1).2.val:ℝ)/(2*(M:ℝ))
  let time (w : Fin n) := (earlierCount a.1 w (outer a.1).2 : ℝ)/(2*(M:ℝ))
  have d : (8:ℝ) ≤ D := by exact_mod_cast large
  have m : 0 < (M:ℝ) := by exact_mod_cast timePositive
  have twoM : 0 < 2*(M:ℝ) := by positivity
  have baseLe : ((outer a.1).2.val:ℝ) ≤ M := by exact_mod_cast (outer a.1).2.isLt.le
  have value1 : value ≤ 1 := (div_le_one twoM).mpr (by linarith only [baseLe,m])
  have timeSplit (w : Fin n) :
      ((outer a.1).2.val:ℝ) ≤ (earlierCount a.1 w (outer a.1).2:ℝ) ∧
      (earlierCount a.1 w (outer a.1).2:ℝ) ≤ ((outer a.1).2.val:ℝ)+1 := by
    unfold earlierCount
    push_cast
    split <;> constructor <;> linarith
  have timeLower (w : Fin n) : value ≤ time w := div_le_div_of_nonneg_right (timeSplit w).1 twoM.le
  have timeUpper (w : Fin n) : time w ≤ 1 := by
    apply (div_le_one twoM).mpr
    have earlier : (earlierCount a.1 w (outer a.1).2:ℝ) ≤ M := by
      exact_mod_cast earlierCount_le (x := a.1) (w := w) (outer a.1).2
    linarith only [earlier,m]
  have timeError (w : Fin n) : time w-value ≤ 1/(M:ℝ) := by
    unfold time value
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right (by linarith only [(timeSplit w).2]) twoM.le).trans
      (div_le_div_of_nonneg_left zero_le_one m (by linarith only [m]))
  have requestSum : (∑ w, request w) = 2*((sites a).card:ℝ) := by
    unfold request
    rw [← Finset.sum_filter]
    have e : (Finset.univ.filter (fun w => w ∈ sites a)) = sites a := by ext; simp
    rw [e]
    simp [mul_comm]
  have total : (∑ w, request w) ≤ 2*(D:ℝ) := by
    rw [requestSum]
    have card : ((sites a).card:ℝ) ≤ D := by exact_mod_cast headRequestSites_card_le old bits c root outer a (fun w => (regular w).le)
    linarith only [card]
  have totalError : |(∑ w, request w)-(D:ℝ)| ≤ 2*E+1 := by
    rw [requestSum,headRequestSites_card,
      show 2*((crossingHeads G bits (drawnHead bits a.1 (outer a.1))).length:ℝ)-(D:ℝ) =
        2*(((crossingHeads G bits (drawnHead bits a.1 (outer a.1))).length:ℝ)-(D:ℝ)/2) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [balance.crossing (drawnHead bits a.1 (outer a.1))]
  have rates (w : Fin n) : grid a w = request w / ((crossingHeads G bits w).length:ℝ) * time w := by
    unfold gridHeadRate request time
    split <;> ring
  have h := finite_blocker_product_error Finset.univ request (fun w => ((crossingHeads G bits w).length:ℝ)) time d m e0 slack
    (by unfold value; positivity : 0 ≤ value) value1
    (fun i _ => by unfold request; split <;> norm_num) (fun i _ => by unfold request; split <;> norm_num)
    (fun w _ => balance.crossing w) (fun w _ => timeLower w) (fun w _ => timeUpper w)
    (fun w _ => timeError w) total totalError
  have expEq : -(2*value) = -((outer a.1).2.val:ℝ)/(M:ℝ) := by
    unfold value
    ring
  simpa only [rates,expEq] using h

end
end WeakTotalColoring.VirtualColoring
