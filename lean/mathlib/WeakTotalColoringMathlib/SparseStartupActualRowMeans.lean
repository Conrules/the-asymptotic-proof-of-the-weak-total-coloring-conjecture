import WeakTotalColoringMathlib.SparseStartupRowTails
import WeakTotalColoringMathlib.SparseNeutralEmptyHead
import WeakTotalColoringMathlib.VirtualRetainedSourceLower

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
variable (timePositive : 0 < M) (priorityPositive : 0 < P)
variable (extra : (i : Fin n) → FiniteProbability (Fin (D+1) → Bool))
variable (target : Rat) (target0 : 0 ≤ target)

set_option hygiene false in
local notation "Q" => (independentTrials
  (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).toReal
set_option hygiene false in
local notation "rawLaw" => proposalLaw bits nonempty timePositive

private theorem mul_error_le {a b x y δ η : ℝ} (a0 : 0 ≤ x) (a1 : x ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (first : |a-x| ≤ δ) (second : |b-y| ≤ η) :
    |a*b-x*y| ≤ δ+η := by
  rw [show a*b-x*y = (a-x)*b+x*(b-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg b0,abs_of_nonneg a0]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left b1 (abs_nonneg (a-x))).trans_eq (mul_one _)
      |>.trans first)
    ((mul_le_mul_of_nonneg_right a1 (abs_nonneg (b-y))).trans_eq (one_mul _)
      |>.trans second)

theorem ordinaryOptions_startup_mean_lower (x : Fin n) (regular : G.Regular D)
    {ρ p F δQuiet δEmpty : ℝ} (rho0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ i, 1/((crossingHeads G bits i).length : ℝ) ≤ ρ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (quiet : ∀ c, |(rawLaw).mass (neighborColorQuiet old bits x c)-p| ≤ δQuiet)
    (empty : ∀ y, |(rawLaw).mass (fun raw => ¬ headUsed old bits raw y)-F| ≤ δEmpty) :
    ((crossingOptionSites old bits x).card : ℝ)*
        (F*p-(δQuiet+δEmpty+ρ+(D : ℝ)*ρ*quietCouplingError D ρ)) ≤
      (Q).expectation (fun ω => ((ordinaryOptions old R bits owner ω x).card : ℝ)) := by
  rw [ordinaryOptions_expectation_eq old R bits owner]
  calc
    _ = ∑ _e ∈ crossingOptionSites old bits x,
        (F*p-(δQuiet+δEmpty+ρ+(D : ℝ)*ρ*quietCouplingError D ρ)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      let Quiet := neighborColorQuiet (M := M) old bits x e.1
      let Empty := fun raw : (i : Fin n) → RawDraw G bits M i => ¬ headUsed old bits raw e.2
      have lift := startupTrials_mass_raw_event_eq_proposalLaw old R missing bits nonempty timePositive
        priorityPositive extra target target0 (fun raw => Empty raw ∧ Quiet raw)
      change (Q).mass (fun ω => headEmpty old bits e.2 ω ∧ colorQuiet old bits x e.1 ω) = _ at lift
      rw [lift]
      have covariance := colorQuiet_emptyHead_joint_error old bits nonempty timePositive
        (fun y => (regular y).le) rho0 small marginal x e.2 e.1
      rw [jointError_comm] at covariance
      change |(rawLaw).mass (fun raw => Empty raw ∧ Quiet raw) -
        (rawLaw).mass Empty * (rawLaw).mass Quiet| ≤ _ at covariance
      have product := mul_error_le p0 p1 ((rawLaw).mass_nonneg Empty) ((rawLaw).mass_le_one Empty)
        (quiet e.1) (empty e.2)
      have lower := (abs_le.mp covariance).1
      have productLower := (abs_le.mp product).1
      linarith only [lower,productLower,
        mul_comm ((rawLaw).mass Empty) ((rawLaw).mass Quiet),mul_comm p F]

private theorem neutralUsed_mass_eq_of_eligible (u : Fin n)
    (calibrate : target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive u) :
    (Q).mass (neutralUsed old R missing bits u) = (target : ℝ) := by
  unfold neutralUsed
  rw [mass_toReal,assignedNeutral_mass_eq old R missing bits nonempty timePositive priorityPositive extra
    target target0 u calibrate]

private theorem neutralUsed_false_of_ineligible (u : Fin n)
    (notEligible : ¬(u ∈ R.sparse ∧ R.heavyBlocks u = ∅)) (ω : OptionSample G bits D M P) :
    ¬neutralUsed old R missing bits u ω := by
  intro h
  have selected := (assignedNeutral_eq_true old R missing bits u ω).mp h
  exact notEligible ⟨selected.1.1,selected.1.2.1⟩

theorem ordinaryNeutralCharge_startup_mean_upper (x : Fin n) (regular : G.Regular D)
    {ρ F δEmpty : ℝ} (rho0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2) (F0 : 0 ≤ F) (δ0 : 0 ≤ δEmpty)
    (marginal : ∀ i, 1/((crossingHeads G bits i).length : ℝ) ≤ ρ)
    (empty : ∀ y, |(rawLaw).mass (fun raw => ¬ headUsed old bits raw y)-F| ≤ δEmpty)
    (calibrates : ∀ u ∈ R.sparse, R.heavyBlocks u = ∅ →
      target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive u) :
    (Q).expectation (fun ω => (ordinaryNeutralCharge old R missing bits x ω : ℝ)) ≤
      ((neutralOptionSites old missing bits x).card : ℝ)*
        ((target : ℝ)*F+((target : ℝ)*δEmpty+2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ)) := by
  rw [ordinaryNeutralCharge_expectation_eq old R missing bits]
  have tau0 : 0 ≤ (target : ℝ) := by exact_mod_cast target0
  have each (e : Fin n × Fin n) : (Q).mass (fun ω => neutralUsed old R missing bits e.1 ω ∧
      headEmpty old bits e.2 ω) ≤
      (target : ℝ)*F+((target : ℝ)*δEmpty+2*ρ+(D : ℝ)*ρ*failureQuietCouplingError D ρ) := by
    by_cases eligible : e.1 ∈ R.sparse ∧ R.heavyBlocks e.1 = ∅
    · have coupled := assignedNeutral_emptyHead_joint_error old R missing bits nonempty timePositive priorityPositive
        extra target target0 eligible.1 eligible.2 e.2 (calibrates e.1 eligible.1 eligible.2)
        (fun y => (regular y).le) rho0 small marginal
      change |(Q).mass (fun ω => neutralUsed old R missing bits e.1 ω ∧ headEmpty old bits e.2 ω) -
        (target : ℝ)*(rawLaw).mass (fun raw => ¬ headUsed old bits raw e.2)| ≤ _ at coupled
      have comp := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (abs_le.mp (empty e.2)).2) tau0
      rw [mul_add] at comp
      linarith only [(abs_le.mp coupled).2,comp]
    · have eventEq : (fun ω : OptionSample G bits D M P => neutralUsed old R missing bits e.1 ω ∧
          headEmpty old bits e.2 ω) = fun _ => False := by
        funext ω
        exact propext ⟨fun hit => neutralUsed_false_of_ineligible old R missing bits e.1 eligible ω hit.1,False.elim⟩
      rw [eventEq]
      dsimp only [RealFiniteProbability.mass]
      simp only [if_false,RealFiniteProbability.expectation_const]
      unfold failureQuietCouplingError quietCouplingError
      positivity
  exact (Finset.sum_le_sum (s := neutralOptionSites old missing bits x) fun e _ => each e).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

theorem extraNeutralBeforeCoins_startup_mean_upper (x : Fin n) (regular : G.Regular D)
    (calibrates : ∀ u ∈ R.sparse, R.heavyBlocks u = ∅ →
      target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive u) :
    (Q).expectation (fun ω => ((extraNeutralBeforeCoins old R missing bits x ω).card : ℝ)) ≤
      (D : ℝ)*(target : ℝ) := by
  unfold extraNeutralBeforeCoins
  rw [expectation_filter_card Q (neighbors G x) (fun u ω => neutralUsed old R missing bits u ω) _]
  have each (u : Fin n) : (Q).mass (neutralUsed old R missing bits u) ≤ (target : ℝ) := by
    by_cases eligible : u ∈ R.sparse ∧ R.heavyBlocks u = ∅
    · exact (neutralUsed_mass_eq_of_eligible old R missing bits nonempty timePositive priorityPositive
        extra target target0 u (calibrates u eligible.1 eligible.2)).le
    · have eventEq : neutralUsed (M := M) (P := P) old R missing bits u = fun _ => False := by
        funext ω
        exact propext ⟨neutralUsed_false_of_ineligible old R missing bits u eligible ω,False.elim⟩
      rw [eventEq]
      dsimp only [RealFiniteProbability.mass]
      simp only [if_false,RealFiniteProbability.expectation_const]
      exact_mod_cast target0
  refine (Finset.sum_le_sum fun e _ => each e).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,neighbors_card,regular]

theorem extraBeforeCoins_expectation_eq (x : Fin n) :
    (Q).expectation (fun ω => ((extraBeforeCoins old bits owner x ω).card : ℝ)) =
      ∑ e ∈ extraOptionSites old bits owner x, (rawLaw).mass (extraRawTest old bits owner x e) := by
  unfold extraBeforeCoins
  rw [expectation_filter_card Q (extraOptionSites old bits owner x)
    (fun e ω => WithinBlockRequest old bits owner ω e.2 ∧ colorQuiet old bits x e.1 ω) _]
  apply Finset.sum_congr rfl
  intro e _
  exact startupTrials_mass_raw_event_eq_proposalLaw old R missing bits nonempty timePositive priorityPositive
    extra target target0 (extraRawTest old bits owner x e)

end
end WeakTotalColoring.SparseStartup
