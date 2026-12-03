import WeakTotalColoringMathlib.VirtualHeadApproval
import WeakTotalColoringMathlib.VirtualAuxiliaryLaw

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ w, 0 < (crossingHeads G bits w).length) (timePositive : 0 < M)
  (c : Fin (D+1)) (root : Fin n) (outer : (w : Fin n) → RawDraw G bits M w)

local notation "Carrier" => ColorCarrier old bits c root outer
local notation "profile" => observedRequestLaw old bits nonempty timePositive c root outer
local notation "approve" => conditionedHeadApproval old bits nonempty timePositive c root outer

def observedColorRecordLaw (w : Fin n) : RealFiniteProbability (Option (Fin M)) :=
  (profile w).map Prod.fst

def requestColumnLaw (a : Carrier) : RealFiniteProbability (Fin n → Bool) :=
  finiteTrials (fun w => requestCoin (profile w) a)

def realizedHeadApproval (a : Carrier) : RealFiniteProbability Bool :=
  (requestColumnLaw old bits nonempty timePositive c root outer a).map (fun z => decide (∀ w, z w = false))

theorem realizedHeadApproval_mass_true (a : Carrier) :
    (realizedHeadApproval old bits nonempty timePositive c root outer a).mass (fun b => b = true) = approve a := by
  unfold realizedHeadApproval requestColumnLaw conditionedHeadApproval
  rw [mass_map]
  simp only [decide_eq_true_eq]
  rw [mass_finiteTrials_all (fun w => requestCoin (profile w) a) (fun _ b => b = false)]
  apply Finset.prod_congr rfl
  intro w _
  rw [conditionedHeadRate_eq_profile]
  simp [requestCoin,RealFiniteProbability.mass,RealFiniteProbability.bernoulli,
    RealFiniteProbability.expectation,RealFiniteProbability.weightedSum]

theorem independentProfile_mass_as_approvals
    (event : (Fin n → Option (Fin M)) → (Carrier → Bool) → Prop) :
    (independentTrials (fun w => independentMarkedRequests (profile w))).mass
      (fun z => event (fun w => (z w).1) (fun a => decide (∀ w, (z w).2 a = false))) =
        (independentPair (finiteTrials (observedColorRecordLaw old bits nonempty timePositive c root outer))
          (finiteTrials (realizedHeadApproval old bits nonempty timePositive c root outer))).mass
            (fun z => event z.1 z.2) := by
  let records := observedColorRecordLaw old bits nonempty timePositive c root outer
  let rows := fun w : Fin n => finiteTrials (requestCoin (profile w))
  let cols := requestColumnLaw old bits nonempty timePositive c root outer
  let approved := realizedHeadApproval old bits nonempty timePositive c root outer
  let test (z : Fin n → Option (Fin M) × (Carrier → Bool)) :=
    event (fun w => (z w).1) (fun a => decide (∀ w, (z w).2 a = false))
  change (independentTrials (fun w => independentMarkedRequests (profile w))).mass test =
    (independentPair (finiteTrials records) (finiteTrials approved)).mass (fun z => event z.1 z.2)
  rw [← mass_finiteTrials_eq_independentTrials _ test]
  change (finiteTrials (fun w => independentPair (records w) (rows w))).mass test = _
  rw [mass_finiteTrials_pairs records rows test,mass_independentPair_bind,mass_independentPair_bind]
  apply congrArg (finiteTrials records).expectation
  funext record
  have changed := mass_finiteTrials_transpose (fun w a => requestCoin (profile w) a)
    (fun matrix => event record (fun a => decide (∀ w, matrix a w = false)))
  change (finiteTrials rows).mass (fun matrix => event record (fun a => decide (∀ w, matrix w a = false))) =
    (finiteTrials approved).mass (event record)
  rw [changed]
  exact mass_finiteTrials_map_each cols (fun _ z => decide (∀ w, z w = false)) (event record)

theorem realizedHeadApproval_mass_error (a : Carrier) (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (large : 8 ≤ D) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ) (event : Bool → Prop) :
    |(realizedHeadApproval old bits nonempty timePositive c root outer a).mass event -
      (VirtualAuxiliary.approvalLaw (outer a.1).2).mass event| ≤
      ((colorCarriers old bits c root outer).card:ℝ)*ρ+2*(D:ℝ)*ρ^2+ρ+
        (20*E/D+66/(D:ℝ)+8/(M:ℝ)) := by
  rw [mass_bool_eq_bernoulli (realizedHeadApproval old bits nonempty timePositive c root outer a) event]
  unfold VirtualAuxiliary.approvalLaw
  refine (bernoulli_mass_abs_sub_le _ _ _ _ event).trans ?_
  rw [realizedHeadApproval_mass_true]
  let mid := ∏ w, (1-gridHeadRate old bits c root outer a w)
  have first := conditionedHeadApproval_error_from_grid old bits nonempty timePositive c root outer ρ0 small marginal a
    (fun w => (regular w).le)
  have second := gridHeadApproval_error old bits timePositive c root outer a regular balance large e0 slack
  exact (abs_sub_le _ mid _).trans (add_le_add first second)

end
end WeakTotalColoring.VirtualColoring
