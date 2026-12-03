import WeakTotalColoringMathlib.OptionConditioning

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

abbrev CoupledOffers := ∀ x : Fin n, Option (Fin (A.row x).length) × Option (Fin (A.row x).length)

def originalOffers (ω : A.CoupledOffers) : A.Outcome := fun x => (ω x).1

def conditionedOffers (ω : A.CoupledOffers) : A.Outcome := fun x => (ω x).2

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id)
variable (positive : ∀ x, 0 < (A.rowTrials p p0 p1 x).mass (A.offerTest J e x))

/-- Couple the original law and the law after demanding isolation of
one specified proposal, independently by source. -/
def offerCouplingTrials (x : Fin n) :
    FiniteProbability (Option (Fin (A.row x).length) × Option (Fin (A.row x).length)) :=
  resampleIfRejected (A.rowTrials p p0 p1 x) (A.offerTest J e x) (positive x)

def offerCoupling : FiniteProbability A.CoupledOffers :=
  independentTrials (A.offerCouplingTrials J p0 p1 e positive)

theorem offerCoupling_first (f : A.Outcome → ℚ) :
    (A.offerCoupling J p0 p1 e positive).expectation (fun x => f (A.originalOffers x)) =
      (A.proposalLaw p p0 p1).expectation f := by
  change (independentTrials (A.offerCouplingTrials J p0 p1 e positive)).expectation
    (fun x => f (fun i => Prod.fst (x i))) = (independentTrials (A.rowTrials p p0 p1)).expectation f
  rw [expectation_independentTrials_map]
  apply expectation_independentTrials_congr
  intro x g
  rw [expectation_map]
  exact resample_first _ _ _ g

theorem offerCoupling_second (f : A.Outcome → ℚ) :
    (A.offerCoupling J p0 p1 e positive).expectation (fun x => f (A.conditionedOffers x)) =
      (independentTrials (fun x => (A.rowTrials p p0 p1 x).condition (A.offerTest J e x)
        (positive x))).expectation f := by
  change (independentTrials (A.offerCouplingTrials J p0 p1 e positive)).expectation
    (fun x => f (fun i => Prod.snd (x i))) = _
  rw [expectation_independentTrials_map]
  apply expectation_independentTrials_congr
  intro x g
  rw [expectation_map]
  exact resample_second _ _ _ g

theorem offerCoupling_almostSure :
    (A.offerCoupling J p0 p1 e positive).AlmostSure (fun ω =>
      ∀ x, A.offerTest J e x (ω x).2 = true ∧
        (A.offerTest J e x (ω x).1 = true → (ω x).2 = (ω x).1)) :=
  almostSure_independentTrials _ _ fun x => resample_almostSure _ _ (positive x)

private def hits (g : A.Id) (offer : Option (Fin (A.row g.1).length)) : Bool :=
  decide (offer = some g.2)

theorem conditioned_proposal_mass_le (g : A.Id) :
    ((A.rowTrials p p0 p1 g.1).condition (A.offerTest J e g.1) (positive g.1)).mass (A.hits g) ≤
      (p * A.weight g) / (A.rowTrials p p0 p1 g.1).mass (A.offerTest J e g.1) := by
  rw [mass_condition]
  apply div_le_div_of_nonneg_right _ (positive g.1).le
  calc
    _ ≤ (A.rowTrials p p0 p1 g.1).mass (A.hits g) := by
      apply mass_mono
      intro x h
      exact (Bool.and_eq_true_iff.mp h).2
    _ = _ := by
      change (rowProposal (A.row g.1).length p p0 p1).mass (fun z => decide (z = some g.2)) = _
      rw [rowProposal_mass]
      unfold weight
      ring

/-- A newly appearing proposal at a source away from the forced source
costs a resampling and a hit in the conditioned row. -/
theorem offerCoupling_added_le (g : A.Id) (different : A.source g ≠ A.source e) :
    (A.offerCoupling J p0 p1 e positive).mass (fun ω =>
      !(A.proposed g (A.originalOffers ω)) && A.proposed g (A.conditionedOffers ω)) ≤
        (2 * p / ((A.row g.1).length : ℚ)) *
          ((p * A.weight g) / (A.rowTrials p p0 p1 g.1).mass (A.offerTest J e g.1)) := by
  let T := A.offerCouplingTrials J p0 p1 e positive
  let P := A.rowTrials p p0 p1 g.1
  let test := A.offerTest J e g.1
  let hit := A.hits g
  change (independentTrials T).mass (fun ω => !hit (ω g.1).1 && hit (ω g.1).2) ≤ _
  rw [mass_coordinate T g.1 (fun z => !hit z.1 && hit z.2)]
  have base := resample_insertion_le P test hit (positive g.1)
  refine base.trans (mul_le_mul (A.offerTest_reject_mass_le J p0 p1 e g.1 different)
    (A.conditioned_proposal_mass_le J p0 p1 e positive g) ((P.condition test (positive g.1)).mass_nonneg hit) ?_)
  positivity

/-- At a source other than the forced one, a proposal which does not
compete with the forced option is preserved whenever it appears. -/
theorem offerCoupling_removed_of_compatible (g : A.Id) (different : A.source g ≠ A.source e)
    (compatible : ¬ A.Competes J e g) :
    (A.offerCoupling J p0 p1 e positive).AlmostSure (fun ω =>
      A.proposed g (A.originalOffers ω) = true → A.proposed g (A.conditionedOffers ω) = true) :=
  (A.offerCoupling_almostSure J p0 p1 e positive).mono fun ω ok appeared => by
    have before : (ω g.1).1 = some g.2 := of_decide_eq_true appeared
    have passes : A.offerTest J e g.1 (ω g.1).1 = true := by
      rw [before]
      simp [offerTest, different, compatible]
    have after := (ok g.1).2 passes
    exact decide_eq_true (after.trans before)

end

end WeakTotalColoring.OptionTable

