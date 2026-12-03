import WeakTotalColoringMathlib.OptionProposalCoupling
import WeakTotalColoringMathlib.FiniteCoinConditioning

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- The acceptance coin for the option forced by conditioning is set
to true. All other acceptance coins are shared between the copies. -/
def forceCoin (e : A.Id) (ω : A.Id → Bool) : A.Id → Bool :=
  fun g => if g = e then true else ω g

theorem condition_coinField (coins : A.Id → FiniteProbability Bool) (e : A.Id)
    (positive : 0 < (A.coinField coins).mass (fun ω => ω e)) (f : (A.Id → Bool) → ℚ) :
    ((A.coinField coins).condition (fun ω => ω e) positive).expectation f =
      (A.coinField coins).expectation (fun ω => f (A.forceCoin e ω)) := by
  let eq := Fintype.equivFin A.Id
  let P := independentTrials (fun i => coins (eq.symm i))
  let toField := fun (v : Fin (Fintype.card A.Id) → Bool) (g : A.Id) => v (eq g)
  have positive' : 0 < (P.map toField).mass (fun ω => ω e) := positive
  change ((P.map toField).condition (fun ω => ω e) positive').expectation f =
    (P.map toField).expectation (fun ω => f (A.forceCoin e ω))
  rw [expectation_condition_map P toField (fun ω => ω e) positive' f, expectation_map]
  have pos : 0 < P.mass (fun ω => ω (eq e)) := by
    simpa only [mass_map] using positive'
  change (P.condition (fun ω => ω (eq e)) pos).expectation (fun x => f (toField x)) = _
  rw [condition_independent_coin _ (eq e) pos]
  apply congrArg P.expectation
  funext v
  apply congrArg f
  funext g
  by_cases same : g = e
  · subst g
    simp [toField, forceCoin]
  · have diff : eq g ≠ eq e := fun he => same (eq.injective he)
    simp [toField, forceCoin, same, diff]

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id)
variable (coins : A.Id → FiniteProbability Bool)

abbrev AcceptancePair := A.CoupledOffers × (A.Id → Bool)

def originalRound (ω : A.AcceptancePair) : A.Outcome × (A.Id → Bool) :=
  (A.originalOffers ω.1, ω.2)

def conditionedRound (ω : A.AcceptancePair) : A.Outcome × (A.Id → Bool) :=
  (A.conditionedOffers ω.1, A.forceCoin e ω.2)

private theorem raw_and_coin_positive
    (positive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e)) :
    0 < (A.proposalLaw p p0 p1).mass (fun ω => A.proposed e ω && A.isolated J e ω) ∧
      0 < (A.coinField coins).mass (fun ω => ω e) := by
  let a := (A.proposalLaw p p0 p1).mass (fun ω => A.proposed e ω && A.isolated J e ω)
  let b := (A.coinField coins).mass (fun ω => ω e)
  change 0 < ((A.proposalLaw p p0 p1).product (A.coinField coins)).mass
    (fun ω => (A.proposed e ω.1 && A.isolated J e ω.1) && ω.2 e) at positive
  rw [product_mass_and (A.proposalLaw p p0 p1) (A.coinField coins)
    (fun ω => A.proposed e ω && A.isolated J e ω) (fun ω => ω e)] at positive
  change 0 < a * b at positive
  have a0 : 0 ≤ a := mass_nonneg _ _
  have b0 : 0 ≤ b := mass_nonneg _ _
  exact ⟨pos_of_mul_pos_left positive b0, pos_of_mul_pos_right positive a0⟩

theorem offerTest_positive_of_accept
    (positive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e)) (x : Fin n) :
    0 < (A.rowTrials p p0 p1 x).mass (A.offerTest J e x) := by
  have raw := (A.raw_and_coin_positive J p0 p1 e coins positive).1
  rw [A.raw_acceptance_rectangle J e] at raw
  exact rectangle_coordinate_pos (A.rowTrials p p0 p1) (A.offerTest J e) raw x

/-- A simultaneous coupling of an original round and the same round
conditioned on accepting the designated option. -/
def acceptanceCoupling
    (positive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e)) :
    FiniteProbability A.AcceptancePair :=
  (A.offerCoupling J p0 p1 e (A.offerTest_positive_of_accept J p0 p1 e coins positive)).product
    (A.coinField coins)

theorem acceptanceCoupling_first
    (positive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e))
    (f : A.Outcome × (A.Id → Bool) → ℚ) :
    (A.acceptanceCoupling J p0 p1 e coins positive).expectation (fun ω => f (A.originalRound ω)) =
      (A.acceptanceRound coins p p0 p1).expectation f := by
  unfold acceptanceCoupling originalRound acceptanceRound
  rw [expectation_product, expectation_product]
  exact A.offerCoupling_first J p0 p1 e _
    (fun x => (A.coinField coins).expectation (fun β => f (x, β)))

/-- The changed copy has the exact conditioned acceptance-round law. -/
theorem acceptanceCoupling_second
    (positive : 0 < (A.acceptanceRound coins p p0 p1).mass (A.accepted J e))
    (f : A.Outcome × (A.Id → Bool) → ℚ) :
    (A.acceptanceCoupling J p0 p1 e coins positive).expectation (fun ω => f (A.conditionedRound e ω)) =
      ((A.acceptanceRound coins p p0 p1).condition (A.accepted J e) positive).expectation f := by
  have pos := A.raw_and_coin_positive J p0 p1 e coins positive
  let P := A.proposalLaw p p0 p1
  let Q := A.coinField coins
  let event := fun ω => A.proposed e ω && A.isolated J e ω
  have positive' : 0 < (P.product Q).mass (fun ω => event ω.1 && ω.2 e) := positive
  change _ = ((P.product Q).condition (fun ω => event ω.1 && ω.2 e) positive').expectation f
  rw [expectation_condition_product P Q event (fun ω => ω e) pos.1 pos.2 positive' f, expectation_product]
  unfold acceptanceCoupling conditionedRound
  rw [expectation_product, A.offerCoupling_second J p0 p1 e _
    (fun x => Q.expectation (fun β => f (x, A.forceCoin e β)))]
  have raw := A.raw_acceptance_conditional_expectation J p0 p1 e pos.1
    (fun x => (Q.condition (fun ω => ω e) pos.2).expectation (fun β => f (x,β)))
  dsimp only at raw
  rw [raw]
  apply congrArg (independentTrials _).expectation
  funext x
  exact (A.condition_coinField coins e pos.2 (fun β => f (x,β))).symm

end

end WeakTotalColoring.OptionTable

