import WeakTotalColoringMathlib.OptionExposurePlan
import WeakTotalColoringMathlib.OptionGenericExposureBudget

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n)) (test : NarrowingTest n q)

theorem testedHeads_card_le : (A.testedHeads J test).card ≤ (A.testedOptions J test).card := by
  have h := Finset.card_biUnion_le_card_mul (A.testedOptions J test) (A.termHeadCoins test) 1 (by
    intro e _
    cases test <;> simp [termHeadCoins])
  simpa only [testedHeads, Nat.mul_one] using h

theorem testedColors_card_le : (A.testedColors J test).card ≤ (A.testedOptions J test).card := by
  have h := Finset.card_biUnion_le_card_mul (A.testedOptions J test) (A.termColorCoins test) 1 (by
    intro e _
    cases test <;> simp [termColorCoins])
  simpa only [testedColors, Nat.mul_one] using h

variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

/-- The predictable cost of exposing any of the three narrowing
statistics is proportional to its size times the cap on proposals. -/
theorem narrowingExposure_budget (small : p ≤ 1/4)
    (headBound : ∀ y, A.headLoad y ≤ 1) (colorBound : ∀ x c, A.conflictLoad J x c ≤ 1)
    (ω : A.RoundCoordinates) {w : ℚ}
    (supported : (ω,w) ∈ (independentTrials (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).support)
    (positive : 0 < w) (cap : Nat) (good : A.NarrowingGood J test cap (A.decodedOffers ω)) :
    (A.narrowingExposurePlan J test (A.narrowCoordinateTrials p0 p1 acceptance heads colors)).hitBudget ω ≤
      4 * (((A.testedOptions J test).card : ℚ) + 1) * ((cap : ℚ) + 1) :=
  A.exposure_budget J (A.narrowingDesign J test) p0 p1 acceptance heads colors small headBound colorBound
    ω supported positive cap (A.testedOptions J test).card (A.testedAcceptances_weight_le J headBound colorBound test)
    (A.firstPass_offer_count_le J test good) (A.testedHeads_card_le J test) (A.testedColors_card_le J test)

end

end WeakTotalColoring.OptionTable
