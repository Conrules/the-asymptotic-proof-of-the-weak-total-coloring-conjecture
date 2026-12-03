import WeakTotalColoringMathlib.OptionNarrowing
import WeakTotalColoringMathlib.OptionTestFamilies

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

/-- The independent head and color coins can be adjoined to an
accepted-proposal law without modifying that proposal law. -/
def narrowingLaw (P : FiniteProbability A.AcceptanceDraw)
    (heads : Fin n → FiniteProbability Bool) (colors : A.Id → FiniteProbability Bool) :
    FiniteProbability A.NarrowingDraw :=
  ((P.product (independentTrials heads)).product (A.coinField colors)).map
    (fun ω => ⟨ω.1.1, ω.1.2, ω.2⟩)

variable (J : Graph (Fin n)) (P : FiniteProbability A.AcceptanceDraw)
variable (heads : Fin n → FiniteProbability Bool) (colors : A.Id → FiniteProbability Bool)

theorem narrowingLaw_head_mass (y : Fin n) (event : A.AcceptanceDraw → Bool) :
    (A.narrowingLaw P heads colors).mass (fun ω => event ω.proposals && A.headSurvives J ω y) =
      P.mass (fun ω => event ω && A.clearHead J y ω) * (heads y).mass id := by
  unfold narrowingLaw headSurvives
  rw [mass_map, mass_product]
  let Q := independentTrials heads
  let C := A.coinField colors
  let test := fun (ω : A.AcceptanceDraw × (Fin n → Bool)) =>
    event ω.1 && A.clearHead J y ω.1 && ω.2 y
  change (P.product Q).expectation (fun ω => C.mass (fun _ => event ω.1 &&
    (A.clearHead J y ω.1 && ω.2 y))) = _
  simp only [← Bool.and_assoc, mass_const, expectation_indicator]
  change (P.product Q).mass test = _
  rw [product_mass_and P Q (fun ω => event ω && A.clearHead J y ω) (fun h => h y)]
  congr 1
  exact mass_coordinate heads y id

theorem narrowingLaw_both_mass (f : A.Id) (event : A.AcceptanceDraw → Bool) :
    (A.narrowingLaw P heads colors).mass
      (fun ω => event ω.proposals && (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) =
      P.mass (fun ω => event ω && A.clearBoth J f ω) * (heads (A.head f)).mass id * (colors f).mass id := by
  let Q := independentTrials heads
  let C := A.coinField colors
  let test := fun (ω : A.AcceptanceDraw × (Fin n → Bool)) =>
    (event ω.1 && A.clearBoth J f ω.1) && ω.2 (A.head f)
  have layout : (fun (ω : (A.AcceptanceDraw × (Fin n → Bool)) × (A.Id → Bool)) =>
      event ω.1.1 && (A.headSurvives J ⟨ω.1.1,ω.1.2,ω.2⟩ (A.head f) &&
        A.colorSurvives J ⟨ω.1.1,ω.1.2,ω.2⟩ f)) = fun ω => test ω.1 && ω.2 f := by
    funext ω
    simp only [headSurvives, colorSurvives, clearBoth, clearHead, clearColor, test]
    ac_rfl
  unfold narrowingLaw
  rw [mass_map, layout, product_mass_and (P.product Q) C test (fun β => β f), A.coinField_mass]
  rw [show (P.product Q).mass test =
      P.mass (fun ω => event ω && A.clearBoth J f ω) * Q.mass (fun h => h (A.head f)) from
    product_mass_and P Q (fun ω => event ω && A.clearBoth J f ω) (fun h => h (A.head f))]
  rw [show Q.mass (fun h => h (A.head f)) = (heads (A.head f)).mass id from
    mass_coordinate heads (A.head f) id]

theorem singleHead_survival_mass (y : Fin n) :
    (P.product (heads y)).mass (fun ω => !(A.headTaken J y ω.1) && ω.2) =
      P.mass (A.clearHead J y) * (heads y).mass id :=
  product_mass_and P (heads y) (A.clearHead J y) id

theorem singleHead_rawBoth_mass (f : A.Id) :
    (P.product (heads (A.head f))).mass (fun ω =>
      (!(A.headTaken J (A.head f) ω.1) && ω.2) && A.clearColor J (A.source f) (A.color f) ω.1) =
      P.mass (A.clearBoth J f) * (heads (A.head f)).mass id := by
  have layout : (fun ω : A.AcceptanceDraw × Bool =>
      (!(A.headTaken J (A.head f) ω.1) && ω.2) && A.clearColor J (A.source f) (A.color f) ω.1) =
      fun ω => A.clearBoth J f ω.1 && id ω.2 := by
    funext ω
    simp only [clearBoth, clearHead, id]
    ac_rfl
  rw [layout, product_mass_and P (heads (A.head f)) (A.clearBoth J f) id]

end

end WeakTotalColoring.OptionTable

