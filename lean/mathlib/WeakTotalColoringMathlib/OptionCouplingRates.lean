import WeakTotalColoringMathlib.OptionProposalCoupling
import WeakTotalColoringMathlib.OptionChangeCases

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem option_weight_le_inverse {L : Nat} (positive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length) (g : A.Id) :
    A.weight g ≤ 1 / (L : ℚ) := by
  have p : 0 < (L : ℚ) := by exact_mod_cast positive
  have h : (L : ℚ) ≤ (A.row g.1).length := by exact_mod_cast sizes g.1 (Nat.zero_lt_of_lt g.2.isLt)
  exact div_le_div_of_nonneg_left zero_le_one p h

private theorem weight_nonneg (g : A.Id) : 0 ≤ A.weight g := by unfold weight; positivity

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (e : A.Id)
variable (positive : ∀ x, 0 < (A.rowTrials p p0 p1 x).mass (A.offerTest J e x))

theorem mixture_old_proposal_mass (g : A.Id) :
    (A.offerCoupling J p0 p1 e positive).mass (fun ω => A.proposed g (A.originalOffers ω)) =
      p * A.weight g := by
  unfold FiniteProbability.mass
  rw [A.offerCoupling_first J p0 p1 e positive
    (fun ω => if A.proposed g ω then 1 else 0)]
  exact A.proposal_mass p0 p1 g

theorem mixture_row_acceptance_lower (small : p ≤ 1/4) (g : A.Id)
    (different : A.source g ≠ A.source e) :
    1/2 ≤ (A.rowTrials p p0 p1 g.1).mass (A.offerTest J e g.1) := by
  have reject := A.offerTest_reject_mass_le J p0 p1 e g.1 different
  rw [mass_not] at reject
  have size : (1 : ℚ) ≤ (A.row g.1).length := by exact_mod_cast Nat.zero_lt_of_lt g.2.isLt
  have low : 0 < ((A.row g.1).length : ℚ) := lt_of_lt_of_le zero_lt_one size
  have h : 2 * p / ((A.row g.1).length : ℚ) ≤ 2 * p := by
    apply (div_le_iff₀ low).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 2 * p by positivity) (sub_nonneg.mpr size)]
  linarith only [h, small, reject]

theorem mixture_new_proposal_mass_le (small : p ≤ 1/4) (g : A.Id)
    (different : A.source g ≠ A.source e) :
    (A.offerCoupling J p0 p1 e positive).mass (fun ω => A.proposed g (A.conditionedOffers ω)) ≤
      2 * p * A.weight g := by
  unfold FiniteProbability.mass
  rw [A.offerCoupling_second J p0 p1 e positive (fun ω => if A.proposed g ω then 1 else 0)]
  let trials := fun x => (A.rowTrials p p0 p1 x).condition (A.offerTest J e x) (positive x)
  let hit := fun z : Option (Fin (A.row g.1).length) => decide (z = some g.2)
  change (independentTrials trials).mass (fun ω => hit (ω g.1)) ≤ _
  rw [mass_coordinate trials g.1 hit]
  have bound := A.conditioned_proposal_mass_le J p0 p1 e positive g
  refine (show (trials g.1).mass hit ≤ _ from bound).trans ?_
  have low := A.mixture_row_acceptance_lower J p0 p1 e small g different
  calc
    _ ≤ (p * A.weight g) / (1/2) :=
      div_le_div_of_nonneg_left (mul_nonneg p0 (A.weight_nonneg g)) (by norm_num) low
    _ = _ := by ring

theorem mixture_inserted_mass_le (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (g : A.Id) (different : A.source g ≠ A.source e) :
    (A.offerCoupling J p0 p1 e positive).mass (fun ω =>
      !(A.proposed g (A.originalOffers ω)) && A.proposed g (A.conditionedOffers ω)) ≤
      4 * A.weight g / (L : ℚ) := by
  have low := A.mixture_row_acceptance_lower J p0 p1 e small g different
  have w0 := A.weight_nonneg g
  have base : 0 ≤ p * A.weight g := mul_nonneg p0 w0
  have denom : (L : ℚ) ≤ (A.row g.1).length := by exact_mod_cast sizes g.1 (Nat.zero_lt_of_lt g.2.isLt)
  have l0 : 0 < (L : ℚ) := by exact_mod_cast Lpositive
  have left : 2 * p / ((A.row g.1).length : ℚ) ≤ 2 / (L : ℚ) := by
    apply (div_le_div_of_nonneg_left (show 0 ≤ 2 * p by positivity) l0 denom).trans
    exact div_le_div_of_nonneg_right (by linarith only [p1]) l0.le
  have right : p * A.weight g / (A.rowTrials p p0 p1 g.1).mass (A.offerTest J e g.1) ≤ 2 * A.weight g := by
    apply (div_le_div_of_nonneg_left base (show (0 : ℚ) < 1/2 by norm_num) low).trans
    have baseBound := mul_le_mul_of_nonneg_right p1 w0
    linarith only [baseBound]
  calc
    _ ≤ (2 * p / ((A.row g.1).length : ℚ)) *
        (p * A.weight g / (A.rowTrials p p0 p1 g.1).mass (A.offerTest J e g.1)) :=
        A.offerCoupling_added_le J p0 p1 e positive g different
    _ ≤ (2 / (L : ℚ)) * (2 * A.weight g) := mul_le_mul left right (by positivity) (by positivity)
    _ = _ := by ring

end

end WeakTotalColoring.OptionTable

