import WeakTotalColoringMathlib.OptionSourceMeans
import WeakTotalColoringMathlib.OptionNarrowingLaw

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

private theorem option_weight_pos (e : A.Id) : 0 < A.weight e := by
  unfold weight
  exact one_div_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt e.2.isLt)

variable (J : Graph (Fin n)) {p : ℚ} (p0 : 0 < p) (p1 : p ≤ 1)
variable (coins : A.Id → FiniteProbability Bool)
variable (small : p ≤ 1/4) {L : Nat} (Lpositive : 0 < L)
variable (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
variable (heads : ∀ y, A.headLoad y ≤ 1) (colors : ∀ x c, A.conflictLoad J x c ≤ 1)


variable (marginal : ∀ e, (A.acceptanceRound coins p p0.le p1).mass (A.accepted J e) = (p * (1 - 2 * p)) * A.weight e)

include p0 small in
private theorem rho_positive : 0 < (p * (1 - 2 * p)) := by
  have margin : 0 < 1 - 2 * p := by linarith only [small]
  exact mul_pos p0 margin

include small Lpositive sizes heads colors marginal in
theorem source_clearHead_correlation (x y : Fin n) (nonempty : 0 < (A.row x).length) :
    |(A.acceptanceRound coins p p0.le p1).mass (fun ω => A.sourceTaken J x ω && A.clearHead J y ω) - (p * (1 - 2 * p)) * (A.acceptanceRound coins p p0.le p1).mass (A.clearHead J y)| ≤
      (p * (1 - 2 * p)) * (45 / (L : ℚ)) := by
  let exception := fun e : A.Id => A.head e = y
  have one : (@Finset.filter A.Id exception (fun _ => Classical.propDecidable _) (A.sourceOptions x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨eMem, eHead⟩ := (@Finset.mem_filter _ exception (fun _ => Classical.propDecidable _) _ _).mp he
    obtain ⟨fMem, fHead⟩ := (@Finset.mem_filter _ exception (fun _ => Classical.propDecidable _) _ _).mp hf
    exact A.eq_of_source_head ((A.mem_sourceOptions.mp eMem).trans (A.mem_sourceOptions.mp fMem).symm)
      (eHead.trans fHead.symm)
  apply A.source_joint_correlation J (A.acceptanceRound coins p p0.le p1) (rho_positive p0 small).le marginal Lpositive sizes
    x nonempty (A.clearHead J y) exception one
  intro e _ regular
  have epos : 0 < (A.acceptanceRound coins p p0.le p1).mass (A.accepted J e) := by
    rw [marginal]
    exact mul_pos (rho_positive p0 small) (A.option_weight_pos e)
  have h := A.clearHead_acceptance_correlation J p0.le p1 coins small Lpositive sizes heads colors
    e y (Ne.symm regular) epos
  dsimp only at h
  rwa [marginal] at h

include small Lpositive sizes heads colors marginal in
theorem source_clearBoth_correlation (f : A.Id) :
    |(A.acceptanceRound coins p p0.le p1).mass (fun ω => A.sourceTaken J (A.source f) ω && A.clearBoth J f ω) - (p * (1 - 2 * p)) * (A.acceptanceRound coins p p0.le p1).mass (A.clearBoth J f)| ≤
      (p * (1 - 2 * p)) * (45 / (L : ℚ)) := by
  let exception := fun e : A.Id => e = f
  have one : (@Finset.filter A.Id exception (fun _ => Classical.propDecidable _)
      (A.sourceOptions (A.source f))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he g hg
    have hi := (@Finset.mem_filter _ exception (fun _ => Classical.propDecidable _) _ _).mp he
    have hj := (@Finset.mem_filter _ exception (fun _ => Classical.propDecidable _) _ _).mp hg
    exact (show e = f from hi.2).trans (show g = f from hj.2).symm
  have nonempty : 0 < (A.row (A.source f)).length := Nat.zero_lt_of_lt f.2.isLt
  apply A.source_joint_correlation J (A.acceptanceRound coins p p0.le p1) (rho_positive p0 small).le marginal Lpositive sizes
    (A.source f) nonempty (A.clearBoth J f) exception one
  intro e member regular
  have source : A.source e = A.source f := A.mem_sourceOptions.mp member
  have hne : A.head f ≠ A.head e := fun eq => regular (A.eq_of_source_head source eq.symm)
  have cne : A.color f ≠ A.color e := fun eq => regular (A.eq_of_source_color source eq.symm)
  have epos : 0 < (A.acceptanceRound coins p p0.le p1).mass (A.accepted J e) := by
    rw [marginal]
    exact mul_pos (rho_positive p0 small) (A.option_weight_pos e)
  have h := A.clearBoth_acceptance_correlation J p0.le p1 coins small Lpositive sizes heads colors
    e f hne cne epos
  dsimp only at h
  rwa [marginal] at h

private theorem not_source_correlation {Ω : Type*} (R : FiniteProbability Ω) (source test : Ω → Bool)
    {r δ : ℚ} (h : |R.mass (fun ω => source ω && test ω) - r * R.mass test| ≤ δ) :
    |R.mass (fun ω => !source ω && test ω) - (1-r) * R.mass test| ≤ δ := by
  have balance := R.mass_partition test source
  have eq : R.mass (fun ω => !source ω && test ω) - (1-r) * R.mass test =
      -(R.mass (fun ω => source ω && test ω) - r * R.mass test) := by
    linarith only [balance]
  rwa [eq, abs_neg]

variable (headCoins : Fin n → FiniteProbability Bool) (colorCoins : A.Id → FiniteProbability Bool)

include small Lpositive sizes heads colors marginal in
theorem narrowed_head_clean_source (x y : Fin n) (nonempty : 0 < (A.row x).length) :
    |(A.narrowingLaw (A.acceptanceRound coins p p0.le p1) headCoins colorCoins).mass (fun ω => !(A.sourceTaken J x ω.proposals) && A.headSurvives J ω y) -
      (1-(p * (1 - 2 * p))) * (A.narrowingLaw (A.acceptanceRound coins p p0.le p1) headCoins colorCoins).mass (fun ω => A.headSurvives J ω y)| ≤ (p * (1 - 2 * p)) * (45 / (L : ℚ)) := by
  let rate := (headCoins y).mass id
  let clear := A.clearHead J y
  let src := A.sourceTaken J x
  let δ := (p * (1 - 2 * p)) * (45 / (L : ℚ))
  have δ0 : 0 ≤ δ := mul_nonneg (rho_positive p0 small).le (by positivity)
  have rate0 : 0 ≤ rate := mass_nonneg _ _
  have rate1 : rate ≤ 1 := mass_le_one _ _
  have prior := not_source_correlation (A.acceptanceRound coins p p0.le p1) src clear
    (A.source_clearHead_correlation J p0 p1 coins small Lpositive sizes heads colors marginal x y nonempty)
  have h := A.narrowingLaw_head_mass J (A.acceptanceRound coins p p0.le p1) headCoins colorCoins y (fun _ => true)
  simp only [Bool.true_and] at h
  rw [h, A.narrowingLaw_head_mass J (A.acceptanceRound coins p p0.le p1) headCoins colorCoins y (fun ω => !(src ω))]
  change |(A.acceptanceRound coins p p0.le p1).mass (fun ω => !src ω && clear ω) * rate - (1-(p * (1 - 2 * p))) * ((A.acceptanceRound coins p p0.le p1).mass clear * rate)| ≤ δ
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg rate0]
  have rateBound : δ * rate ≤ δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left rate1 δ0
  exact (mul_le_mul_of_nonneg_right prior rate0).trans rateBound

include small Lpositive sizes heads colors marginal in
theorem narrowed_both_clean_source (f : A.Id) :
    |(A.narrowingLaw (A.acceptanceRound coins p p0.le p1) headCoins colorCoins).mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
      (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) -
      (1-(p * (1 - 2 * p))) * (A.narrowingLaw (A.acceptanceRound coins p p0.le p1) headCoins colorCoins).mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)| ≤
        (p * (1 - 2 * p)) * (45 / (L : ℚ)) := by
  let R := (headCoins (A.head f)).mass id
  let S := (colorCoins f).mass id
  let clear := A.clearBoth J f
  let src := A.sourceTaken J (A.source f)
  let δ := (p * (1 - 2 * p)) * (45 / (L : ℚ))
  have δ0 : 0 ≤ δ := mul_nonneg (rho_positive p0 small).le (by positivity)
  have rate0 : 0 ≤ R * S := mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)
  have rate1 : R * S ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul (mass_le_one (headCoins (A.head f)) id) (mass_le_one (colorCoins f) id)
        (mass_nonneg _ _) zero_le_one
  have prior := not_source_correlation (A.acceptanceRound coins p p0.le p1) src clear
    (A.source_clearBoth_correlation J p0 p1 coins small Lpositive sizes heads colors marginal f)
  have h := A.narrowingLaw_both_mass J (A.acceptanceRound coins p p0.le p1) headCoins colorCoins f (fun _ => true)
  simp only [Bool.true_and] at h
  rw [h, A.narrowingLaw_both_mass J (A.acceptanceRound coins p p0.le p1) headCoins colorCoins f (fun ω => !(src ω))]
  change |(A.acceptanceRound coins p p0.le p1).mass (fun ω => !src ω && clear ω) * R * S - (1-(p * (1 - 2 * p))) * ((A.acceptanceRound coins p p0.le p1).mass clear * R * S)| ≤ δ
  rw [show (A.acceptanceRound coins p p0.le p1).mass (fun ω => !src ω && clear ω) * R * S - (1-(p * (1 - 2 * p))) * ((A.acceptanceRound coins p p0.le p1).mass clear * R * S) =
    ((A.acceptanceRound coins p p0.le p1).mass (fun ω => !src ω && clear ω) - (1-(p * (1 - 2 * p))) * (A.acceptanceRound coins p p0.le p1).mass clear) * (R*S) by ring]
  rw [abs_mul, abs_of_nonneg rate0]
  have rateBound : δ * (R*S) ≤ δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left rate1 δ0
  exact (mul_le_mul_of_nonneg_right prior rate0).trans rateBound

end

end WeakTotalColoring.OptionTable

