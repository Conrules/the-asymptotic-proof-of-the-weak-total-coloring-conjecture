import WeakTotalColoringMathlib.OptionSurvivalCorrelation
import WeakTotalColoringMathlib.StarPieceWeights

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

theorem twoTestCount_eq (J : Graph (Fin n)) (ω : A.NarrowingDraw) (x : Fin n) :
    (((A.twoTestIndices J ω x).length : Nat) : ℚ) =
      ∑ i : Fin (A.row x).length,
        if A.headSurvives J ω (A.head ⟨x,i⟩) && A.colorSurvives J ω ⟨x,i⟩ then 1 else 0 := by
  let test := fun (i : Fin (A.row x).length) =>
    A.headSurvives J ω (A.head ⟨x,i⟩) && A.colorSurvives J ω ⟨x,i⟩
  have h : (A.twoTestIndices J ω x).toFinset = Finset.univ.filter (fun i => test i = true) := by
    ext i
    simp [twoTestIndices, test]
  have nodup : (A.twoTestIndices J ω x).Nodup := (List.nodup_finRange _).filter _
  have size := List.toFinset_card_of_nodup nodup
  rw [h] at size
  rw [← size, ← Finset.sum_filter]
  simp [test]

theorem headNumerator_eq_sum (J : Graph (Fin n)) (ω : A.NarrowingDraw) (y : Fin n) :
    A.headNumerator J ω y = ∑ e ∈ A.headOptions y,
      (if !(A.sourceTaken J (A.source e) ω.proposals) && A.colorSurvives J ω e then 1 else 0) * A.weight e := by
  unfold headNumerator
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases A.sourceTaken J (A.source e) ω.proposals <;> cases A.colorSurvives J ω e <;> simp

theorem colorNumerator_eq_sum (J : Graph (Fin n)) (ω : A.NarrowingDraw) (x : Fin n) (c : Fin q) :
    A.colorNumerator J ω x c = ∑ e ∈ A.colorNeighbors J x c,
      (if !(A.sourceTaken J (A.source e) ω.proposals) && A.headSurvives J ω (A.head e) then 1 else 0) * A.weight e := by
  unfold colorNumerator
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases A.sourceTaken J (A.source e) ω.proposals <;> cases A.headSurvives J ω (A.head e) <;> simp

variable (J : Graph (Fin n)) (Q : FiniteProbability A.NarrowingDraw)

theorem twoTestCount_expectation {sR sP : ℚ}
    (both : ∀ f, Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f) = sR*sP)
    (x : Fin n) :
    Q.expectation (fun ω => ((A.twoTestIndices J ω x).length : ℚ)) = ((A.row x).length : ℚ) * (sR*sP) := by
  simp_rw [A.twoTestCount_eq J]
  rw [expectation_finset_sum]
  simp_rw [expectation_indicator, both]
  simp

/-- Mean bounds for the head-load statistic, conditional only on the
head surviving, follow from the per-option correlation bound. -/
theorem headNumerator_conditional_expectation_le {ρ sR sP error r : ℚ}
    (sRpos : 0 < sR) (rho1 : ρ ≤ 1) (sP0 : 0 ≤ sP) (error0 : 0 ≤ error)
    (y : Fin n) (headBound : A.headLoad y ≤ r)
    (head : Q.mass (fun ω => A.headSurvives J ω y) = sR)
    (both : ∀ f, Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f) = sR*sP)
    (correlation : ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) -
      (1-ρ) * Q.mass (fun ω => A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)| ≤ error) :
    let base := Q.condition (fun ω => A.headSurvives J ω y) (head.symm ▸ sRpos)
    base.expectation (fun ω => A.headNumerator J ω y) ≤ r * ((1-ρ)*sP + error/sR) := by
  let h := fun ω => A.headSurvives J ω y
  have h0 : 0 < Q.mass h := head.symm ▸ sRpos
  let base := Q.condition h h0
  have single (f : A.Id) (mf : f ∈ A.headOptions y) :
      base.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) && A.colorSurvives J ω f) ≤
        (1-ρ)*sP + error/sR := by
    have atHead := A.mem_headOptions.mp mf
    unfold base
    rw [mass_condition]
    change Q.mass (fun ω => A.headSurvives J ω y &&
      (!(A.sourceTaken J (A.source f) ω.proposals) && A.colorSurvives J ω f)) / Q.mass h ≤ _
    have eq : (fun ω => A.headSurvives J ω y &&
        (!(A.sourceTaken J (A.source f) ω.proposals) && A.colorSurvives J ω f)) =
        (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
          (A.headSurvives J ω (A.head f) && A.colorSurvives J ω f)) := by
      funext ω
      rw [atHead]
      ac_rfl
    rw [eq, show Q.mass h = sR from head]
    have bound := (abs_le.mp (correlation f)).2
    rw [both f] at bound
    calc
      _ ≤ ((1-ρ)*(sR*sP) + error)/sR := div_le_div_of_nonneg_right (by linarith only [bound]) sRpos.le
      _ = _ := by field_simp [sRpos.ne']
  change base.expectation (fun ω => A.headNumerator J ω y) ≤ _
  simp_rw [A.headNumerator_eq_sum J]
  rw [expectation_finset_sum]
  simp_rw [expectation_mul_right, expectation_indicator]
  have bound0 : 0 ≤ (1-ρ)*sP + error/sR :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr rho1) sP0) (div_nonneg error0 sRpos.le)
  calc
    _ ≤ ∑ f ∈ A.headOptions y, ((1-ρ)*sP + error/sR)*A.weight f :=
      Finset.sum_le_sum (fun f mf => mul_le_mul_of_nonneg_right (single f mf) (by unfold weight; positivity))
    _ = A.headLoad y * ((1-ρ)*sP + error/sR) := by
      rw [headLoad, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right headBound bound0

/-- Mean bounds for the color statistic omit the second retention test
and therefore use the head-only correlation bound. -/
theorem colorNumerator_expectation_le {ρ sR error t : ℚ}
    (sR0 : 0 ≤ sR) (rho1 : ρ ≤ 1) (error0 : 0 ≤ error)
    (x : Fin n) (c : Fin q) (colorLoad : A.conflictLoad J x c ≤ t)
    (head : ∀ y, Q.mass (fun ω => A.headSurvives J ω y) = sR)
    (correlation : ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        A.headSurvives J ω (A.head f)) - (1-ρ) * Q.mass (fun ω => A.headSurvives J ω (A.head f))| ≤ error) :
    Q.expectation (fun ω => A.colorNumerator J ω x c) ≤ t * ((1-ρ)*sR + error) := by
  simp_rw [A.colorNumerator_eq_sum J]
  rw [expectation_finset_sum]
  simp_rw [expectation_mul_right, expectation_indicator]
  have bound0 : 0 ≤ (1-ρ)*sR + error := add_nonneg (mul_nonneg (sub_nonneg.mpr rho1) sR0) error0
  calc
    _ ≤ ∑ f ∈ A.colorNeighbors J x c, ((1-ρ)*sR + error)*A.weight f := by
      apply Finset.sum_le_sum
      intro f _
      have bound := (abs_le.mp (correlation f)).2
      rw [head] at bound
      exact mul_le_mul_of_nonneg_right (by linarith only [bound]) (by unfold weight; positivity)
    _ = A.conflictLoad J x c * ((1-ρ)*sR + error) := by simp [conflictLoad, Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right colorLoad bound0

end

end WeakTotalColoring.OptionTable

