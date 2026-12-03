import WeakTotalColoringMathlib.OptionWeightedPieces
import WeakTotalColoringMathlib.OptionNarrowingSelection
import WeakTotalColoringMathlib.OptionWeightedProposals

namespace WeakTotalColoring.OptionTable

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def weightedOptionMass (coeff : A.Id → ℚ) : ℚ :=
  ∑ e : A.Id, coeff e * A.weight e

def weightedKeptUpper (J : Graph (Fin n)) (coeff : A.Id → ℚ) (draw : A.NarrowingDraw) : ℚ :=
  ∑ e : A.Id, if A.weightedKeptFlag J draw e then coeff e * A.weight e else 0

private theorem weighted_kept_expectation_le (J : Graph (Fin n)) (Q : FiniteProbability A.NarrowingDraw)
    (S : Finset A.Id) (coeff : A.Id → ℚ) (coeff0 : ∀ e ∈ S, 0 ≤ coeff e) {v : ℚ}
    (keep : ∀ e ∈ S, Q.mass (fun ω => A.weightedKeptFlag J ω e) ≤ v) :
    Q.expectation (fun ω => ∑ e ∈ S, (if A.weightedKeptFlag J ω e then coeff e else 0)) ≤
      v*(∑ e ∈ S, coeff e) := by
  rw [expectation_finset_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e mem
  have layout : (fun ω => if A.weightedKeptFlag J ω e then coeff e else 0) =
      fun ω => (if A.weightedKeptFlag J ω e then 1 else 0)*coeff e := by
    funext ω
    cases A.weightedKeptFlag J ω e <;> simp
  rw [layout, expectation_mul_right, expectation_indicator]
  exact mul_le_mul_of_nonneg_right (keep e mem) (coeff0 e mem)

/-- The expected old mass of a weighted subset kept by the two
upper-bound tests is its old mass times the conditional survival factor. -/
theorem weightedKeptUpper_expectation_le (J : Graph (Fin n))
    (Q : FiniteProbability A.NarrowingDraw) (coeff : A.Id → ℚ) (coeff0 : ∀ e, 0 ≤ coeff e)
    {ρ sR error : ℚ}
    (head : ∀ y, Q.mass (fun ω => A.headSurvives J ω y) = sR)
    (correlation : ∀ f, |Q.mass (fun ω => !(A.sourceTaken J (A.source f) ω.proposals) &&
        A.headSurvives J ω (A.head f)) - (1-ρ)*Q.mass (fun ω => A.headSurvives J ω (A.head f))| ≤ error) :
    Q.expectation (A.weightedKeptUpper J coeff) ≤ ((1-ρ)*sR+error)*A.weightedOptionMass coeff := by
  have prob (e : A.Id) : Q.mass (fun ω => A.weightedKeptFlag J ω e) ≤ (1-ρ)*sR+error := by
    have h := (abs_le.mp (correlation e)).2
    rw [head] at h
    change Q.mass (fun ω => A.weightedKeptFlag J ω e) - (1-ρ)*sR ≤ error at h
    linarith only [h]
  exact A.weighted_kept_expectation_le J Q Finset.univ (fun e => coeff e * A.weight e)
    (fun e _ => mul_nonneg (coeff0 e) (by unfold weight; positivity)) (fun e _ => prob e)

theorem weightedPiece_expectation_le (J : Graph (Fin n)) (Q : FiniteProbability A.NarrowingDraw)
    (piece : A.WeightedPiece) (coeff : A.Id → ℚ) (coeff0 : ∀ e ∈ piece.options, 0 ≤ coeff e) {v : ℚ}
    (keep : ∀ e ∈ piece.options, Q.mass (fun ω => A.weightedKeptFlag J ω e) ≤ v) :
    Q.expectation (A.weightedPieceStat J piece coeff) ≤ v*(∑ e ∈ piece.options, coeff e) :=
  A.weighted_kept_expectation_le J Q piece.options coeff coeff0 keep

variable (J : Graph (Fin n)) (sample : A.NarrowingDraw) (factor : ℚ)

def narrowedCoefficients (coeff : A.Id → ℚ) (f : (A.narrowed J sample factor).Id) : ℚ :=
  coeff (A.narrowedEmbedding J sample factor f)

theorem weightedKeptFlag_of_narrowed (f : (A.narrowed J sample factor).Id) :
    A.weightedKeptFlag J sample (A.narrowedEmbedding J sample factor f) = true := by
  have good := A.narrowedEmbedding_survives J sample factor f
  exact (Bool.and_eq_true_iff.mp good).1

/-- Renormalizing the actual narrowed lists multiplies old weighted
survival mass by at most the reciprocal of the common quota factor. -/
theorem narrowed_weightedOptionMass_le (coeff : A.Id → ℚ) (coeff0 : ∀ e, 0 ≤ coeff e)
    {L : Nat} (Lpositive : 0 < L)
    (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length)
    (positive : 0 < factor - 1/(L : ℚ))
    (enough : ∀ x, A.sourceTaken J x sample.proposals = false →
      ⌊((A.row x).length : ℚ)*factor⌋₊ ≤ (A.twoTestIndices J sample x).length) :
    (A.narrowed J sample factor).weightedOptionMass (A.narrowedCoefficients J sample factor coeff) ≤
      A.weightedKeptUpper J coeff sample / (factor - 1/(L : ℚ)) := by
  let B := A.narrowed J sample factor
  let emb := A.narrowedEmbedding J sample factor
  let d := factor - 1/(L : ℚ)
  let b := fun e => coeff e * A.weight e
  let kept := Finset.univ.filter (fun e => A.weightedKeptFlag J sample e = true)
  have sizesOfQuota (x : Fin n) (nonempty : 0 < A.roundQuota J sample factor x) : L ≤ (A.row x).length := by
    apply sizes
    by_contra! empty
    have zero : (A.row x).length = 0 := Nat.eq_zero_of_le_zero empty
    simp [roundQuota, zero] at nonempty
  have upper (f : B.Id) : B.weight f ≤ A.weight (emb f)/d :=
    A.trimEmbedding_weight (A.survives J sample) (A.roundQuota J sample factor)
      Lpositive sizesOfQuota (A.quota_le_survivors J sample factor enough)
      (fun _ => A.quota_formula J sample) positive f
  have subset : (Finset.univ : Finset B.Id).map emb ⊆ kept := by
    intro x hx
    obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.weightedKeptFlag_of_narrowed J sample factor f⟩
  change (∑ f : B.Id, coeff (emb f)*B.weight f) ≤ A.weightedKeptUpper J coeff sample / d
  calc
    _ ≤ ∑ f : B.Id, b (emb f)/d := by
      apply Finset.sum_le_sum
      intro f _
      dsimp [b]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (upper f) (coeff0 _)
    _ = ∑ e ∈ (Finset.univ : Finset B.Id).map emb, b e/d := by rw [Finset.sum_map]
    _ ≤ ∑ e ∈ kept, b e/d := Finset.sum_le_sum_of_subset_of_nonneg subset
      (fun e _ _ => div_nonneg (mul_nonneg (coeff0 e) (by unfold weight; positivity)) positive.le)
    _ = _ := by
      simp only [div_eq_mul_inv]
      unfold weightedKeptUpper kept
      rw [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp [b, *]

/-- Under one successful narrowing, the completed original weighted
score is bounded by the accepted score plus the completed smaller score. -/
theorem weightedScore_extend_le (coeff : A.Id → ℚ) (coeff0 : ∀ e, 0 ≤ coeff e)
    (later : (A.narrowed J sample factor).Outcome) :
    (∑ e : A.Id, if A.Selects (A.extendNarrowedChoice J sample factor later) e then coeff e else 0) ≤
      A.acceptedWeightedScore J coeff sample.proposals +
        (∑ e : (A.narrowed J sample factor).Id,
          if (A.narrowed J sample factor).Selects later e then A.narrowedCoefficients J sample factor coeff e else 0) := by
  let B := A.narrowed J sample factor
  let lift := A.narrowedEmbedding J sample factor
  let accept := Finset.univ.filter (fun e => A.accepted J e sample.proposals = true)
  let chosen := Finset.univ.filter (fun f : B.Id => B.Selects later f)
  let extended := Finset.univ.filter (fun e => A.Selects (A.extendNarrowedChoice J sample factor later) e)
  have subset : extended ⊆ accept ∪ chosen.map lift := by
    intro e on
    rcases A.laterIndex_exists J sample factor later (Finset.mem_filter.mp on).2 with ac | ⟨f,h,eEq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ac⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,eEq⟩)
  have union := Finset.sum_union_inter (f := coeff) (s₁ := accept) (s₂ := chosen.map lift)
  have inter : 0 ≤ ∑ e ∈ accept ∩ chosen.map lift, coeff e :=
    Finset.sum_nonneg (fun e _ => coeff0 e)
  have total := (Finset.sum_le_sum_of_subset_of_nonneg subset (fun e _ _ => coeff0 e)).trans
    (show (∑ e ∈ accept ∪ chosen.map lift, coeff e) ≤ (∑ e ∈ accept, coeff e)+(∑ e ∈ chosen.map lift, coeff e)
      by linarith only [union,inter])
  unfold acceptedWeightedScore narrowedCoefficients
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [Finset.sum_map] at total
  exact total

end

end WeakTotalColoring.OptionTable

