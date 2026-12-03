import WeakTotalColoringMathlib.OptionWeightedBandPartition
import WeakTotalColoringMathlib.OptionWeightedIteration

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u
variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

structure WeightedTestParameters (I : Type u) (q : Nat) where
  total : I → Nat
  cap : I → Nat
  color : I → Option (Fin q)
  multiplicity : Nat

/-- The coefficient restrictions are independent of the current row
weights and persist as the rounds remove options. -/
structure WeightedTestFamily {I : Type u} (T : Finset I) (P : WeightedTestParameters I q)
    (coeff : I → A.Id → Nat) : Prop where
  total : ∀ t ∈ T, ∑ e : A.Id, coeff t e ≤ P.total t
  cap : ∀ t ∈ T, ∀ e, coeff t e ≤ P.cap t
  fixedColor : ∀ t ∈ T, ∀ c, P.color t = some c → ∀ e, 0 < coeff t e → A.color e = c
  incidence : ∀ e, (T.filter (fun t => 0 < coeff t e)).card ≤ P.multiplicity

theorem WeightedTestFamily.narrowed {I : Type u} {T : Finset I} {P : WeightedTestParameters I q}
    {coeff : I → A.Id → Nat} (family : A.WeightedTestFamily T P coeff)
    (J : Graph (Fin n)) (sample : A.NarrowingDraw) (factor : ℚ) :
    (A.narrowed J sample factor).WeightedTestFamily T P
      (fun t e => coeff t (A.narrowedEmbedding J sample factor e)) := by
  let C := A.narrowed J sample factor
  let lift := A.narrowedEmbedding J sample factor
  constructor
  · intro t tm
    calc
      _ = ∑ e ∈ (Finset.univ : Finset C.Id).map lift, coeff t e := by rw [Finset.sum_map]
      _ ≤ ∑ e : A.Id, coeff t e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := family.total t tm
  · intro t tm e
    exact family.cap t tm (lift e)
  · intro t tm c group e positive
    have same : A.color (lift e) = C.color e :=
      A.trimEmbedding_color (A.survives J sample) (A.roundQuota J sample factor) e
    exact same.symm.trans (family.fixedColor t tm c group (lift e) positive)
  · intro e
    exact family.incidence (lift e)

theorem weightedOptionMass_le_total_over_row (coeff : A.Id → Nat) {L : Nat}
    (L0 : 0 < L) (sizes : ∀ x, 0 < (A.row x).length → L ≤ (A.row x).length) :
    A.weightedOptionMass (fun e => (coeff e : ℚ)) ≤ ((∑ e : A.Id, coeff e : Nat) : ℚ)/(L : ℚ) := by
  unfold weightedOptionMass
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using A.option_weight_le_inverse L0 sizes e)
    (Nat.cast_nonneg _)

def WeightedTestParameters.deviationBudget {I : Type u} (P : WeightedTestParameters I q)
    (D R : Nat) (t : I) : ℚ :=
  let H := P.cap t
  let Q := P.total t
  let L := (R : ℚ)^14
  let basic := ((Q : ℚ)/(D : ℚ)+(2*(D : ℚ)+1))*((H : ℚ)/L)
  let fixed := (2*(Q : ℚ)/(D : ℚ)+2*((H.log2 : ℚ)+1)*(H : ℚ))/L
  (if (P.color t).isSome then fixed else basic)*(R : ℚ)^13

/-- Choose the local test pieces with an explicit deviation budget for
either a uniform cap or one old color with dyadic coefficient caps. -/
theorem WeightedTestFamily.exists_round_partitions {I : Type u} {T : Finset I}
    {P : WeightedTestParameters I q} {coeff : I → A.Id → Nat}
    (family : A.WeightedTestFamily T P coeff)
    {D R : Nat} (D0 : 0 < D) (R0 : 0 < R) (positive : ∀ t ∈ T, 0 < P.cap t)
    (degrees : ∀ x, G.degree x ≤ D) (sizes : ∀ x, 0 < (A.row x).length → R^14 ≤ (A.row x).length) :
    ∃ (partition : ∀ t, A.WeightedPartition (A.coefficientSupport (coeff t)) D)
      (β : ∀ t, Fin (partition t).count → ℚ),
      (∀ t ∈ T, ∀ j, 0 < β t j) ∧
      (∀ t ∈ T, ∀ j e, e ∈ ((partition t).piece A j).options → (coeff t e : ℚ)*A.weight e ≤ β t j) ∧
      ∀ t ∈ T, (∑ j : Fin (partition t).count, β t j*(R : ℚ)^13) ≤ P.deviationBudget D R t := by
  have L0 : 0 < R^14 := pow_pos R0 _
  have r0 : (0 : ℚ) ≤ R := Nat.cast_nonneg _
  have d0 : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have choose (t : I) :
      ∃ (part : A.WeightedPartition (A.coefficientSupport (coeff t)) D) (b : Fin part.count → ℚ),
      t ∈ T → (∀ j, 0 < b j) ∧
        (∀ j e, e ∈ (part.piece A j).options → (coeff t e : ℚ)*A.weight e ≤ b j) ∧
        (∑ j : Fin part.count, b j*(R : ℚ)^13) ≤ P.deviationBudget D R t := by
    by_cases tm : t ∈ T
    · have cTotal : ((∑ e : A.Id, coeff t e : Nat) : ℚ) ≤ (P.total t : ℚ) := by exact_mod_cast family.total t tm
      push_cast at cTotal
      have cDiv := div_le_div_of_nonneg_right cTotal d0
      cases tag : P.color t with
      | none =>
        obtain ⟨part,b,b0,bMax,total⟩ := A.exists_light_weighted_partition (coeff t)
          D0 L0 (positive t tm) degrees (family.cap t tm) sizes
        refine ⟨part,b,fun _ => ⟨b0,bMax,?_⟩⟩
        rw [← Finset.sum_mul]
        unfold WeightedTestParameters.deviationBudget
        simp only [tag,Option.isSome_none, Bool.false_eq_true, if_false]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg r0 _)
        push_cast at total
        exact total.trans (mul_le_mul_of_nonneg_right (add_le_add cDiv le_rfl) (by positivity))
      | some c =>
        obtain ⟨part,b,b0,bMax,total⟩ := A.exists_single_color_weighted_bands (coeff t)
          D0 L0 (positive t tm) c (family.fixedColor t tm c tag) (family.cap t tm) sizes
        refine ⟨part,b,fun _ => ⟨b0,bMax,?_⟩⟩
        rw [← Finset.sum_mul]
        unfold WeightedTestParameters.deviationBudget
        simp only [tag,Option.isSome_some, if_true]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg r0 _)
        push_cast at total
        exact total.trans (div_le_div_of_nonneg_right
          (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cTotal (by norm_num)) d0) le_rfl)
          (pow_nonneg r0 _))
    · obtain ⟨part,_⟩ := A.exists_weighted_matching_partition (A.coefficientSupport (coeff t)) D0 degrees
      exact ⟨part,fun _ => 0,fun h => False.elim (tm h)⟩
  choose partition β ok using choose
  exact ⟨partition,β,fun t h => (ok t h).1,fun t h => (ok t h).2.1,fun t h => (ok t h).2.2⟩

end

end WeakTotalColoring.OptionTable
