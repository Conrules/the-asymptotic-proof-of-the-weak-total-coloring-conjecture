import WeakTotalColoringMathlib.PalettePairColumns
import WeakTotalColoringMathlib.UnconditionedDyadic
import Mathlib.Data.Finset.Sum

namespace WeakTotalColoring.PaletteAveraging

noncomputable section
open scoped Classical BigOperators
open GraphFinsets

universe u v

variable {V : Type u} {A : Type v} {G : Graph V} [DecidableEq V] {D : ℕ}
    (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (partner : Fin (D + 1) → Fin (D + 1))
    (parent : V → A) (active : A → Prop) (parentSize : A → ℝ) (sideSize : A → Bool → ℝ)

def linearPrior (after : Bool → Fin (D + 1) → ℝ) (weight : V → V → ℝ) (r : V × Bool) : ℝ :=
  ∑ y ∈ G.vertices.toFinset, linearCoeff parent sideSize weight r y *
    priorValue old regular partner (after r.2) y

/-- Select one actual Kempe round preserving the three prospective
statistics to their certified dyadic accuracy. The second-moment row
includes the additional covariance of leaves sharing a path coin. -/
theorem exists_joint_split_round (hD : 0 < D) (involutive : Function.Involutive partner)
    (after : Bool → Fin (D + 1) → ℝ) (unit : ∀ b c, 0 ≤ after b c ∧ after b c ≤ 1)
    (s : ℝ) (sLarge : 400 ≤ s) (positive : ∀ a b, 0 < sideSize a b)
    (largeParent : ∀ a, active a → s ≤ parentSize a)
    (largeSide : ∀ a, active a → ∀ b, parentSize a ≤ 4 * sideSize a b)
    (weights : Bool → V → V → ℝ)
    (hWeight : ∀ b x y, 0 ≤ weights b x y ∧ weights b x y ≤ 1)
    (hSymm : ∀ b x y, weights b x y = weights b y x)
    (rowMass : ∀ b x, active (parent x) → (∑ y ∈ sameParent G parent x, weights b x y) ≤ 2 * parentSize (parent x))
    (codegreeMass : ∀ x, active (parent x) →
      (∑ v ∈ neighbors G x, ((otherLeaves G parent v x).card : ℝ)) ≤ 2 * (D : ℝ) * parentSize (parent x))
    (pairMass : ∀ v, parentPairMass G D parent active parentSize v ≤ 2) :
    ∃ bits : Coin (G := G) (D := D) → Bool,
      (∀ b r, active (parent r.1) →
        |linearStatistic old regular partner parent sideSize (weights b) after r bits -
          linearPrior old regular partner parent sideSize after (weights b) r| ≤
          DyadicLayers.unconditionedThreshold 10000 (100 / s)) ∧
      ∀ v, |pairStatistic old regular partner parent active sideSize after v bits -
        pairPrior old regular partner parent active sideSize after v| ≤
        DyadicLayers.unconditionedThreshold 10000 (100 / s) + 2 / s := by
  let R := linearRows G parent active
  let rows := R.disjSum (R.disjSum G.vertices.toFinset)
  let line (b : Bool) := linearStatistic old regular partner parent sideSize (weights b) after
  let lineEntry (b : Bool) := linearEntry old regular partner parent sideSize (weights b)
  let pair := pairStatistic old regular partner parent active sideSize after
  let pEntry := pairEntry old regular partner parent active sideSize
  let stat : (V × Bool) ⊕ ((V × Bool) ⊕ V) → (Coin (G := G) (D := D) → Bool) → ℝ :=
    Sum.elim (line false) (Sum.elim (line true) pair)
  let entry : (V × Bool) ⊕ ((V × Bool) ⊕ V) → Coin (G := G) (D := D) → ℝ :=
    Sum.elim (lineEntry false) (Sum.elim (lineEntry true) pEntry)
  have sPos : 0 < s := by linarith only [sLarge]
  have hBeta : 0 < 100 / s := by positivity
  have hBetaSmall : 100 / s ≤ 1 / 4 := (div_le_iff₀ sPos).mpr (by linarith only [sLarge])
  have allLarge : ∀ a, active a → ∀ b, s ≤ 4 * sideSize a b :=
    fun a h b => (largeParent a h).trans (largeSide a h b)
  have lineBound (b : Bool) (r : V × Bool) (hr : r ∈ R) (i : Coin (G := G) (D := D)) :
      0 ≤ lineEntry b r i ∧ lineEntry b r i ≤ 100 / s := by
    refine ⟨Finset.sum_nonneg (fun y _ => linearCoeff_nonneg parent sideSize (weights b) r y (positive _ _)
      (fun x y => (hWeight b x y).1)), ?_⟩
    exact (linearEntry_le_eight_over_size old regular partner parent sideSize (weights b) parentSize active
      involutive s sPos positive largeSide largeParent (fun x y => (hWeight b x y).2) r hr i).trans
      (div_le_div_of_nonneg_right (by norm_num) sPos.le)
  have lineRow (b : Bool) (r : V × Bool) (hr : r ∈ R) : (∑ i, lineEntry b r i) ≤ 10000 :=
    (linearEntry_rowSum_le_eight old regular partner parent sideSize (weights b) parentSize active
      positive largeSide (rowMass b) (fun x y => (hWeight b x y).1) r hr).trans (by norm_num)
  have lineCol (b : Bool) (i : Coin (G := G) (D := D)) : (∑ r ∈ R, lineEntry b r i) ≤ 32 :=
    linearEntry_column_le_thirty_two old regular partner parent sideSize (weights b) parentSize active involutive positive
      largeSide (rowMass b) (fun x y => (hWeight b x y).1) (hSymm b) i
  have pairBound (v : V) (i : Coin (G := G) (D := D)) : 0 ≤ pEntry v i ∧ pEntry v i ≤ 100 / s :=
    ⟨pairEntry_nonneg old regular partner parent active sideSize positive v i,
      (pairEntry_le_thirty_two_over_size old regular partner parent active sideSize hD involutive s sPos positive
        allLarge v i).trans (div_le_div_of_nonneg_right (by norm_num) sPos.le)⟩
  have hCol (i : Coin (G := G) (D := D)) : (∑ r ∈ rows, entry r i) ≤ 10000 := by
    have h := pairEntry_column_le_sixty_four old regular partner parent active sideSize hD involutive
      parentSize positive largeSide codegreeMass i
    change (∑ r ∈ R.disjSum (R.disjSum G.vertices.toFinset), entry r i) ≤ _
    rw [Finset.sum_disjSum, Finset.sum_disjSum]
    change (∑ r ∈ R, lineEntry false r i) + ((∑ r ∈ R, lineEntry true r i) + ∑ v ∈ G.vertices.toFinset, pEntry v i) ≤ _
    linarith only [lineCol false i, lineCol true i,h]
  have bound (r : (V × Bool) ⊕ ((V × Bool) ⊕ V)) (hr : r ∈ rows) (i : Coin (G := G) (D := D)) :
      0 ≤ entry r i ∧ entry r i ≤ 100 / s := by
    rcases r with r | r
    · exact lineBound false r (Finset.inl_mem_disjSum.mp hr) i
    · rcases r with r | v
      · exact lineBound true r (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hr)) i
      · exact pairBound v i
  have rowBound (r : (V × Bool) ⊕ ((V × Bool) ⊕ V)) (hr : r ∈ rows) : (∑ i, entry r i) ≤ 10000 := by
    rcases r with r | r
    · exact lineRow false r (Finset.inl_mem_disjSum.mp hr)
    · rcases r with r | v
      · exact lineRow true r (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hr))
      · exact (pairEntry_rowSum_le old regular partner parent active sideSize hD parentSize
          (fun a ha => sPos.trans_le (largeParent a ha)) largeSide pairMass v).trans (by norm_num)
  have oscillation (r : (V × Bool) ⊕ ((V × Bool) ⊕ V)) (_ : r ∈ rows) (i : Coin (G := G) (D := D))
      (a b : Coin (G := G) (D := D) → Bool) (same : ∀ j ≠ i, a j = b j) :
      stat r a ≤ stat r b + entry r i := by
    rcases r with r | r
    · exact linearStatistic_oscillation old regular partner parent sideSize (weights false) after unit
        (fun r => positive _ _) (fun x y => (hWeight false x y).1) r i a b same
    · rcases r with r | v
      · exact linearStatistic_oscillation old regular partner parent sideSize (weights true) after unit
          (fun r => positive _ _) (fun x y => (hWeight true x y).1) r i a b same
      · exact pairStatistic_oscillation old regular partner parent active sideSize after unit positive v i a b same
  obtain ⟨bits, selected⟩ := DyadicLayers.exists_concentrated_without_parameters
    (fun (_ : Coin (G := G) (D := D)) => RandomCut.fairBit) false rows stat entry 10000 (100 / s)
    (by norm_num) le_rfl hBeta hBetaSmall bound rowBound hCol oscillation
  refine ⟨bits, ?_, ?_⟩
  · intro b r hr
    have hr' : r ∈ R := (mem_linearRows parent active r).mpr hr
    have h (b : Bool) :
        |line b r bits - (realLaw G D).expectation (line b r)| ≤
          DyadicLayers.unconditionedThreshold 10000 (100 / s) := by
      cases b
      · exact selected (Sum.inl r) (Finset.inl_mem_disjSum.mpr hr')
      · exact selected (Sum.inr (Sum.inl r)) (Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hr'))
    have h' := h b
    change |line b r bits -
      (realLaw G D).expectation (linearStatistic old regular partner parent sideSize (weights b) after r)| ≤ _ at h'
    rw [linearStatistic_expectation] at h'
    exact h'
  · intro v
    have hv : v ∈ G.vertices.toFinset := List.mem_toFinset.mpr (G.mem_vertices v)
    have h := selected (Sum.inr (Sum.inr v)) (Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hv))
    change |pair v bits - (realLaw G D).expectation (pair v)| ≤ _ at h
    exact (abs_sub_le _ ((realLaw G D).expectation (pair v)) _).trans
      (add_le_add h (pairStatistic_drift_le old regular partner parent active sideSize hD involutive after unit s sPos allLarge v))

end
end WeakTotalColoring.PaletteAveraging
