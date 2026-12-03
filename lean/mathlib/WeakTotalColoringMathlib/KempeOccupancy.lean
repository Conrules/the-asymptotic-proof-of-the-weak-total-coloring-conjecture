import WeakTotalColoringMathlib.GraphFinsets
import WeakTotalColoringMathlib.KempeDeactivation
import WeakTotalColoringMathlib.OccupancyExpectation
import WeakTotalColoringMathlib.RationalRealProbability

namespace WeakTotalColoring.KempeOccupancy

open OccupancyPotential KempeDeactivation RealFiniteProbability
open scoped Classical BigOperators

noncomputable section

universe u

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]

/-- `F_t` sums the prospective shares at centers where the specified
leaf has survived; the probabilities are zero outside its palette group. -/
def potential (G : Graph V) (active : V → Finset V) (p : V → ℝ) (x : V) : ℝ :=
  ∑ v ∈ G.vertices.toFinset, if x ∈ active v then rowMoment p ((active v).erase x) 0 else 0

/-- The row's sensitivity is weighted by common-neighbor counts, since
only a star containing both leaves can contribute to the change. -/
theorem abs_potential_sub_le_codegree (G : Graph V) (active : V → Finset V) (p q : V → ℝ) (x : V)
    (neighbor : ∀ v y, y ∈ active v → G.Adj v y)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hp' : ∀ y, p y ≤ 1) (hq' : ∀ y, q y ≤ 1) :
    |potential G active p x - potential G active q x| ≤
      ∑ y ∈ G.vertices.toFinset, (if y = x then 0 else (G.codegree x y : ℝ)) * |p y - q y| := by
  let vertices := G.vertices.toFinset
  let share (p : V → ℝ) (v : V) := if x ∈ active v then rowMoment p ((active v).erase x) 0 else 0
  let both (v y : V) := x ∈ active v ∧ y ∈ (active v).erase x
  let err (y : V) := |p y - q y|
  have terms (v : V) : |share p v - share q v| ≤ ∑ y ∈ vertices, if both v y then err y else 0 := by
    rw [← Finset.sum_filter]
    by_cases here : x ∈ active v
    · have same : vertices.filter (both v) = (active v).erase x := by
        ext y
        simp [vertices, both, here, List.mem_toFinset, G.mem_vertices]
      rw [same]
      simpa only [share, here, if_true, err] using abs_rowMoment_sub_le p q ((active v).erase x) 0 hp hq hp' hq'
    · have empty : vertices.filter (both v) = ∅ := by
        ext y
        simp [both, here]
      simp [share, here, empty]
  change |(∑ v ∈ vertices, share p v) - ∑ v ∈ vertices, share q v| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ vertices, |share p v - share q v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ vertices, ∑ y ∈ vertices, if both v y then err y else 0 := Finset.sum_le_sum fun v _ => terms v
    _ = ∑ y ∈ vertices, ∑ v ∈ vertices, if both v y then err y else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hy : y = x
      · subst y
        have empty : vertices.filter (fun v => both v x) = ∅ := by ext v; simp [both]
        simp [empty]
      · have sub : vertices.filter (fun v => both v y) ⊆
            GraphFinsets.neighbors G x ∩ GraphFinsets.neighbors G y := by
          intro v hv
          obtain ⟨hx, hy'⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_inter.mpr ⟨(GraphFinsets.mem_neighbors G x v).mpr (G.adj_symm (neighbor v x hx)),
            (GraphFinsets.mem_neighbors G y v).mpr (G.adj_symm (neighbor v y (Finset.mem_erase.mp hy').2))⟩
        have count : (vertices.filter fun v => both v y).card ≤ G.codegree x y := by
          simpa only [GraphFinsets.common_neighbors_card] using Finset.card_le_card sub
        rw [if_neg hy]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (abs_nonneg _)

variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D)
variable (partner : Fin (D + 1) → Fin (D + 1))

theorem potential_le_pruned_add_loss (active : V → Finset V) (p : V → ℝ) (x : V)
    (hp : ∀ y, 0 ≤ p y) (hp' : ∀ y, p y ≤ 1) :
    potential G active p x ≤ potential G (kept old regular partner active) p x +
      (lostCenters old regular partner active x).card := by
  let survive := kept old regular partner active
  have count : ((lostCenters old regular partner active x).card : ℝ) =
      ∑ v ∈ G.vertices.toFinset, if x ∈ active v ∧ x ∉ survive v then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [lostCenters, survive]
  unfold potential
  rw [count, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases keep : x ∈ survive v
  · have ha := kept_subset old regular partner active v keep
    simp only [ha, keep, not_true_eq_false, and_false, if_false, if_true, add_zero, survive]
    exact rowMoment_le_of_subset p _ _ 0
      (Finset.erase_subset_erase _ (kept_subset old regular partner active v)) hp hp'
  · by_cases ha : x ∈ active v
    · simpa [ha, keep, survive] using rowMoment_le_one p ((active v).erase x) 0 hp hp'
    · simp [ha, keep, survive]

/-- The two new probabilities at a leaf before the coin is exposed. -/
def trialValue (future : Fin (D + 1) → ℝ) (y : V) (b : Bool) : ℝ :=
  future (if b then partner (missing old regular y) else missing old regular y)

/-- Pull the future probabilities back one Kempe switching step. -/
def preceding (future : Fin (D + 1) → ℝ) (y : V) : ℝ :=
  (trialValue old regular partner future y false + trialValue old regular partner future y true) / 2

omit [DecidableEq V] in
theorem trial_mean (future : Fin (D + 1) → ℝ) (y : V) :
    RandomCut.fairBit.toReal.expectation (trialValue old regular partner future y) =
      preceding old regular partner future y := by
  unfold RandomCut.fairBit
  rw [FiniteProbability.expectation_toReal_bernoulli]
  norm_num [preceding]
  ring

/-- On the pruned row, the exact mean of the next occupancy test is
its preceding weighted value, even if fixed-color leaves repeat keys. -/
theorem expectation_pruned (involutive : ∀ c, partner (partner c) = c)
    (active : V → Finset V) (future : Fin (D + 1) → ℝ) (x : V) :
    (KempeRound.law G (D + 1)).toReal.expectation (fun bits =>
      potential G (kept old regular partner active)
        (fun y => future ((KempeRound.recolor old partner involutive bits).missingColor regular y)) x) =
      potential G (kept old regular partner active) (preceding old regular partner future) x := by
  let survive := kept old regular partner active
  let k := key old regular partner
  let f := trialValue old regular partner future
  let draw := fun _ : MixingPotentials.Coin G D => RandomCut.fairBit.toReal
  have recolored (bits : MixingPotentials.Coin G D → Bool) :
      (fun y => future ((KempeRound.recolor old partner involutive bits).missingColor regular y)) =
        fun y => f y (bits (k y)) := by
    funext y
    rw [KempeRound.recolor_missingColor]
    rfl
  simp only [recolored]
  unfold KempeRound.law RandomCut.law
  rw [FiniteProbability.expectation_toReal_independentTrials]
  change (independentTrials draw).expectation (fun bits => potential G survive
    (fun y => f y (bits (k y))) x) = _
  unfold potential
  rw [expectation_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hx : x ∈ survive v
  · simp only [survive, hx, if_true]
    rw [expectation_rowMoment_keyed draw]
    · apply rowMoment_congr
      exact fun y _ => trial_mean old regular partner future y
    · intro a ha b hb same haMove hbMove
      have movesOfChange {y : V} (changeProb : f y false ≠ f y true) : moves old regular partner y := by
        intro fixed
        exact changeProb (by simp [f, trialValue, fixed])
      exact key_inj_on_kept old regular partner active v a b (Finset.mem_erase.mp ha).2
        (Finset.mem_erase.mp hb).2 (movesOfChange haMove) (movesOfChange hbMove) same
  · simp [survive, hx]

/-- The conditional mean of `F_t` is at least the preceding potential
minus the graph codegree bound. -/
theorem expectation_after_ge_before_sub (involutive : ∀ c, partner (partner c) = c)
    (active : V → Finset V) (neighbor : ∀ v x, x ∈ active v → G.Adj v x)
    (D₂ : Nat) (codegree : ∀ x y, x ≠ y → G.codegree x y ≤ D₂)
    (future : Fin (D + 1) → ℝ) (hf : ∀ c, 0 ≤ future c ∧ future c ≤ 1) (x : V) :
    potential G active (preceding old regular partner future) x - D₂ ≤
      (KempeRound.law G (D + 1)).toReal.expectation (fun bits =>
        potential G (kept old regular partner active)
          (fun y => future ((KempeRound.recolor old partner involutive bits).missingColor regular y)) x) := by
  rw [expectation_pruned old regular partner involutive]
  have range (y : V) :
      0 ≤ preceding old regular partner future y ∧ preceding old regular partner future y ≤ 1 := by
    unfold preceding trialValue
    simp only [Bool.false_eq_true, if_false, if_true]
    exact ⟨by linarith [(hf (missing old regular y)).1, (hf (partner (missing old regular y))).1],
      by linarith [(hf (missing old regular y)).2, (hf (partner (missing old regular y))).2]⟩
  have loss := potential_le_pruned_add_loss old regular partner active _ x
    (fun y => (range y).1) (fun y => (range y).2)
  have size : ((lostCenters old regular partner active x).card : ℝ) ≤ D₂ :=
    Nat.cast_le.mpr (lostCenters_card_le old regular partner involutive active neighbor D₂ codegree x)
  linarith

end

end WeakTotalColoring.KempeOccupancy
