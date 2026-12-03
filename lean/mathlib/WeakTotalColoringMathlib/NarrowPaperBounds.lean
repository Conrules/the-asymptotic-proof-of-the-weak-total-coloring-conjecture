import WeakTotalColoringMathlib.NarrowAutomaticScores
import WeakTotalColoringMathlib.NarrowScoreCatalogue
import WeakTotalColoringMathlib.NarrowFootprintProjection

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

omit [DecidableEq B] [Fintype V] [Fintype C] in
private theorem scoreMeanBound_le_of_pool (cap : L.Capacity old early)
    (R : ℚ) (nonneg : 0 ≤ R) (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (missing : V → C) (test : ScoreTest B V C) (bound : ℕ)
    (pool : (∑ b, ∑ e ∈ L.eligible old early b, L.cellScore old missing test e) ≤ bound) :
    (L.scoreMeanBound old early cap (fun i => L.cellScore old missing test i.2):ℝ) ≤ (R:ℝ)*(bound:ℝ) := by
  have h := L.sum_weighted_cellScore_le old early cap R nonneg ratio missing test
  have pooled : (∑ b, ∑ e ∈ L.eligible old early b, (L.cellScore old missing test e:ℚ)) ≤ (bound:ℚ) := by
    exact_mod_cast pool
  have hFin : L.scoreMeanBound old early cap (fun i => L.cellScore old missing test i.2) ≤ R*(bound:ℚ) :=
    h.trans (mul_le_mul_of_nonneg_left pooled nonneg)
  simpa only [Rat.cast_mul,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hFin

omit [DecidableEq B] [Fintype V] [Fintype C] in
private theorem pool_counts_le (missing : V → C) (test : ScoreTest B V C) (v : V) (Cmax : ℕ)
    (colors : ∀ b, (L.narrowColors b).card ≤ Cmax)
    (perBlock : ∀ b, (∑ e ∈ L.eligible old early b, L.cellScore old missing test e) ≤
      (L.narrowColors b).card * L.degreeInto (G := G) b v) :
    (∑ b, ∑ e ∈ L.eligible old early b, L.cellScore old missing test e) ≤
      Cmax * ∑ b, L.degreeInto (G := G) b v := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun b _ => (perBlock b).trans (Nat.mul_le_mul_right _ (colors b)))

/-- The four paper §7.2 score bounds for a realized narrow selection. -/
abbrev PaperScoreBounds (sparse : Finset V) (missing : V → C)
    (D K Kmiss Amax Cmax : ℕ) (R : ℚ) (result : L.Result old early) : Prop :=
    let m : ℝ := scoreWitnessSize (Amax*(4*D))
    (∀ v ∈ sparse, ((L.selectedScore old early missing (.blockedColor v) result +
          L.selectedScore old early missing (.occupiedHead v) result : ℕ) : ℝ) ≤
        16*Real.exp 1*(R:ℝ)*(Cmax:ℝ)*((∑ b, L.degreeInto (G := G) b v : ℕ):ℝ) + 8*(m+1)) ∧
      (∀ b c, ((∑ x ∈ G.vertices.toFinset.filter (fun x => x ∉ L.block b ∧
          result.selection.colors.color x = some c), (neighbors G x ∩ L.block b).card : ℕ):ℝ) ≤
        8*Real.exp 1*(R:ℝ)*((exteriorBoundary G (L.block b)).card:ℝ) + 4*(m+1)*(K:ℝ)) ∧
      ∀ b, (result.missingFootprint missing b : ℝ) ≤
        8*Real.exp 1*(R:ℝ)*((exteriorBoundary G (L.block b)).card:ℝ) + 4*(m+1)*(Kmiss:ℝ)

/-- Section 7 narrow selection with explicit score bounds. The selected
cells obey the degree-weighted sparse deletion bound and both exterior
footprint bounds, with a logarithmic additive allowance. -/
theorem exists_result_with_paper_bounds (cap : L.Capacity old early)
    (early_outside : ∀ x, early.Domain x → ∀ b, x ∉ L.block b)
    (sparse : Finset V) (missing : V → C)
    (D K Kmiss Amax Cmax : ℕ) (R : ℚ) (nonneg : 0 ≤ R)
    (degree : ∀ x, G.degree x ≤ D)
    (ratio : ∀ b, 0 < L.need b → (L.need b:ℚ)/(cap.minimum b:ℚ) ≤ R)
    (half : ∀ b, 0 < L.need b → (L.eligible old early b).card ≤ 2*cap.minimum b)
    (exterior : ∀ b x, x ∈ L.goodRows b → (L.exteriorNeighbors (G := G) b x).card ≤ K)
    (counts : ∀ b, (L.eligible old early b).card ≤ Amax)
    (colors : ∀ b, (L.narrowColors b).card ≤ Cmax)
    (same_missing : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ Kmiss)
    (pair_cap : 16*(K:ℝ)*(R:ℝ) ≤ 1/8) :
    ∃ result : L.Result old early, L.PaperScoreBounds old early sparse missing D K Kmiss Amax Cmax R result := by
  let tests := scoreTests B C sparse
  let coefficient (t : ScoreTest B V C) (i : L.SlotCell) := L.cellScore old missing t i.2
  let M := Amax*(4*D)
  let m : ℝ := scoreWitnessSize M
  have incidence (j : L.Slot) :
      (L.relevantScoreBands old early tests (fun i => L.testingBands old early (coefficient i)) coefficient j).card ≤ M :=
    (L.relevant_paperScoreBands_card_le old early sparse missing _ D degree j).trans
      (Nat.mul_le_mul_right _ (counts j.1))
  obtain ⟨result,good⟩ := L.exists_result_with_mean_bounds old early cap early_outside K R nonneg ratio half exterior pair_cap
    tests coefficient M incidence
  have hM : 0 ≤ m+1 := by dsimp only [m]; positivity
  have hMeanCoeff : 0 ≤ 8*Real.exp 1 := by positivity
  have combine (t : ScoreTest B V C) (listed : t ∈ tests) (pool top : ℕ)
      (mass : (∑ b, ∑ e ∈ L.eligible old early b, L.cellScore old missing t e) ≤ pool)
      (maxCap : ∀ e ∈ L.eligibleChoices old early, coefficient t e ≤ top) :
      (L.selectedScore old early missing t result:ℝ) ≤ 8*Real.exp 1*(R:ℝ)*(pool:ℝ) + 4*(m+1)*(top:ℝ) := by
    have hMass := L.scoreMeanBound_le_of_pool old early cap R nonneg ratio missing t pool mass
    have hTop : L.topScore old early (coefficient t) ≤ top := Finset.sup_le (fun e he => maxCap e he)
    have hTopR : (L.topScore old early (coefficient t):ℝ) ≤ top := by exact_mod_cast hTop
    have hGood := good t listed
    change (L.selectedScore old early missing t result:ℝ) ≤
      8*Real.exp 1*(L.scoreMeanBound old early cap (coefficient t):ℝ) +
        4*(m+1)*(L.topScore old early (coefficient t):ℝ) at hGood
    calc
      _ ≤ 8*Real.exp 1*((R:ℝ)*(pool:ℝ)) + 4*(m+1)*(top:ℝ) :=
        hGood.trans (add_le_add (mul_le_mul_of_nonneg_left hMass hMeanCoeff)
          (mul_le_mul_of_nonneg_left hTopR (mul_nonneg (by norm_num) hM)))
      _ = _ := by ring
  refine ⟨result,?_,?_,?_⟩
  · intro v hv
    let pool := Cmax * ∑ b, L.degreeInto (G := G) b v
    have rowMem : ScoreTest.blockedColor v ∈ tests := by
      simp only [tests,scoreTests,Finset.mem_union,Finset.mem_image]
      exact .inl (.inl (.inl ⟨v,hv,rfl⟩))
    have headMem : ScoreTest.occupiedHead v ∈ tests := by
      simp only [tests,scoreTests,Finset.mem_union,Finset.mem_image]
      exact .inl (.inl (.inr ⟨v,hv,rfl⟩))
    have row := combine (.blockedColor v) rowMem pool 1
      (L.pool_counts_le old early missing _ v Cmax colors (fun b => L.sum_blockedColor_score_le old early missing b v))
      (fun e _ => by by_cases h : G.Adj v e.2.1 <;> simp [coefficient,cellScore,h])
    have heads := combine (.occupiedHead v) headMem pool 1
      (L.pool_counts_le old early missing _ v Cmax colors (fun b => L.sum_occupiedHead_score_le old early missing b v))
      (fun e _ => by
        simp only [coefficient,cellScore]
        split <;> decide)
    simp only [pool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_one] at row heads ⊢
    linarith only [row,heads]
  · intro b c
    have listed : ScoreTest.lightFootprint b c ∈ tests := by
      simp only [tests,scoreTests,Finset.mem_union,Finset.mem_image]
      exact .inl (.inr ⟨(b,c),Finset.mem_univ _,rfl⟩)
    rw [result.lightFootprint_eq_selectedScore missing b c]
    exact combine (.lightFootprint b c) listed (exteriorBoundary G (L.block b)).card K
      (L.sum_lightFootprint_le_boundary old early missing b c)
      (fun e he => L.lightFootprint_score_le old early missing b e.1.1 c e.2 K
        ((L.mem_eligibleChoices old early e).mp he) (exterior e.1.1))
  · intro b
    have listed : ScoreTest.missingFootprint b ∈ tests := by
      simp only [tests,scoreTests,Finset.mem_union,Finset.mem_image]
      exact .inr ⟨b,Finset.mem_univ _,rfl⟩
    rw [result.missingFootprint_eq_selectedScore missing b]
    exact combine (.missingFootprint b) listed (exteriorBoundary G (L.block b)).card Kmiss
      (L.sum_missingFootprint_le_boundary old early missing b)
      (fun e _ => L.missingFootprint_score_le old missing b e.2 Kmiss same_missing)

end
end WeakTotalColoring.NarrowCells.Layout
