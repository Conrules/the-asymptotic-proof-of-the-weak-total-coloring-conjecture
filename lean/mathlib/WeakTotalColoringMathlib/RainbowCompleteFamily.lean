import WeakTotalColoringMathlib.RainbowCompletionScales
import WeakTotalColoringMathlib.RainbowPaletteCompletion

namespace WeakTotalColoring.Rainbow.PaletteSampling

open Talagrand.NibbleConcentration Layered CutSampling
open scoped Classical
noncomputable section

universe u v w

private theorem eventually_palette_budget :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ a b : Nat, a ≤ D → b ≤ D →
      ((2*(a+b+a^2+b^2) : Nat) : ℝ)*(2*rate D (cutDeviation D)) < 1 := by
  obtain ⟨T, T0, estimate⟩ := eventually_cut_rate 5
  refine ⟨max T 8, T0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D big a b ha hb
  have t : T ≤ D := (Nat.le_max_left _ _).trans big
  have eight : 8 ≤ D := (Nat.le_max_right _ _).trans big
  have e : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast eight
  have d0 : (0 : ℝ) < (D : ℝ) := by linarith only [e]
  have tail : rate D (cutDeviation D) ≤ 1/(D : ℝ)^5 := by
    have shift : rate D (cutDeviation D) ≤ rate (D+1) (cutDeviation D) := by
      unfold rate
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      have devPos := cutDeviation_positive D
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      push_cast
      linarith
    exact shift.trans (estimate D t)
  have na : (a : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr ha
  have nb : (b : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hb
  have a2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) na 2
  have b2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b) nb 2
  have d2 : (D : ℝ) ≤ (D : ℝ)^2 := by
    nlinarith only [mul_nonneg d0.le (show 0 ≤ (D : ℝ)-1 by linarith only [e])]
  have terms : ((2*(a+b+a^2+b^2) : Nat) : ℝ) ≤ 8*(D : ℝ)^2 := by
    push_cast
    linarith only [na, nb, a2, b2, d2]
  calc
    _ ≤ 8*(D : ℝ)^2*(2*(1/(D : ℝ)^5)) :=
      mul_le_mul terms (mul_le_mul_of_nonneg_left tail (by norm_num))
        (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (by positivity)
    _ = 16/(D : ℝ)^3 := by field_simp; ring
    _ < 1 := by
      apply (div_lt_iff₀ (pow_pos d0 _)).mpr
      have cub := pow_le_pow_left₀ (by norm_num) e 3
      norm_num at cub ⊢
      linarith only [cub]

/-- A quantitatively typical balanced matrix at density one half,
with inverse-polylogarithmic slack in its head counts, has a disjoint
rainbow perfect matching family of size at least the specified budget. -/
theorem eventually_exists_complete_family (A : Nat) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {Row : Type u} {Color : Type v} {Head : Type w} [Fintype Row] [Fintype Color] [Fintype Head],
      ∀ {M : Matrix Row Color Head} {N Q : Nat} [DecidableEq Head]
      (p : Rat), M.Proper →
      Fintype.card Row = N → Fintype.card Color = N →
      (D : ℝ)/10 ≤ (N : ℝ) → N ≤ D →
      1/(1000*(binaryScale D : ℝ)^A) ≤ (p : ℝ) → p ≤ 1/2 →
      Window M N (1/2) (degreeError A D) →
      (∀ h : Head, (headCount M h : ℝ) ≤ (1-(p : ℝ))*(N : ℝ)/2) →
      Q ≤ familyCount A D →
      M.HasDisjointRainbowMatchings Q := by
  let r := deficitExponent A
  obtain ⟨U, U0, numeric⟩ := eventually_completion_scales A
  obtain ⟨V, _, budget⟩ := eventually_palette_budget
  obtain ⟨W, _, mainExists⟩ := eventually_exists_disjoint_near_perfect.{u,v,w} r
  refine ⟨max U (max V W), U0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D large Row Color Head _ _ _ M N Q _ p proper rows cols sizeLower sizeUpper pLo pHalf window headCaps requested
  have bigU : U ≤ D := (Nat.le_max_left _ _).trans large
  have rest : max V W ≤ D := (Nat.le_max_right _ _).trans large
  have bigV : V ≤ D := (Nat.le_max_left _ _).trans rest
  have bigW : W ≤ D := (Nat.le_max_right _ _).trans rest
  have D0 := U0.trans_le bigU
  have Dpos : 0 < (D : ℝ) := Nat.cast_pos.mpr D0
  have Npos : 0 < (N : ℝ) := (show 0 < (D : ℝ)/10 from div_pos Dpos (by norm_num)).trans_le sizeLower
  have N0 : 0 < N := Nat.cast_pos.mp Npos
  have rowSize : Fintype.card Row ≤ D := rows.trans_le sizeUpper
  have colSize : Fintype.card Color ≤ D := cols.trans_le sizeUpper
  obtain ⟨cut, eQ, eGamma, survival, work, reserveSize⟩ := numeric D bigU
  let γ := workingGamma r D
  let z := cutDeviation D
  let e := z + degreeError A D
  let ρ := p/2
  let d := (p : ℝ)/4
  let center : Rat := (1-ρ)*(N : Rat)/2
  have ppos : 0 < (p : ℝ) := (by
    have L0 : (0 : ℝ) < (binaryScale D : ℝ) := Nat.cast_pos.mpr (binaryScale_pos D)
    positivity : 0 < 1/(1000*(binaryScale D : ℝ)^A)).trans_le pLo
  have p0 : 0 < p := Rat.cast_pos.mp ppos
  have rho0 : 0 ≤ ρ := div_nonneg p0.le (by norm_num)
  have rho1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [pHalf]
  have ph : (p : ℝ) ≤ 1/2 := by
    have half : (p : ℝ) ≤ ((1/2 : Rat) : ℝ) := (Rat.cast_le (K := ℝ)).mpr pHalf
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using half
  have centerEq : (center : ℝ) = (1-(p : ℝ)/2)*(N : ℝ)/2 := by push_cast [center, ρ]; rfl
  have centerLower : (D : ℝ)/40 ≤ (center : ℝ) := by
    rw [centerEq]
    have room := mul_le_mul_of_nonneg_right (show (1 : ℝ)/2 ≤ 1-(p : ℝ)/2 by linarith only [ph]) Npos.le
    nlinarith only [room, sizeLower]
  have center0 : 0 < (center : ℝ) := (by positivity : (0 : ℝ) < (D : ℝ)/40).trans_le centerLower
  have adequate : (workingDegree D : Rat) ≤ center := (Rat.cast_le (K := ℝ)).mp
    (by simpa only [Rat.cast_natCast] using work.trans centerLower)
  have d0 : 0 < d := div_pos ppos (by norm_num)
  have d1 : d ≤ 1 := by dsimp only [d]; linarith only [ph]
  have g0 : 0 < γ := (binary_gamma_bounds r (workingDegree D)).1
  have e0 : 0 ≤ e := add_nonneg (cutDeviation_positive D).le (by unfold degreeError; positivity)
  have eLe : e ≤ 2*degreeError A D := by dsimp only [e, z]; linarith only [cut]
  have eRel : e ≤ γ*(center : ℝ)/4 := by
    have h := mul_le_mul_of_nonneg_left centerLower g0.le
    exact (eLe.trans eGamma).trans (by linarith only [h])
  have Qbound : (Q : ℝ) ≤ familyBudget A D := (Nat.cast_le.mpr requested).trans
    (Nat.floor_le (by unfold familyBudget; positivity))
  have layer : (Q : ℝ) ≤ (center : ℝ) := Qbound.trans (familyBudget_le.trans centerLower)
  have layerD : Q ≤ D := Nat.cast_le.mp (Qbound.trans (familyBudget_le.trans (by linarith only [Dpos])))
  have splitSmall := budget D bigV (Fintype.card Row) (Fintype.card Color) rowSize colSize
  obtain ⟨headSide, reserve, main⟩ := exists_window_split M window proper ρ rho0 rho1 D rowSize colSize D0
    z (cutDeviation_positive D) splitSmall
  let Mmain := matrixSide M headSide false
  have mainProp := Matrix.proper_restricts (matrixSide_restricts M headSide false) proper
  have mainCtr : (1-(ρ : ℝ))*(1/2)*(N : ℝ) = (center : ℝ) := by
    rw [centerEq]
    push_cast [ρ]
    ring
  have rowLo (x : Row) : (1-γ/4)*(center : ℝ) ≤ (PartialMatching.rowDegree Mmain x : ℝ) := by
    have h := (abs_le.mp (main.row x)).1
    rw [mainCtr] at h
    linarith only [h, eRel]
  have rowHi (x : Row) : (PartialMatching.rowDegree Mmain x : ℝ) ≤ (1+γ/4)*(center : ℝ) := by
    have h := (abs_le.mp (main.row x)).2
    rw [mainCtr] at h
    linarith only [h, eRel]
  have colHi (y : Color) : (PartialMatching.columnDegree Mmain y : ℝ) ≤ (1+γ/4)*(center : ℝ) := by
    have h := (abs_le.mp (main.column y)).2
    rw [mainCtr] at h
    linarith only [h, eRel]
  have relaxed : (center : ℝ) ≤ (1+γ/4)*(center : ℝ) := by
    have g : (1 : ℝ) ≤ 1+γ/4 := by linarith only [g0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right g center0.le
  have heads (h : Head) : (headCount Mmain h : ℝ) ≤ (1+γ/4)*(center : ℝ) := by
    have lower : (1-(p : ℝ))*(N : ℝ)/2 ≤ (center : ℝ) := by
      rw [centerEq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [ppos]) Npos.le) (by norm_num)
    exact (Nat.cast_le.mpr (headCount_mono (matrixSide_restricts M headSide false) h)).trans
      ((headCaps h).trans (lower.trans relaxed))
  obtain ⟨fam, disjoint, deficit⟩ := mainExists D bigW center mainProp rowSize colSize layerD
    adequate rowLo rowHi colHi heads (layer.trans relaxed)
  have reserveWindow : Window (matrixSide M headSide true) N d e := by
    have de : (ρ : ℝ)*(1/2) = d := by unfold d; push_cast [ρ]; ring
    rwa [de] at reserve
  obtain ⟨enough, budgetBound⟩ := reserveDensity_bounds sizeLower D0 pLo reserveSize
  let T := ⌊familyBudget A D⌋₊
  have Tbound : (T : ℝ) ≤ familyBudget A D := Nat.floor_le (by unfold familyBudget; positivity)
  have close (i : Fin Q) : N ≤ (fam i).entries.card + T := by
    have size := (deficit i).trans survival
    rw [rows] at size
    have nat : N - (fam i).entries.card ≤ T := Nat.le_floor size
    omega
  exact complete_split_family headSide fam disjoint proper rows cols N0 close reserveWindow d0 d1 e0
    enough (eLe.trans (eQ.trans budgetBound)) (Qbound.trans budgetBound) (Tbound.trans budgetBound)

end
end WeakTotalColoring.Rainbow.PaletteSampling
