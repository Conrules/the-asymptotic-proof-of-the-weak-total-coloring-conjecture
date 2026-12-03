import WeakTotalColoringMathlib.SparseStartupRowBounds
import WeakTotalColoringMathlib.SparseStartupLoadBounds
import Mathlib.Algebra.Order.Floor.Semiring

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices VirtualColoring

private theorem ratio_le_sub_of_gap {mean length gap : ℝ}
    (positive : 0 < length) (lengthCap : length ≤ 2) (gap0 : 0 ≤ gap)
    (margin : mean + gap ≤ length) : mean/length ≤ 1-gap/2 := by
  apply (div_le_iff₀ positive).mpr
  have h := mul_le_mul_of_nonneg_left lengthCap (div_nonneg gap0 (by norm_num : (0:ℝ) ≤ 2))
  nlinarith only [h,margin]

/-- A nonheavy source loses a fraction proportional to the excess of its
no-neighbor probability over the global failure probability. -/
theorem nonheavy_load_ratios {F p τ loss headErr colorErr length headMean colorMean : ℝ}
    (tau : 0 ≤ τ) (tau_le : τ ≤ F) (excess : F ≤ p)
    (positive : 0 < length) (lengthCap : length ≤ 2)
    (size : F*(p-τ)-loss ≤ length)
    (head : headMean ≤ p*(F-τ)+headErr) (color : colorMean ≤ F*(F-τ)+colorErr)
    (headBudget : loss+headErr ≤ τ*(p-F)/2) (colorBudget : loss+colorErr ≤ τ*(p-F)/2) :
    headMean/length ≤ 1-τ*(p-F)/4 ∧ colorMean/length ≤ 1-τ*(p-F)/4 := by
  have hgap : 0 ≤ τ*(p-F)/2 := by positivity [sub_nonneg.mpr excess]
  have hMonotone := mul_le_mul_of_nonneg_right tau_le (sub_nonneg.mpr excess)
  constructor
  · have h := ratio_le_sub_of_gap (mean := headMean) positive lengthCap hgap (by nlinarith only [size,head,headBudget])
    linarith only [h]
  · have h := ratio_le_sub_of_gap (mean := colorMean) positive lengthCap hgap (by nlinarith only [size,color,colorBudget,hMonotone])
    linarith only [h]

/-- The increased heavy-source quota pays for discarded virtual proposals
and extra options, while retaining a deficit in both normalized loads. -/
theorem heavy_load_ratios {F p τ drop extra headErr colorErr length headMean colorMean : ℝ}
    (F0 : 0 ≤ F) (tau : 0 ≤ τ) (excess : F ≤ p) (drop0 : 0 ≤ drop)
    (positive : 0 < length) (lengthCap : length ≤ 2)
    (size : F*p+F*τ+2*drop ≤ length)
    (head : headMean ≤ F*p+drop+headErr) (color : colorMean ≤ F^2+drop+extra+colorErr)
    (headBudget : headErr ≤ F*τ/2) (colorBudget : extra+colorErr ≤ F*(p-F)/2) :
    headMean/length ≤ 1-F*τ/4 ∧ colorMean/length ≤ 1-F*(p-F)/4 := by
  have h1 : 0 ≤ F*τ/2 := by positivity
  have h2 : 0 ≤ F*(p-F)/2 := by positivity [sub_nonneg.mpr excess]
  have hMul := mul_nonneg F0 tau
  constructor
  · have h := ratio_le_sub_of_gap (mean := headMean) positive lengthCap h1 (by nlinarith only [size,head,headBudget,drop0])
    linarith only [h]
  · have h := ratio_le_sub_of_gap (mean := colorMean) positive lengthCap h2 (by nlinarith only [size,color,colorBudget,drop0,hMul])
    linarith only [h]

/-- Summing the per-source probability ratios and allowing concentration
error gives the usable initial load deficit. The exterior fraction pays
for artificial-neighbor terms in a color test. -/
theorem load_le_of_source_ratios {I : Type*} (sites : Finset I) (expected quota : I → ℝ)
    {D δ exterior realized : ℝ} (degree : 0 < D) (δsmall : δ ≤ 1/2)
    (outside : 0 ≤ exterior) (positive : ∀ i ∈ sites, 0 < quota i)
    (ratio : ∀ i ∈ sites, expected i / (2*quota i/D) ≤ 1-δ)
    (count : 2*(sites.card:ℝ)/D ≤ 1-exterior+δ/4)
    (concentration : realized ≤ (∑ i ∈ sites, expected i/quota i)+ exterior/4 + δ/4) :
    realized ≤ 1-δ/2 := by
  have d0 : 0 ≤ 2/D := by positivity
  have perSite : ∀ i ∈ sites, expected i/quota i ≤ (2/D)*(1-δ) := by
    intro i hi
    have eq : expected i/quota i = (2/D)*(expected i/(2*quota i/D)) := by
      field_simp [degree.ne', (positive i hi).ne']
    rw [eq]
    exact mul_le_mul_of_nonneg_left (ratio i hi) d0
  have total : (∑ i ∈ sites, expected i/quota i) ≤ (1-δ)*(2*(sites.card:ℝ)/D) := by
    calc
      _ ≤ ∑ _i ∈ sites, (2/D)*(1-δ) := Finset.sum_le_sum perSite
      _ = _ := by simp; ring
  have hCount := mul_le_mul_of_nonneg_left count (by linarith : 0 ≤ 1-δ)
  have hExterior := mul_le_mul_of_nonneg_right δsmall outside
  have hδ := sq_nonneg δ
  nlinarith only [concentration,total,hCount,hExterior,hδ,outside]

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (owner : Fin n → Option B)
    (ω : (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x)
    (absent : ∀ x, old.IsMissing x (missing x))

local notation "early" => startupSelection old R missing bits ω absent
local notation "table" => initialTable old R missing bits owner ω absent

def nonheavyQuota (F p τ loss error : ℝ) (D : ℕ) : ℕ :=
  ⌊(D:ℝ)/2*(F*(p-τ)-2*loss-error)⌋₊

def heavyQuota (F p τ drop : ℝ) (D : ℕ) : ℕ :=
  ⌈(D:ℝ)/2*(F*p+F*τ+2*drop)⌉₊

theorem nonheavyQuota_normalized_lb (F p τ loss error : ℝ) {D : ℕ} (d0 : 0 < D) :
    F*(p-τ)-2*loss-error-2/(D:ℝ) ≤ 2*(nonheavyQuota F p τ loss error D : ℝ)/(D:ℝ) := by
  have degree : 0 < (D:ℝ) := by exact_mod_cast d0
  have floor : (D:ℝ)/2*(F*(p-τ)-2*loss-error) < (nonheavyQuota F p τ loss error D : ℝ)+1 :=
    Nat.lt_floor_add_one _
  apply (le_div_iff₀ degree).mpr
  rw [sub_mul,div_mul_cancel₀ _ degree.ne']
  linarith only [floor]

theorem heavyQuota_normalized_lb (F p τ drop : ℝ) {D : ℕ} (d0 : 0 < D) :
    F*p+F*τ+2*drop ≤ 2*(heavyQuota F p τ drop D : ℝ)/(D:ℝ) := by
  have degree : 0 < (D:ℝ) := by exact_mod_cast d0
  have ceil : (D:ℝ)/2*(F*p+F*τ+2*drop) ≤ (heavyQuota F p τ drop D : ℝ) := Nat.le_ceil _
  apply (le_div_iff₀ degree).mpr
  linarith only [ceil]

theorem nonheavy_startup_row_lb (x : Fin n) (sparse : x ∈ R.sparse) (openRow : ¬ (early).Domain x)
    (nonheavy : R.heavyBlocks x = ∅)
    {F p τ loss error : ℝ} (margin : ℕ)
    (sizePositive : 0 ≤ (D:ℝ)/2*(F*(p-τ)-2*loss-error))
    (ordinaryCount : (D:ℝ)/2*(F*p) - (D:ℝ)/2*error ≤ (ordinaryOptions old R bits owner ω x).card -
      ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ) + (D:ℝ)/2*(F*τ))
    (marginCap : (margin : ℝ) ≤ (D:ℝ)*loss) :
    nonheavyQuota F p τ loss error D + margin ≤ ((table).row x).length := by
  let ordinary := ordinaryOptions old R bits owner ω x
  have ordinarySubset : ordinary ⊆ virtualOptions old R bits owner ω x := Finset.filter_subset _ _
  have hLoss := virtual_list_loss_le old R missing bits owner ω absent x ordinary ordinarySubset sparse openRow
  have artZero : (R.artificialNeighbors (G := G) x).card = 0 := by
    have h := R.artificialNeighbors_card_le (G := G) x 0 (by intro b hb; simp [nonheavy] at hb)
    simpa using h
  have banZero : (R.forbidden x).card = 0 := by simp [Restrictions.forbidden,nonheavy]
  rw [artZero,banZero,← initialTable_row_length_eq] at hLoss
  have lossReal : (ordinary.card : ℝ) ≤ (((table).row x).length : ℝ) +
      ((neutralBlockers old R missing bits ω x ordinary).card : ℝ) := by exact_mod_cast (by simpa using hLoss :
        ordinary.card ≤ ((table).row x).length+(neutralBlockers old R missing bits ω x ordinary).card)
  have quotaBound : (nonheavyQuota F p τ loss error D : ℝ) ≤ (D:ℝ)/2*(F*(p-τ)-2*loss-error) :=
    Nat.floor_le sizePositive
  have h : (nonheavyQuota F p τ loss error D : ℝ) + (margin : ℝ) ≤ ((table).row x).length := by
    change (ordinary.card : ℝ) ≤ _ at lossReal
    nlinarith only [ordinaryCount,marginCap,quotaBound,lossReal]
  exact_mod_cast h

/-- Heavy extra options supply the increase in quota after both neutral
loss terms, all bans, artificial adjacencies, and the narrow margin. -/
theorem heavy_startup_row_lb (x : Fin n) (sparse : x ∈ R.sparse) (openRow : ¬ (early).Domain x)
    {F p τ drop rate exterior loss : ℝ} (margin : ℕ)
    (F0 : 0 ≤ F) (Fle : F ≤ 1) (p0 : 0 ≤ p) (tau0 : 0 ≤ τ)
    (drop0 : 0 ≤ drop) (rate0 : 0 ≤ rate) (_loss0 : 0 ≤ loss)
    (rare : τ ≤ exterior/50) (extraScale : 50*(τ+drop+loss) ≤ rate*exterior)
    (other : ((R.forbidden x).card : ℝ) + ((R.artificialNeighbors (G := G) x).card : ℝ) ≤ (D:ℝ)*drop)
    (ordinary : (D:ℝ)/2*(F*(p-τ)-τ) ≤ (ordinaryOptions old R bits owner ω x).card -
      ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ))
    (extra : (2/25:ℝ)*rate*exterior*(D:ℝ) - rate*τ*(D:ℝ) - (D:ℝ)*τ/2 ≤ (extraOptions old R bits owner ω x).card -
      ((neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card : ℝ))
    (marginCap : (margin : ℝ) ≤ (D:ℝ)*loss) :
    heavyQuota F p τ drop D + margin ≤ ((table).row x).length := by
  have row := startup_row_count_lb old R missing bits owner ω absent x sparse openRow
  have realRow : ((ordinaryOptions old R bits owner ω x).card : ℝ) + ((extraOptions old R bits owner ω x).card : ℝ) ≤
      (((table).row x).length : ℝ) + ((R.forbidden x).card : ℝ) + ((R.artificialNeighbors (G := G) x).card : ℝ) +
      ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ) +
      ((neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card : ℝ) := by exact_mod_cast row
  have radius := mul_le_mul_of_nonneg_right rare (mul_nonneg rate0 (Nat.cast_nonneg (α := ℝ) D))
  have scale := mul_le_mul_of_nonneg_right extraScale (Nat.cast_nonneg (α := ℝ) D)
  have Fτ := mul_le_mul_of_nonneg_right Fle (mul_nonneg tau0 (Nat.cast_nonneg (α := ℝ) D))
  have actual : (D:ℝ)/2*(F*p+F*τ+2*drop) + (margin : ℝ) ≤ ((table).row x).length := by
    nlinarith only [other,ordinary,extra,realRow,radius,scale,Fτ,marginCap,
      mul_nonneg drop0 (Nat.cast_nonneg (α := ℝ) D),mul_nonneg _loss0 (Nat.cast_nonneg (α := ℝ) D),
      mul_nonneg tau0 (Nat.cast_nonneg (α := ℝ) D)]
  have hBase : 0 ≤ (D:ℝ)/2*(F*p+F*τ+2*drop) := by positivity
  have marginFits : margin ≤ ((table).row x).length := by exact_mod_cast le_trans (le_add_of_nonneg_left hBase) actual
  have ceilBound : heavyQuota F p τ drop D ≤ ((table).row x).length-margin := by
    unfold heavyQuota
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub marginFits]
    linarith only [actual]
  omega

end
end WeakTotalColoring.SparseStartup
