import WeakTotalColoringMathlib.SparseStartupRowChecks
import WeakTotalColoringMathlib.SparseStartupNumerics

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open FiniteProbability VirtualColoring GraphFinsets PointChoices

theorem ordinary_mean_margin {d ordinarySites neutralSites F p τ cutError missingError ordinaryError neutralError
    ordinaryMean neutralMean error z : ℝ}
    (ordinaryLower : d/2-cutError ≤ ordinarySites) (ordinaryUpper : ordinarySites ≤ d)
    (neutralUpper : neutralSites ≤ d/2+cutError+missingError) (neutralCap : neutralSites ≤ d)
    (Fp0 : 0 ≤ F*p) (Fp1 : F*p ≤ 1) (Fτ0 : 0 ≤ F*τ) (Fτ1 : F*τ ≤ 1)
    (cut0 : 0 ≤ cutError) (miss0 : 0 ≤ missingError)
    (ordinaryError0 : 0 ≤ ordinaryError) (neutralError0 : 0 ≤ neutralError)
    (ordinary : ordinarySites*(F*p-ordinaryError) ≤ ordinaryMean)
    (neutral : neutralMean ≤ neutralSites*(F*τ+neutralError))
    (margin : d*(ordinaryError+neutralError)+2*cutError+missingError+4*z ≤ d/2*error) :
    d/2*(F*(p-τ)-error)+4*z ≤ ordinaryMean-neutralMean := by
  have a := mul_le_mul_of_nonneg_right ordinaryLower Fp0
  have b := mul_le_mul_of_nonneg_right neutralUpper Fτ0
  have c := mul_le_mul_of_nonneg_right Fp1 cut0
  have e := mul_le_mul_of_nonneg_right Fτ1 (add_nonneg cut0 miss0)
  have g := mul_le_mul_of_nonneg_right ordinaryUpper ordinaryError0
  have h := mul_le_mul_of_nonneg_right neutralCap neutralError0
  linarith only [a,b,c,e,g,h,ordinary,neutral,margin]

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (law : FiniteProbability (OptionSample G bits D M P)) (x : Fin n)
variable (absent : ∀ u, old.IsMissing u (missing u))

set_option hygiene false in
local notation "mean" => rowMean old R missing bits owner law x

/-- The measured lists meet the manuscript's fixed quotas once the
pointwise row checks and the deterministic margins hold. -/
theorem rowChecks_quota_lower {rate : Rat} {z F p τ drop exterior loss δ : ℝ}
    (margin : Nat) {ω : OptionSample G bits D M P}
    (checks : RowChecks old R missing bits owner law x rate z ω)
    (sparse : x ∈ R.sparse) (openRow : ¬ (startupSelection old R missing bits ω absent).Domain x)
    (rate0 : 0 ≤ rate) (rate1 : rate ≤ 1) (z0 : 0 ≤ z)
    (F0 : 0 ≤ F) (F1 : F ≤ 1) (p0 : 0 ≤ p) (τ0 : 0 ≤ τ) (drop0 : 0 ≤ drop)
    (loss0 : 0 ≤ loss) (δsmall : δ ≤ τ)
    (ordinary : (D : ℝ)/2*(F*(p-τ)-δ)+4*z ≤ mean .ordinary-mean .ordinaryNeutralCharge)
    (positive : R.heavyBlocks x = ∅ → 0 ≤ (D : ℝ)/2*(F*(p-τ)-2*loss-δ))
    (extra : (R.heavyBlocks x).Nonempty → (2/25 : ℝ)*exterior*(D : ℝ) ≤ mean .extraBeforeCoins)
    (neutral : mean .extraNeutralBeforeCoins ≤ τ*(D : ℝ))
    (extraError : 6*z ≤ (D : ℝ)*τ/2)
    (rare : (R.heavyBlocks x).Nonempty → τ ≤ exterior/50)
    (rateCap : (R.heavyBlocks x).Nonempty → 50*(τ+drop+loss) ≤ (rate : ℝ)*exterior)
    (other : (R.heavyBlocks x).Nonempty →
      ((R.forbidden x).card : ℝ)+((R.artificialNeighbors (G := G) x).card : ℝ) ≤ (D : ℝ)*drop)
    (marginCap : (margin : ℝ) ≤ (D : ℝ)*loss) :
    (if R.heavyBlocks x = ∅ then nonheavyQuota F p τ loss δ D else heavyQuota F p τ drop D)+margin ≤
      ((initialTable old R missing bits owner ω absent).row x).length := by
  have ordinaryGap := checks.ordinary_gap
  have ordinaryMeasured :
      (D : ℝ)/2*(F*(p-τ)-δ) ≤
        ((ordinaryOptions old R bits owner ω x).card : ℝ) -
          ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ) := by
    linarith only [ordinary,ordinaryGap]
  by_cases nonheavy : R.heavyBlocks x = ∅
  · rw [if_pos nonheavy]
    exact nonheavy_startup_row_lb old R missing bits owner ω absent x sparse openRow nonheavy margin
      (positive nonheavy) (by linarith only [ordinaryMeasured]) marginCap
  · rw [if_neg nonheavy]
    have heavy : (R.heavyBlocks x).Nonempty := Finset.nonempty_iff_ne_empty.mpr nonheavy
    have extraGap := RowChecks.extra_gap old R missing bits owner law x checks heavy z0 rate0 rate1
    have rateNonneg : 0 ≤ (rate : ℝ) := by exact_mod_cast rate0
    have lighter := mul_le_mul_of_nonneg_left δsmall (div_nonneg (Nat.cast_nonneg (α := ℝ) D) (by norm_num : (0:ℝ)≤2))
    have added := mul_le_mul_of_nonneg_left (sub_le_sub (extra heavy) neutral) rateNonneg
    refine heavy_startup_row_lb old R missing bits owner ω absent x sparse openRow margin
      F0 F1 p0 τ0 drop0 rateNonneg loss0 (rare heavy) (rateCap heavy) (other heavy) ?_ ?_ marginCap
    · linarith only [ordinaryMeasured,lighter]
    · linarith only [extraGap,added,extraError]

end
end WeakTotalColoring.SparseStartup
