import WeakTotalColoringMathlib.SparseLoadTailScales
import WeakTotalColoringMathlib.SparseStartupNumerics
import WeakTotalColoringMathlib.Theorem18SparsePlanConstruction

namespace WeakTotalColoring.SparseStartup

open FiniteProbability VirtualColoring
open scoped Classical BigOperators
noncomputable section

universe u v

theorem weightedLoad_mean_le {Ω : Type u} {X : Type v} {D : Nat} (Q : FiniteProbability Ω)
    (terms : Finset X) (quota : X → Nat) (charge : X → Ω → Nat)
    {δ : ℝ} (Dpos : 0<D) (_δ0 : 0≤δ) (δ1 : δ≤1)
    (positive : ∀ x ∈ terms, 0<quota x)
    (width : 2*(terms.card:ℝ)≤(D:ℝ)*(1+δ/4))
    (ratios : ∀ x ∈ terms,
      Q.toReal.expectation (fun a => (charge x a:ℝ))/(2*(quota x:ℝ)/(D:ℝ))≤1-δ) :
    ((Q.expectation (fun a => ∑ x ∈ terms, (D:Rat)/(quota x:Rat)*(charge x a:Rat)) : Rat):ℝ) ≤
      (D:ℝ)*(1-3*δ/4) := by
  have d0 : (0:ℝ)<D := by exact_mod_cast Dpos
  have nonnegative : 0≤1-δ := sub_nonneg.mpr δ1
  rw [← expectation_toReal]
  have cast (a : Ω) : ((∑ x ∈ terms, (D:Rat)/(quota x:Rat)*(charge x a:Rat):Rat):ℝ) =
      ∑ x ∈ terms, (D:ℝ)/(quota x:ℝ)*(charge x a:ℝ) := by
    push_cast [Rat.cast_sum]
    rfl
  simp only [cast]
  rw [RealFiniteProbability.expectation_finset_sum]
  calc
    _ ≤ ∑ _ ∈ terms, 2*(1-δ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [RealFiniteProbability.expectation_mul]
      have quotaPos : (0:ℝ)<quota x := by exact_mod_cast positive x hx
      have eq : (D:ℝ)/(quota x:ℝ)*Q.toReal.expectation (fun a => (charge x a:ℝ)) =
          2*(Q.toReal.expectation (fun a => (charge x a:ℝ))/(2*(quota x:ℝ)/(D:ℝ))) := by
        field_simp
      rw [eq]
      exact mul_le_mul_of_nonneg_left (ratios x hx) (by norm_num)
    _ = 2*(terms.card:ℝ)*(1-δ) := by simp; ring
    _ ≤ ((D:ℝ)*(1+δ/4))*(1-δ) := mul_le_mul_of_nonneg_right width nonnegative
    _ ≤ _ := by
      have h := mul_nonneg d0.le (sq_nonneg δ)
      nlinarith only [h]

variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (Q : FiniteProbability (OptionSample G bits D M P))
variable (quota : Fin n → Nat)

theorem headLoad_mean_le (y : Fin n) {δ : ℝ} (Dpos : 0<D) (δ0 : 0≤δ) (δ1 : δ≤1)
    (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x)
    (width : 2*((headSites old R bits y).card:ℝ)≤(D:ℝ)*(1+δ/4))
    (ratios : ∀ xc ∈ headSites old R bits y,
      Q.toReal.expectation (fun a => (sparseHeadCharge old R missing bits a xc.1 xc.2:ℝ))/
        (2*(quota xc.1:ℝ)/(D:ℝ))≤1-δ) :
    (Q.expectation (fun a => scaledHeadCharge old R missing bits a quota y):ℝ)≤(D:ℝ)*(1-3*δ/4) :=
  weightedLoad_mean_le Q (headSites old R bits y) (fun t => quota t.1) (fun t a =>
    sparseHeadCharge old R missing bits a t.1 t.2) Dpos δ0 δ1
    (fun t ht => by have q := quotaLower t.1 (Finset.mem_filter.mp ht).2.1; omega)
    width ratios

theorem colorLoad_mean_le (root : Fin n) (c : Fin (D+1)) {δ : ℝ} (Dpos : 0<D) (δ0 : 0≤δ) (δ1 : δ≤1)
    (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x)
    (width : 2*((colorSites old R bits root c).card:ℝ)≤(D:ℝ)*(1+δ/4))
    (ratios : ∀ xy ∈ colorSites old R bits root c,
      Q.toReal.expectation (fun a => (colorCharge old R missing bits a xy.1 c xy.2:ℝ))/
        (2*(quota xy.1:ℝ)/(D:ℝ))≤1-δ) :
    (Q.expectation (fun a => scaledColorCharge old R missing bits a quota root c):ℝ)≤(D:ℝ)*(1-3*δ/4) :=
  weightedLoad_mean_le Q (colorSites old R bits root c) (fun t => quota t.1) (fun t a =>
    colorCharge old R missing bits a t.1 c t.2) Dpos δ0 δ1
    (fun t ht => by have q := quotaLower t.1 (Finset.mem_filter.mp ht).2.1; omega)
    width ratios

theorem initialLoad_mass_of_deviation (test : OptionSample G bits D M P → Bool)
    (X : OptionSample G bits D M P → Rat) {slack : Rat} {δ z error : ℝ}
    (slackBound : (slack:ℝ)≤δ/2) (room : 2*z≤(D:ℝ)*δ/4)
    (mean : (Q.expectation X:ℝ)≤(D:ℝ)*(1-3*δ/4))
    (testImplies : ∀ a, test a=true → (D:Rat)*(1-slack)≤X a)
    (tail : Q.toReal.mass (fun a => 2*z≤|(X a:ℝ)-(Q.expectation X:ℝ)|)≤error) :
    (Q.mass test:ℝ)≤error := by
  rw [← mass_toReal]
  refine (Q.toReal.mass_mono_of_event_imp ?_).trans tail
  intro a yes
  have value : (D:ℝ)*(1-(slack:ℝ))≤(X a:ℝ) := by exact_mod_cast testImplies a yes
  have h := mul_le_mul_of_nonneg_left slackBound (Nat.cast_nonneg (α := ℝ) D)
  exact (show 2*z≤(X a:ℝ)-(Q.expectation X:ℝ) by nlinarith only [room,mean,value,h]).trans (le_abs_self _)

variable (absent : ∀ x, old.IsMissing x (missing x)) (owner : Fin n → Option B) (margin : Fin n → Nat)

theorem initialHeadLoad_mass_of_deviation (y : Fin n) {slack : Rat} {δ z error : ℝ}
    (slackBound : (slack:ℝ)≤δ/2) (room : 2*z≤(D:ℝ)*δ/4)
    (mean : (Q.expectation (fun a => scaledHeadCharge old R missing bits a quota y):ℝ)≤(D:ℝ)*(1-3*δ/4))
    (tail : Q.toReal.mass (fun a => 2*z≤
      |(scaledHeadCharge old R missing bits a quota y:ℝ)-
        (Q.expectation (fun b => scaledHeadCharge old R missing bits b quota y):ℝ)|)≤error) :
    (Q.mass (initialBad old R missing bits absent owner quota margin slack (y,some none)):ℝ)≤error := by
  refine initialLoad_mass_of_deviation bits Q _ _ slackBound room mean (fun a bad => ?_) tail
  have h := scaledHeadCharge_dominates old R missing bits a quota owner absent y
  have yes : 1-slack<(initialTable old R missing bits owner a absent).quotaHeadLoad quota y := of_decide_eq_true bad
  exact (mul_le_mul_of_nonneg_left yes.le (Nat.cast_nonneg (α := Rat) D)).trans h

theorem initialColorLoad_mass_of_deviation (root : Fin n) (c : Fin (D+1))
    {slack : Rat} {δ z error : ℝ} (slackBound : (slack:ℝ)≤δ/2) (room : 2*z≤(D:ℝ)*δ/4)
    (mean : (Q.expectation (fun a => scaledColorCharge old R missing bits a quota root c):ℝ)≤(D:ℝ)*(1-3*δ/4))
    (tail : Q.toReal.mass (fun a => 2*z≤
      |(scaledColorCharge old R missing bits a quota root c:ℝ)-
        (Q.expectation (fun b => scaledColorCharge old R missing bits b quota root c):ℝ)|)≤error) :
    (Q.mass (initialBad old R missing bits absent owner quota margin slack (root,some (some c))):ℝ)≤error := by
  refine initialLoad_mass_of_deviation bits Q _ _ slackBound room mean (fun a bad => ?_) tail
  have h := scaledColorCharge_dominates old R missing bits a quota owner absent root c
  have yes : 1-slack<(initialTable old R missing bits owner a absent).quotaConflictLoad quota
      (R.sourceGraph G) root c := of_decide_eq_true bad
  exact (mul_le_mul_of_nonneg_left yes.le (Nat.cast_nonneg (α := Rat) D)).trans h

end
end WeakTotalColoring.SparseStartup
