import WeakTotalColoringMathlib.SparseLoadQueryPlan
import WeakTotalColoringMathlib.SparseLoadLipschitz
import WeakTotalColoringMathlib.FiniteLipschitzExtension

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure FiniteProbability VirtualColoring GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)

inductive LoadStatistic (n D : Nat)
  | head (y : Fin n)
  | color (root : Fin n) (c : Fin (D+1))

namespace LoadStatistic

def sources : LoadStatistic n D → Finset (Fin n)
  | .head y => (headSites old R bits y).image Prod.fst
  | .color root c => (colorSites old R bits root c).image Prod.fst

def heads : LoadStatistic n D → Finset (Fin n)
  | .head _ => ∅
  | .color root c => (colorSites old R bits root c).image Prod.snd

def colors : LoadStatistic n D → Finset (Fin n×Fin (D+1))
  | .head y => headSites old R bits y
  | .color _ _ => ∅

def design (kind : LoadStatistic n D) : ExposureDesign n D :=
  loadExposureDesign (G := G) R missing (kind.sources old R bits) (kind.heads old R bits) (kind.colors old R bits)

def value (quota : Fin n → Nat) (a : OptionSample G bits D M P) : LoadStatistic n D → Rat
  | .head y => scaledHeadCharge old R missing bits a quota y
  | .color root c => scaledColorCharge old R missing bits a quota root c

variable {old R missing bits}

theorem sourceWidth (kind : LoadStatistic n D) (regular : G.Regular D)
    (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D) :
    (kind.sources old R bits).card≤2*D := by
  cases kind with
  | head y =>
    exact Finset.card_image_le.trans ((headSites_card_le_degree old R bits y).trans
      ((regular y).trans_le (by omega : D≤2*D)))
  | color root c =>
    exact Finset.card_image_le.trans ((colorSites_card_le old R bits root c).trans (augmented root))

theorem headWidth (kind : LoadStatistic n D)
    (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D) :
    (kind.design old R missing bits).heads.card≤2*D := by
  cases kind with
  | head _ => simp [design,heads,loadExposureDesign]
  | color root c =>
    exact Finset.card_image_le.trans ((colorSites_card_le old R bits root c).trans (augmented root))

theorem colorWidth (kind : LoadStatistic n D) (regular : G.Regular D)
    (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D) :
    (kind.design old R missing bits).colors.card≤4*D := by
  have sourcesBound := kind.sourceWidth (old := old) (bits := bits) regular augmented
  have base : (kind.colors old R bits).card≤2*D := by
    cases kind with
    | head y => exact (headSites_card_le_degree old R bits y).trans ((regular y).trans_le (by omega : D≤2*D))
    | color _ _ => simp [colors]
  exact (loadColors_card_le R missing _ _ _).trans ((Nat.add_le_add base sourcesBound).trans_eq (by ring))

theorem directWidth (kind : LoadStatistic n D) (regular : G.Regular D)
    (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D) (K : Nat)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card≤K) :
    (kind.design old R missing bits).direct.card≤2*D*(K+1) :=
  (loadDirect_card_le R missing _ _ _ K cap).trans (Nat.mul_le_mul_right _ (kind.sourceWidth regular augmented))

theorem multiplicity (kind : LoadStatistic n D) (K : Nat)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card≤K) (c : Fin (D+1)) :
    colorMultiplicity (kind.design old R missing bits) c≤K+1 := by
  cases kind with
  | head y => exact headLoad_colorMultiplicity_le old R missing bits y c K cap
  | color r label => exact (colorLoad_colorMultiplicity_le old R missing bits r label c K cap).trans (Nat.le_succ _)

theorem abs_bound (kind : LoadStatistic n D) (a : OptionSample G bits D M P) (quota : Fin n → Nat)
    (Dpos : 0<D) (regular : G.Regular D)
    (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D)
    (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x) :
    |kind.value old R missing bits quota a|≤(60*D:Nat) := by
  cases kind with
  | head y =>
    exact scaledCharge_bound _ Prod.fst (fun t => sparseHeadCharge old R missing bits a t.1 t.2) quota Dpos
      ((headSites_card_le_degree old R bits y).trans ((regular y).trans_le (by omega : D≤2*D)))
      (fun t ht => quotaLower t.1 (Finset.mem_filter.mp ht).2.1)
      (fun t _ => (sparseHeadCharge_le_two old R missing bits a t.1 t.2).trans (by omega))
  | color root c =>
    exact scaledCharge_bound _ Prod.fst (fun t => colorCharge old R missing bits a t.1 c t.2) quota Dpos
      ((colorSites_card_le old R bits root c).trans (augmented root))
      (fun t ht => quotaLower t.1 (Finset.mem_filter.mp ht).2.1)
      (fun t _ => sparseColorCharge_le_three old R missing bits a t.1 c t.2)

theorem change (kind : LoadStatistic n D) (a b : OptionSample G bits D M P) (quota : Fin n → Nat)
    (Dpos : 0<D) (K J : Nat) (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card≤K)
    (goodA : (kind.design old R missing bits).Good old bits (optionRawProjection bits) (D*J) J a)
    (goodB : (kind.design old R missing bits).Good old bits (optionRawProjection bits) (D*J) J b) :
    |kind.value old R missing bits quota a-kind.value old R missing bits quota b|≤
      (30*loadChangeCount K J:Nat)*hammingDistance a b := by
  cases kind with
  | head y => exact scaledHeadCharge_change old R missing bits a b quota y Dpos K J quotaLower cap goodA goodB
  | color root c => exact scaledColorCharge_change old R missing bits a b quota root c Dpos K J quotaLower cap goodA goodB

theorem agrees (kind : LoadStatistic n D) (a b : OptionSample G bits D M P) (quota : Fin n → Nat)
    (first : (kind.design old R missing bits).PrimaryAgreement old bits (optionRawProjection bits) a b)
    (second : (kind.design old R missing bits).SecondaryAgreement old bits (optionRawProjection bits) a b)
    (third : ArtificialAgreement old R bits (kind.sources old R bits) a b) :
    kind.value old R missing bits quota b = kind.value old R missing bits quota a := by
  cases kind with
  | head y =>
    unfold value scaledHeadCharge
    exact Finset.sum_congr rfl (fun t ht => by
      rw [sparseHeadCharge_agrees old R missing bits a b y first second third t ht])
  | color root c =>
    unfold value scaledColorCharge
    exact Finset.sum_congr rfl (fun t ht => by
      rw [sparseColorCharge_agrees old R missing bits a b root c first second third t ht])

end LoadStatistic

variable (trials : Trials (OptionCoordinate G bits D M P))

set_option maxHeartbeats 1000000 in
/-- Both load statistics are concentrated using an adaptive plan with three passes. -/
theorem loadStatistic_abs_tail (kind : LoadStatistic n D) (quota : Fin n → Nat) (Dpos : 0<D)
    (regular : G.Regular D) (augmented : ∀ x, (R.sourceGraph G).degree x≤2*D)
    (added : ∀ x, (R.artificialNeighbors (G := G) x).card≤D) (K J : Nat)
    (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card≤K)
    {ρ : Rat} (rho0 : 0≤ρ)
    (head : ∀ i y, (trials i).mass (headQuery bits (optionRawProjection bits) y i)≤ρ)
    (colors : ∀ i c, (trials i).mass (fun w => decide (drawnColor old bits i (optionRawProjection bits i w)=c))≤ρ)
    (budget z t : ℝ) (budget0 : 0<budget) (z0 : 0<z) (t0 : 0<t)
    (enough : (8:ℝ)*(2*D*((K:ℝ)+1)+(8*D+(D:ℝ)*J*2)*((D:ℝ)*(ρ:ℝ)))≤budget) :
    let Q := independentTrials trials
    let good (a : OptionSample G bits D M P) :=
      (kind.design old R missing bits).Good old bits (optionRawProjection bits) (D*J) J a
    let θ := Q.toReal.mass (fun a => ¬good a)
    let X := kind.value old R missing bits quota
    let L : ℝ := ((30*loadChangeCount K J:Nat):ℝ)
    Q.toReal.mass (fun a =>
      z+2*(60*(D:ℝ))*(θ+t)≤|(X a:ℝ)-(Q.expectation X:ℝ)|) ≤
      2*Real.exp (-(z^2)/(2*(L^2*budget+L*z)))+θ/t+θ := by
  let Q := independentTrials trials
  let A := loadPlan old R missing bits (kind.sources old R bits) (kind.heads old R bits) (kind.colors old R bits) trials
  let design := kind.design old R missing bits
  let good (a : OptionSample G bits D M P) := design.Good old bits (optionRawProjection bits) (D*J) J a
  let supportedGood (a : OptionSample G bits D M P) := good a ∧
    ∃ w : Rat, (a,w) ∈ Q.support ∧ 0<w
  let X : OptionSample G bits D M P → Rat := kind.value old R missing bits quota
  have law : A.law=Q := loadPlan_law old R missing bits _ _ _ trials
  have determines (a : OptionSample G bits D M P) (ha : supportedGood a) (b : OptionSample G bits D M P)
      (_ : supportedGood b) (passes : transcriptEvent (A.terminalTranscript a) b=true) : X b=X a := by
    obtain ⟨w,member,positive⟩ := ha.2
    change transcriptEvent ((loadPlan old R missing bits _ _ _ trials).terminalTranscript a) b=true at passes
    rw [loadPlan_terminal old R missing bits _ _ _ trials a member positive] at passes
    obtain ⟨first,second,third⟩ := loadHistory_reads old R missing bits _ _ _ trials a b passes
    exact kind.agrees a b quota first second third
  have cost := design.primary_mass_sum_le old bits (optionRawProjection bits) trials
    (fun i => (regular i).le) rho0 head colors
  have headWidth := kind.headWidth (old := old) (missing := missing) (bits := bits) augmented
  have colorWidth := kind.colorWidth (old := old) (missing := missing) (bits := bits) regular augmented
  have directWidth := kind.directWidth (old := old) (bits := bits) regular augmented K cap
  have sourceWidth := kind.sourceWidth (old := old) (bits := bits) regular augmented
  have rateNonneg : 0≤(D:Rat)*ρ := by positivity
  have firstCost : (∑ i, (trials i).mass (design.primaryTest old bits (optionRawProjection bits) i)) ≤
      ((2*D*(K+1):Nat):Rat)+((6*D:Nat):Rat)*((D:Rat)*ρ) := by
    refine cost.trans (add_le_add (Nat.cast_le.mpr directWidth) (mul_le_mul_of_nonneg_right ?_ rateNonneg))
    have w := Nat.add_le_add headWidth colorWidth
    change design.heads.card+design.colors.card ≤ _ at w
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (w.trans_eq (by ring))
  have budgetH : A.law.toReal.AlmostSure (fun a => supportedGood a → (A.hitBudget a:ℝ)≤budget) := by
    rw [law,almostSure_toReal]
    intro row listed weight okay
    have h := loadPlan_hitBudget old R missing bits (kind.sources old R bits) (kind.heads old R bits)
      (kind.colors old R bits) trials row.1 listed weight
    have second := competition_mass_sum_le old bits (optionRawProjection bits) trials
      (fun i => (regular i).le) rho0 head colors (design.candidates old bits (optionRawProjection bits) row.1) row.1
    have h₂ : (∑ i, (trials i).mass (design.secondTest old bits (optionRawProjection bits) row.1 i)) ≤
        ((D*J:Nat):Rat)*(2*(D:Rat)*ρ) := second.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr okay.1.1) (by positivity))
    have h₃ := (artificial_mass_sum_le old R bits _ trials row.1 D rho0 added colors).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sourceWidth) rateNonneg)
    have add := h.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left firstCost (by norm_num))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
    have hReal := (Rat.cast_le (K := ℝ)).mpr add
    change (A.hitBudget row.1:ℝ)≤_ at hReal
    refine le_trans ?_ enough
    push_cast at hReal
    exact hReal.trans_eq (by ring)
  have ratePos : (0:Rat)<((30*loadChangeCount K J:Nat):Rat) := by
    exact_mod_cast (show 0<30*loadChangeCount K J by unfold loadChangeCount; positivity)
  have tail := A.statistic_abs_tail X supportedGood (60*D:Nat) (30*loadChangeCount K J:Nat)
    (by positivity) ratePos (fun a _ _ => kind.abs_bound a.1 quota Dpos regular augmented quotaLower)
    (fun a ha b hb => kind.change a b quota Dpos K J quotaLower cap ha.1 hb.1)
    determines budget z t budget0 z0 t0 budgetH
  have badEq : A.law.toReal.mass (fun ω => ¬supportedGood ω) = Q.toReal.mass (fun ω => ¬good ω) := by
    rw [law]
    unfold RealFiniteProbability.mass
    apply Q.toReal.expectation_congr_of_almostSure
    rw [almostSure_toReal]
    intro row support positive
    have yes : ∃ w : Rat, (row.1,w) ∈ Q.support ∧ 0<w := ⟨row.2,support,positive⟩
    simp [supportedGood,yes]
  dsimp only at tail ⊢
  rw [badEq,law] at tail
  simpa only [good,design,X,Q,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using tail

end
end WeakTotalColoring.SparseStartup
