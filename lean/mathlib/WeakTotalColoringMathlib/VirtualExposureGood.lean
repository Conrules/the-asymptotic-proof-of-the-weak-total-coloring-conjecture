import WeakTotalColoringMathlib.VirtualExposureCaps
import WeakTotalColoringMathlib.VirtualExposureBudget
import WeakTotalColoringMathlib.NibbleRoundExceptions

namespace WeakTotalColoring.VirtualColoring

open AdaptiveExposure FiniteProbability Talagrand.NibbleConcentration
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
variable {domain : Fin n → Type u} (raw : (i : Fin n) → domain i → RawDraw G bits M i)
variable (design : ExposureDesign n D)

def virtualExposureCap (D U : Nat) : Nat := 32*U*(1+(D.log2+1)^2)

def ExposureDesign.Good (candidateCap keyCap : Nat) (ω : Outcome domain) : Prop :=
  (design.candidates old bits raw ω).card ≤ candidateCap ∧
    ∀ k, (keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card ≤ keyCap

theorem primaryCandidateCount_tail (trials : Trials domain) (mean z : ℝ)
    (meanPos : 0 < mean) (zPos : 0 < z)
    (budget : ∑ i, ((trials i).mass (design.primaryTest old bits raw i):ℝ) ≤ mean) :
    ((independentTrials trials).toReal).mass (fun ω => mean+z ≤ ((design.candidates old bits raw ω).card:ℝ)) ≤
      Real.exp (-(z^2)/(2*(mean+z))) := by
  let val (i : Fin n) (a : domain i) : ℝ := if design.primaryTest old bits raw i a then 1 else 0
  have bounded (i : Fin n) : (trials i).toReal.AlmostSure (fun a => 0≤val i a ∧ val i a≤1) := by
    intro x _ _
    unfold val
    split <;> norm_num
  have means (i : Fin n) :
      (trials i).toReal.expectation (val i) = ((trials i).mass (design.primaryTest old bits raw i):ℝ) :=
    expectation_toReal_indicator _ _
  have tail := RealFiniteProbability.bounded_independent_sum_upper_tail (fun i => (trials i).toReal)
    val (by norm_num : (0:ℝ)<1) meanPos zPos bounded (by simpa only [means] using budget)
  have count (ω : Outcome domain) : (∑ i, val i (ω i)) = ((design.candidates old bits raw ω).card:ℝ) := by
    unfold val
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun selected : Finset (Fin n) => (selected.card:ℝ))
    ext x
    simp [ExposureDesign.mem_candidates,ExposureDesign.primaryTest]
  unfold RealFiniteProbability.mass at tail ⊢
  rw [expectation_toReal_independentTrials]
  simpa only [count,one_mul] using tail

private theorem virtual_cap_rate {D : Nat} (Dpos : 0<D) (exponent : Nat)
    (log : 4*exponent ≤ D.log2+1) (mean : ℝ) (meanOne : 1≤mean) :
    Real.exp (-((mean*((D.log2+1:Nat):ℝ)^2)^2)/
      (2*(mean+mean*((D.log2+1:Nat):ℝ)^2))) ≤ 1/(D:ℝ)^exponent := by
  let h : ℝ := ((D.log2+1:Nat):ℝ)
  let z := mean*h^2
  have h1 : 1≤h := by
    change (1:ℝ)≤((D.log2+1:Nat):ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le D.log2)
  have mean0 : 0<mean := by linarith only [meanOne]
  have z0 : 0<z := by dsimp [z]; positivity
  have mLe : mean≤z := by
    dsimp only [z]
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 : 1≤h^2) mean0.le]
  have h2 : h^2 ≤ z := by dsimp only [z]; nlinarith only [mul_le_mul_of_nonneg_right meanOne (sq_nonneg h)]
  have lower : h^2/4 ≤ z^2/(2*(mean+z)) := by
    calc
      _ ≤ z/4 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = z^2/(4*z) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [mLe])
  have base := binary_log_squared_exception_rate Dpos exponent log
  have step := Real.exp_le_exp.mpr (neg_le_neg lower)
  change Real.exp (-z^2/(2*(mean+z))) ≤ _
  rw [neg_div]
  exact step.trans (by simpa only [neg_div,Nat.cast_pow] using base)

theorem goodVirtualExposure_failure_mass (trials : Trials domain) (regular : G.Regular D)
    (Dpos : 0<D) (U exponent : Nat) (Upos : 0<U) (log : 4*exponent ≤ D.log2+1)
    (direct : design.direct.card ≤ D*U) (heads : design.heads.card ≤ D*U)
    (multiplicity : ∀ c, colorMultiplicity design c ≤ U)
    (budget : ∑ i, ((trials i).mass (design.primaryTest old bits raw i):ℝ) ≤ (32*D*U:Nat))
    (marginal : ∀ i k, (trials i).toReal.mass (coordinateKey old bits raw i k) ≤ 4/(D:ℝ)) :
    let K := virtualExposureCap D U
    ((independentTrials trials).toReal).mass (fun ω => ¬design.Good old bits raw (D*K) K ω) ≤
      (((testedProposalKeys (G := G) design).card+1:Nat):ℝ)/((D:ℝ)^exponent) := by
  let K := virtualExposureCap D U
  let T := (independentTrials trials).toReal
  let ell : ℝ := ((D.log2+1:Nat):ℝ)
  let m₁ : ℝ := (32*D*U:Nat)
  let m₂ : ℝ := (32*U:Nat)
  have dpos : (0:ℝ)<D := by exact_mod_cast Dpos
  have hp₁ : 1≤m₁ := by
    dsimp only [m₁]
    exact_mod_cast (Nat.succ_le_of_lt (show 0<32*D*U by positivity))
  have hp₂ : 1≤m₂ := by
    dsimp only [m₂]
    exact_mod_cast (Nat.succ_le_of_lt (show 0<32*U by positivity))
  have ellPos : 0<ell := by dsimp [ell]; positivity
  have h₁ : m₁+m₁*ell^2 = ((D*K:Nat):ℝ) := by
    dsimp [ell,m₁,K,virtualExposureCap]
    push_cast
    ring
  have h₂ : m₂+m₂*ell^2 = (K:ℝ) := by
    dsimp [ell,m₂,K,virtualExposureCap]
    push_cast
    ring
  have primary :
      T.mass (fun ω => D*K < (design.candidates old bits raw ω).card) ≤ 1/(D:ℝ)^exponent := by
    have bound := primaryCandidateCount_tail old bits raw design trials m₁ (m₁*ell^2)
      (by linarith only [hp₁]) (by positivity) budget
    refine (T.mass_mono_of_event_imp (second := fun ω => m₁+m₁*ell^2 ≤
      ((design.candidates old bits raw ω).card:ℝ)) ?_).trans
      (bound.trans (virtual_cap_rate Dpos exponent log m₁ hp₁))
    intro ω below
    rw [h₁]
    exact_mod_cast below.le
  have allowed : ((design.direct.card+design.heads.card+D*(U+1):Nat):ℝ)*(4/(D:ℝ)) ≤ m₂ := by
    have widths : design.direct.card+design.heads.card+D*(U+1) ≤ 4*D*U := by
      have mul : D*(U+1) ≤ D*(2*U) := Nat.mul_le_mul_left D (by omega)
      exact (Nat.add_le_add (Nat.add_le_add direct heads) mul).trans_eq (by ring)
    have widthsR : (((design.direct.card+design.heads.card+D*(U+1)):Nat):ℝ) ≤ ((4*D*U:Nat):ℝ) :=
      Nat.cast_le.mpr widths
    refine (mul_le_mul_of_nonneg_right widthsR (by positivity)).trans ?_
    have eq : ((4*D*U:Nat):ℝ)*(4/(D:ℝ)) = 16*(U:ℝ) := by
      push_cast
      field_simp <;> ring
    rw [eq]
    dsimp only [m₂]
    push_cast
    linarith only [show (0:ℝ) ≤ U by positivity]
  have keyRate := keyCaps_failure_mass old bits raw design (fun i => (trials i).toReal) regular U K
    multiplicity (4/(D:ℝ)) m₂ (m₂*ell^2) (by positivity) (by linarith only [hp₂])
    (by positivity) marginal allowed h₂.le
  have keys : T.mass (fun ω => ∃ k, K < (keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card) ≤
      ((testedProposalKeys (G := G) design).card:ℝ)*(1/(D:ℝ)^exponent) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (virtual_cap_rate Dpos exponent log m₂ hp₂) (by positivity))
    unfold RealFiniteProbability.mass at keyRate ⊢
    change ((independentTrials trials).toReal).expectation _ ≤ _
    rw [expectation_toReal_independentTrials]
    exact keyRate
  have unionBound := T.mass_or_le
    (fun ω => D*K < (design.candidates old bits raw ω).card)
    (fun ω => ∃ k, K < (keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card)
  refine (T.mass_mono_of_event_imp (second := fun ω => _ ∨ _) ?_).trans
    (unionBound.trans ((add_le_add primary keys).trans_eq ?_))
  · intro ω bad
    by_cases okay : (design.candidates old bits raw ω).card ≤ D*K
    · right
      unfold ExposureDesign.Good at bad
      push Not at bad
      exact bad okay
    · exact .inl (Nat.lt_of_not_ge okay)
  · push_cast
    ring

end
end WeakTotalColoring.VirtualColoring
