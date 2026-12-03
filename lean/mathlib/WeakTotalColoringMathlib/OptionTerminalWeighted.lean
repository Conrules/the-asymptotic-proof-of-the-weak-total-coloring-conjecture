import WeakTotalColoringMathlib.OptionScoreThresholds
import WeakTotalColoringMathlib.OptionScoreEntropy
import WeakTotalColoringMathlib.OptionScopeGeometry
import WeakTotalColoringMathlib.OptionWeightedMass

namespace WeakTotalColoring.OptionTable

open scoped Classical BigOperators
noncomputable section

universe u
variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def readsScoreBucket (bucket : Finset A.Id) (x : Fin n) : Prop :=
  ∃ e ∈ bucket, A.source e = x

def terminalScoreCharge (bucket : Finset A.Id) (count : Nat) (x : Fin n) : ℚ :=
  ∑ s ∈ (A.bucketAtoms bucket count).filter (fun s => x ∈ A.atomRead s), A.atomWeight s

theorem terminalScoreCharge_zero (bucket : Finset A.Id) (count : Nat) (x : Fin n)
    (notReads : ¬A.readsScoreBucket bucket x) : A.terminalScoreCharge bucket count x = 0 := by
  unfold terminalScoreCharge
  have empty : (A.bucketAtoms bucket count).filter (fun s => x ∈ A.atomRead s) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s mem
    obtain ⟨h,read⟩ := Finset.mem_filter.mp mem
    obtain ⟨e,em,source⟩ := Finset.mem_image.mp read
    exact notReads ⟨e,((A.mem_bucketAtoms bucket count s).mp h).1 em,source⟩
  rw [empty, Finset.sum_empty]

theorem terminalScoreCharge_le_half_power (bucket : Finset A.Id) (count k : Nat)
    (k0 : 0 < k) (minimum : k+1 ≤ count) (x : Fin n)
    (small : (2*Real.exp 1*(A.bucketMass bucket : ℝ))/((count-1 : Nat) : ℝ) ≤ 1/2) :
    (A.terminalScoreCharge bucket count x : ℝ) ≤ 2*(1/2 : ℝ)^k := by
  by_cases reads : A.readsScoreBucket bucket x
  · have nonempty : bucket.Nonempty := by
      obtain ⟨e,em,_⟩ := reads
      exact ⟨e,em⟩
    let j := count-1
    have j0 : 0 < j := by dsimp [j]; omega
    have countEq : count = j+1 := by dsimp [j]; omega
    have h := A.bucket_atom_budget_le_small_ratio bucket j j0 nonempty x
    let ratio := (2*Real.exp 1*(A.bucketMass bucket : ℝ))/(j : ℝ)
    have ratio0 : 0 ≤ ratio := by
      have h0 : (0 : ℝ) ≤ (A.bucketMass bucket : ℝ) := by
        exact_mod_cast (A.bucketMass_pos bucket nonempty).le
      dsimp [ratio]
      positivity
    have rate : ratio^j ≤ (1/2 : ℝ)^k := (pow_le_pow_left₀ ratio0 small _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ j by dsimp [j]; omega))
    rw [countEq]
    exact h.trans (mul_le_mul_of_nonneg_left rate (by norm_num))
  · rw [A.terminalScoreCharge_zero bucket count x reads]
    simpa only [Rat.cast_zero] using (show (0 : ℝ) ≤ 2*(1/2 : ℝ)^k by positivity)

theorem dyadicScoreBucket_index (coefficient : A.Id → Nat) (e : A.Id) (j : Nat)
    (mem : e ∈ A.dyadicScoreBucket coefficient j) :
    0 < coefficient e ∧ j = (coefficient e).log2 := by
  obtain ⟨lower,upper⟩ := (Finset.mem_filter.mp mem).2
  have positive : 0 < coefficient e := (pow_pos (by decide : 0 < (2 : Nat)) _).trans_le lower
  have lo := (Nat.le_log2 positive.ne').mpr lower
  have hi := (Nat.log2_lt positive.ne').mpr upper
  exact ⟨positive,by omega⟩

theorem dyadicScoreBucket_mass_le (coefficient : A.Id → Nat) (j : Nat) :
    (2 : ℚ)^j*A.bucketMass (A.dyadicScoreBucket coefficient j) ≤
      A.weightedOptionMass (fun e => (coefficient e : ℚ)) := by
  let S := A.dyadicScoreBucket coefficient j
  unfold bucketMass weightedOptionMass
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun e h => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => by unfold weight; positivity))
  have lower := (Finset.mem_filter.mp h).2.1
  have : (2 : ℚ)^j ≤ (coefficient e : ℚ) := by exact_mod_cast lower
  exact mul_le_mul_of_nonneg_right this (by unfold weight; positivity)

def scoreBandsAt {I : Type u} (T : Finset I) (bands : I → Finset Nat)
    (coefficient : I → A.Id → Nat) (x : Fin n) : Finset (Σ _ : I, Nat) :=
  (T.sigma bands).filter (fun j => A.readsScoreBucket (A.dyadicScoreBucket (coefficient j.1) j.2) x)

theorem scoreBandsAt_card_le {I : Type u} (T : Finset I) (bands : I → Finset Nat)
    (coefficient : I → A.Id → Nat) {D multiplicity : Nat} (dG : ∀ x, G.degree x ≤ D)
    (uses : ∀ e, (T.filter (fun t => 0 < coefficient t e)).card ≤ multiplicity) (x : Fin n) :
    (A.scoreBandsAt T bands coefficient x).card ≤ D*multiplicity := by
  let options := A.sourceOptions x
  let touches := fun e => (T.filter (fun t => 0 < coefficient t e)).image
    (fun t => (⟨t,(coefficient t e).log2⟩ : Σ _ : I,Nat))
  let cover := options.biUnion touches
  have sub : A.scoreBandsAt T bands coefficient x ⊆ cover := by
    rintro ⟨t,j⟩ mem
    obtain ⟨tm,read⟩ := Finset.mem_filter.mp mem
    obtain ⟨e,band,source⟩ := read
    obtain ⟨positive,idx⟩ := A.dyadicScoreBucket_index (coefficient t) e j band
    refine Finset.mem_biUnion.mpr ⟨e,A.mem_sourceOptions.mpr source,?_⟩
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp tm).1,positive⟩,by rw [idx]⟩
  have localCard (e : A.Id) : (touches e).card ≤ multiplicity := by
    calc
      _ ≤ (T.filter (fun t => 0 < coefficient t e)).card := Finset.card_image_le
      _ ≤ _ := uses e
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => localCard e)).trans
    (Nat.mul_le_mul_right _ ((A.sourceOptions_card_le_degree x).trans (dG x))))

/-- The terminal choice satisfies all dyadic score limits under a local
incidence bound and the exact conditioned atomic budget. -/
theorem exists_terminal_selection_with_numeric_scores (J : Graph (Fin n))
    (heads : ∀ h, A.headLoad h ≤ 3/50) (colors : ∀ x c, A.conflictLoad J x c ≤ 3/50)
    {I : Type u} (T : Finset I) (coefficient : I → A.Id → Nat) (bands : I → Finset Nat)
    (count : I → Nat → Nat) {D multiplicity k : Nat} (k0 : 0 < k)
    (dG : ∀ x, G.degree x ≤ D)
    (uses : ∀ e, (T.filter (fun t => 0 < coefficient t e)).card ≤ multiplicity)
    (minimum : ∀ t ∈ T, ∀ j ∈ bands t, k+1 ≤ count t j)
    (cover : ∀ t ∈ T, ∀ e, 0 < coefficient t e → (coefficient t e).log2 ∈ bands t)
    (ratio : ∀ t ∈ T, ∀ j ∈ bands t,
      (2*Real.exp 1*(A.bucketMass (A.dyadicScoreBucket (coefficient t) j) : ℝ))/((count t j-1 : Nat) : ℝ) ≤ 1/2)
    (budget : (D : ℝ)*multiplicity*(2*(1/2 : ℝ)^k) ≤ 1/100) :
    ∃ choice : A.Outcome, A.CompatibleSelection J choice ∧
      ∀ t ∈ T, A.selectedScore choice (coefficient t) ≤ ∑ j ∈ bands t, (count t j-1)*(2^(j+1)-1) := by
  apply A.exists_terminal_selection_with_scores J heads colors T coefficient bands count
    (fun t tm j jm => (Nat.zero_lt_succ k).trans_le (minimum t tm j jm)) cover
  intro x
  let score := fun j : Σ _ : I,Nat => A.terminalScoreCharge (A.dyadicScoreBucket (coefficient j.1) j.2) (count j.1 j.2) x
  let relevant := A.scoreBandsAt T bands coefficient x
  have exactSum :
      (∑ t ∈ T, ∑ j ∈ bands t, A.terminalScoreCharge (A.dyadicScoreBucket (coefficient t) j) (count t j) x) =
        ∑ j ∈ relevant, score j := by
    calc
      _ = ∑ j ∈ T.sigma bands, score j := (Finset.sum_sigma T bands score).symm
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j jm absent
        exact A.terminalScoreCharge_zero _ _ x (fun h => absent (Finset.mem_filter.mpr ⟨jm,h⟩))
  change (∑ t ∈ T, ∑ j ∈ bands t, A.terminalScoreCharge (A.dyadicScoreBucket (coefficient t) j) (count t j) x) ≤ _
  rw [exactSum]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  calc
    _ ≤ ∑ _j ∈ relevant, (2*(1/2 : ℝ)^k) := by
      apply Finset.sum_le_sum
      intro j jm
      obtain ⟨mt,mj⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp jm).1
      exact A.terminalScoreCharge_le_half_power _ _ k k0 (minimum j.1 mt j.2 mj) x (ratio j.1 mt j.2 mj)
    _ = (relevant.card : ℝ)*(2*(1/2 : ℝ)^k) := by simp
    _ ≤ (D : ℝ)*multiplicity*(2*(1/2 : ℝ)^k) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.scoreBandsAt_card_le T bands coefficient dG uses x) (by positivity)
    _ ≤ _ := budget

end

end WeakTotalColoring.OptionTable
