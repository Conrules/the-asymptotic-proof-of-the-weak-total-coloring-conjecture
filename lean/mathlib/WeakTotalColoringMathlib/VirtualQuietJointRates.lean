import WeakTotalColoringMathlib.SparseNeutralEmptyHead

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive

theorem quietCouplingError_at_inverse (large : 0 < D) :
    quietCouplingError D (4/(D:ℝ)) = 1168/(D:ℝ) := by
  have d : (D : ℝ) ≠ 0 := by exact_mod_cast large.ne'
  unfold quietCouplingError
  field_simp [d]
  ring

theorem failureQuietCouplingError_at_inverse (large : 0 < D) :
    failureQuietCouplingError D (4/(D:ℝ)) = 1448/(D:ℝ) := by
  have d : (D : ℝ) ≠ 0 := by exact_mod_cast large.ne'
  rw [failureQuietCouplingError,quietCouplingError_at_inverse large]
  field_simp [d]
  ring

theorem failure_marginal_limit_error (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (largeD : 8 ≤ D) (largeM : 4 ≤ M) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4) (x : Fin n) :
    |(law).mass (fun ω => ¬ retainedAt old bits ω x)-failureLimit| ≤
      20*E/D + 66/(D:ℝ) + 10/(M:ℝ) := by
  rw [proposalLaw_mass_eq_toReal,real_mass_compl,← proposalLaw_mass_eq_toReal,
    show 1-(law).mass (retainedAt old bits · x)-failureLimit = -((law).mass (retainedAt old bits · x)-retentionLimit) by
      unfold failureLimit; ring,abs_neg]
  exact retainedAt_marginal_error old bits nonempty timePositive regular balance largeD largeM e0 slack x

theorem emptyHead_marginal_limit_error (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (largeD : 8 ≤ D) (largeM : 4 ≤ M) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4) (y : Fin n) :
    |(law).mass (fun ω => ¬ headUsed old bits ω y)-failureLimit| ≤
      85*E/D + 264/(D:ℝ) + 40/(M:ℝ) := by
  rw [proposalLaw_mass_eq_toReal,real_mass_compl,← proposalLaw_mass_eq_toReal,
    show 1-(law).mass (headUsed old bits · y)-failureLimit = -((law).mass (headUsed old bits · y)-retentionLimit) by
      unfold failureLimit; ring,abs_neg]
  exact headUsed_marginal_error old bits nonempty timePositive regular balance largeD largeM e0 slack y

theorem failureLimit_interval : 0 ≤ failureLimit ∧ failureLimit ≤ 1 := by
  unfold failureLimit retentionLimit
  have up : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact ⟨by linarith [Real.exp_pos (-2)],by linarith⟩

theorem jointLimit_error (a b : ((w : Fin n) → RawDraw G bits M w) → Prop)
    {A B ea eb ec : ℝ} (hA : 0 ≤ A ∧ A ≤ 1)
    (ha : |(law).mass a-A| ≤ ea) (hb : |(law).mass b-B| ≤ eb)
    (cov : jointError bits nonempty timePositive a b ≤ ec) :
    |(law).mass (fun ω => a ω ∧ b ω)-A*B| ≤ ec+ea+eb := by
  let joint := (law).mass (fun ω => a ω ∧ b ω)
  let pa := (law).mass a
  let pb := (law).mass b
  have pbI := mass_interval (law) b
  have product : |pa*pb-A*B| ≤ ea+eb := by
    rw [show pa*pb-A*B = (pa-A)*pb+A*(pb-B) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg pbI.1,abs_of_nonneg hA.1]
    exact add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) pbI.2).trans ha)
      ((mul_le_of_le_one_left (abs_nonneg _) hA.2).trans hb)
  exact (abs_sub_le joint (pa*pb) (A*B)).trans (by linarith only [show |joint-pa*pb| ≤ ec from cov,product])

theorem colorQuiet_failureCovariance_bound (regular : G.Regular D) {E : ℝ}
    (balance : CutBalance old bits E) (largeD : 16 ≤ D) (slack : E ≤ (D:ℝ)/4)
    (v x : Fin n) (c : Fin (D+1)) :
    jointError bits nonempty timePositive (neighborColorQuiet old bits v c) (fun ω => ¬ retainedAt old bits ω x) ≤
      1172/(D:ℝ) := by
  have size : (16 : ℝ) ≤ D := by exact_mod_cast largeD
  have d : 0 < (D:ℝ) := by linarith only [size]
  have small : 2 * (4/(D:ℝ)) ≤ 1/2 := by rw [← mul_div_assoc]; apply (div_le_iff₀ d).mpr; linarith only [size]
  have h := colorQuiet_failure_joint_error old bits nonempty timePositive (fun w => (regular w).le)
    (by positivity : 0 ≤ 4/(D:ℝ)) small
    (fun w => (reciprocal_palette_bounds d slack (balance.crossing w)).2.1) v x c
  rw [quietCouplingError_at_inverse (by omega)] at h
  exact h.trans (by ring_nf; exact le_rfl)

theorem colorQuiet_emptyHeadCovariance_bound (regular : G.Regular D) {E : ℝ}
    (balance : CutBalance old bits E) (largeD : 16 ≤ D) (slack : E ≤ (D:ℝ)/4)
    (v y : Fin n) (c : Fin (D+1)) :
    jointError bits nonempty timePositive (neighborColorQuiet old bits v c) (fun ω => ¬ headUsed old bits ω y) ≤
      4676/(D:ℝ) := by
  have size : (16 : ℝ) ≤ D := by exact_mod_cast largeD
  have d : 0 < (D:ℝ) := by linarith only [size]
  have small : 2 * (4/(D:ℝ)) ≤ 1/2 := by rw [← mul_div_assoc]; apply (div_le_iff₀ d).mpr; linarith only [size]
  have h := colorQuiet_emptyHead_joint_error old bits nonempty timePositive (fun w => (regular w).le)
    (by positivity : 0 ≤ 4/(D:ℝ)) small
    (fun w => (reciprocal_palette_bounds d slack (balance.crossing w)).2.1) v y c
  rw [quietCouplingError_at_inverse (by omega)] at h
  have same : 4/(D:ℝ)+(D:ℝ)*(4/(D:ℝ))*(1168/(D:ℝ)) = 4676/(D:ℝ) := by
    field_simp [d.ne']
    ring
  rwa [same] at h

end
end WeakTotalColoring.VirtualColoring
