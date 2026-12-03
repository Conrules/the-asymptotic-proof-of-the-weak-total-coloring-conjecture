import WeakTotalColoringMathlib.VirtualHeadJoint
import WeakTotalColoringMathlib.Section5VirtualModel

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive

/-- The actual proposal law gives the joint failure/empty-head comparison
in Section 5 with an explicit error, for all tested vertex-head pairs. -/
theorem failure_empty_joint_limit_error
    (regular : G.Regular D) {E : ℝ} (balance : CutBalance old bits E)
    (largeD : 8 ≤ D) (largeM : 4 ≤ M) (e0 : 0 ≤ E) (slack : E ≤ (D:ℝ)/4) (x y : Fin n) :
    |(law).mass (fun ω => ¬ retainedAt old bits ω x ∧ ¬ headUsed old bits ω y) - failureLimit^2| ≤
      105*E/D + 974/(D:ℝ) + 50/(M:ℝ) := by
  have degree : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have marg (w : Fin n) : 1/((crossingHeads G bits w).length:ℝ) ≤ 4/(D:ℝ) :=
    (reciprocal_palette_bounds degree slack (balance.crossing w)).2.1
  have joint := failure_empty_joint_error old bits nonempty timePositive x y (fun w => (regular w).le)
    (by positivity : 0 ≤ 4/(D:ℝ)) marg
  have const : 4/(D:ℝ)+(D:ℝ)*(4/(D:ℝ))*(8*(4/(D:ℝ))+8*(D:ℝ)*(4/(D:ℝ))^2) = 644/(D:ℝ) := by
    field_simp [degree.ne']
    ring
  rw [const] at joint
  let fail (ω : (w : Fin n) → RawDraw G bits M w) := ¬ retainedAt old bits ω x
  let empty (ω : (w : Fin n) → RawDraw G bits M w) := ¬ headUsed old bits ω y
  let A := (law).mass fail
  let B := (law).mass empty
  have compl (event : ((w : Fin n) → RawDraw G bits M w) → Prop) :
      (law).mass (fun ω => ¬ event ω) = 1-(law).mass event := by
    rw [proposalLaw_mass_eq_toReal,proposalLaw_mass_eq_toReal]
    exact real_mass_compl _ _
  have failureRate : |A-failureLimit| ≤ 20*E/D + 66/(D:ℝ) + 10/(M:ℝ) := by
    change |(law).mass (fun ω => ¬ retainedAt old bits ω x)-failureLimit| ≤ _
    rw [compl,failureLimit,show 1-(law).mass (retainedAt old bits · x)-(1-retentionLimit) =
      -((law).mass (retainedAt old bits · x)-retentionLimit) by ring,abs_neg]
    exact retainedAt_marginal_error old bits nonempty timePositive regular balance largeD largeM e0 slack x
  have emptyRate : |B-failureLimit| ≤ 85*E/D + 264/(D:ℝ) + 40/(M:ℝ) := by
    change |(law).mass (fun ω => ¬ headUsed old bits ω y)-failureLimit| ≤ _
    rw [compl,failureLimit,show 1-(law).mass (headUsed old bits · y)-(1-retentionLimit) =
      -((law).mass (headUsed old bits · y)-retentionLimit) by ring,abs_neg]
    exact headUsed_marginal_error old bits nonempty timePositive regular balance largeD largeM e0 slack y
  have limit : 0 ≤ failureLimit ∧ failureLimit ≤ 1 := by
    unfold failureLimit retentionLimit
    have upper : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact ⟨by linarith [Real.exp_pos (-2)],by linarith⟩
  have product : |A*B-failureLimit^2| ≤ |A-failureLimit|+|B-failureLimit| := by
    have hA : 0 ≤ A ∧ A ≤ 1 := mass_interval _ _
    rw [show A*B-failureLimit^2 = (A-failureLimit)*failureLimit+A*(B-failureLimit) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg limit.1,abs_of_nonneg hA.1]
    exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left limit.2 (abs_nonneg _))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA.2 (abs_nonneg _))
  calc
    _ ≤ |(law).mass (fun ω => fail ω ∧ empty ω)-A*B| + |A*B-failureLimit^2| := abs_sub_le _ _ _
    _ ≤ 644/(D:ℝ) + (|A-failureLimit|+|B-failureLimit|) := add_le_add joint product
    _ ≤ 644/(D:ℝ) + ((20*E/D + 66/(D:ℝ) + 10/(M:ℝ))+(85*E/D + 264/(D:ℝ) + 40/(M:ℝ))) :=
      add_le_add_right (add_le_add failureRate emptyRate) _
    _ = _ := by ring

end
end WeakTotalColoring.VirtualColoring
