import WeakTotalColoringMathlib.VirtualQuietPairFailure

namespace WeakTotalColoring.VirtualColoring

open RealFiniteProbability FiniteProbability
open scoped Classical

noncomputable section

variable {n M : Nat} {G : Graph (Fin n)} (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive

theorem jointError_and_left_le (A B C : ((x : Fin n) → RawDraw G bits M x) → Prop) :
    jointError bits nonempty timePositive (fun ω => A ω ∧ B ω) C ≤
      jointError bits nonempty timePositive A (fun ω => B ω ∧ C ω) +
      jointError bits nonempty timePositive B C +
      jointError bits nonempty timePositive A B := by
  let p := (law).mass A
  let r := (law).mass C
  let bp := (law).mass B
  let ab := (law).mass (fun ω => A ω ∧ B ω)
  let bc := (law).mass (fun ω => B ω ∧ C ω)
  let abc := (law).mass (fun ω => A ω ∧ B ω ∧ C ω)
  have p01 : 0 ≤ p ∧ p ≤ 1 := mass_interval _ _
  have r01 : 0 ≤ r ∧ r ≤ 1 := mass_interval _ _
  unfold jointError
  simp only [and_assoc]
  change |abc - ab*r| ≤ |abc - p*bc| + |bc - bp*r| + |ab - p*bp|
  have middle : |p*bc - p*bp*r| ≤ |bc - bp*r| := by
    rw [show p*bc - p*bp*r = p*(bc-bp*r) by ring, abs_mul, abs_of_nonneg p01.1]
    exact mul_le_of_le_one_left (abs_nonneg _) p01.2
  have last : |p*bp*r-ab*r| ≤ |ab-p*bp| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg r01.1, abs_sub_comm (p*bp)]
    exact mul_le_of_le_one_right (abs_nonneg _) r01.2
  linarith only [abs_sub_le abc (p*bc) (ab*r), abs_sub_le (p*bc) (p*bp*r) (ab*r), middle, last]

end

end WeakTotalColoring.VirtualColoring

namespace WeakTotalColoring.SparseStartup

open FiniteProbability RealFiniteProbability VirtualColoring
open scoped Classical

noncomputable section

universe u v

variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
    (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D) (missing : Fin n → Fin (D+1))
    (bits : Fin n → Bool) (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
    (priorityPositive : 0 < P) {E : Fin n → Type v}
    (extra : (x : Fin n) → FiniteProbability (E x)) (target : Rat) (nonnegative : 0 ≤ target)

local notation "rawLaw" => proposalLaw bits nonempty timePositive
local notation "rawTrials" => FiniteProbability.independentTrials (rowTrials bits nonempty timePositive)
local notation "startup" =>
  FiniteProbability.independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative)

/-- A calibrated neutral assignment approximately separates from the
absence of a prescribed retained neighboring color, with the quiet-pair
covariance charged as the remaining term. -/
theorem assignedNeutral_colorQuiet_joint_error {x : Fin n} (sparse : x ∈ R.sparse)
    (nonheavy : R.heavyBlocks x = ∅) (c : Fin (D+1))
    (calibrates : target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x)
    (regular : G.Regular D) {cutErr κ : ℝ} (balance : CutBalance old bits cutErr)
    (largeD : 16 ≤ D) (slack : cutErr ≤ (D : ℝ)/4)
    (quietPair : jointError bits nonempty timePositive
      (neighborColorQuiet old bits x (missing x)) (neighborColorQuiet old bits x c) ≤ κ) :
    |(startup).toReal.mass (fun ω => assignedNeutral old R missing bits x ω = true ∧
        neighborColorQuiet old bits x c (fun w => (ω w).1.1)) -
      (target:ℝ)*(rawLaw).mass (neighborColorQuiet old bits x c)| ≤ κ+3516/(D:ℝ) := by
  let Bx := fun raw : (w : Fin n) → RawDraw G bits M w => ¬ retainedAt old bits raw x
  let Nm := neighborColorQuiet (M := M) old bits x (missing x)
  let Nc := neighborColorQuiet (M := M) old bits x c
  let test := fun raw => decide (Nc raw)
  let eligible := neutralEligibleEvent (M := M) old R missing bits x
  let good := fun raw => Bx raw ∧ Nm raw
  have hGood : (fun raw => eligible raw = true) = good := by
    funext raw
    exact propext (neutralEligibleEvent_eq_failure_quiet old R missing bits sparse nonheavy raw)
  have hAnd : (fun raw => (eligible raw && test raw) = true) = fun raw => good raw ∧ Nc raw := by
    funext raw
    simp only [Bool.and_eq_true,test,decide_eq_true_eq,congrFun hGood raw]
  have hQuiet : (fun ω : (w : Fin n) → StartupDraw G bits M P E w =>
        (assignedNeutral old R missing bits x ω && test (fun w => (ω w).1.1)) = true) =
      fun ω => assignedNeutral old R missing bits x ω = true ∧ Nc (fun w => (ω w).1.1) := by
    funext ω
    simp only [Bool.and_eq_true,test,decide_eq_true_eq]
  have main := jointError_and_left_le bits nonempty timePositive Bx Nm Nc
  have pairFail := colorQuiet_pair_failureCovariance_bound old bits nonempty timePositive
    regular balance largeD slack x x x (missing x) c
  have oneFail := colorQuiet_failureCovariance_bound old bits nonempty timePositive regular balance largeD slack x x (missing x)
  rw [jointError_comm bits nonempty timePositive (fun ω => Nm ω ∧ Nc ω) Bx] at pairFail
  rw [jointError_comm bits nonempty timePositive Nm Bx] at oneFail
  have rawBound : |((rawTrials).mass (fun raw => eligible raw && test raw) : ℝ) -
      ((rawTrials).mass eligible : ℝ)*(rawLaw).mass Nc| ≤ κ+3516/(D:ℝ) := by
    rw [← mass_toReal (rawTrials) (fun raw => eligible raw && test raw),
      ← mass_toReal (rawTrials) eligible,hAnd,hGood,← proposalLaw_mass_eq_toReal,← proposalLaw_mass_eq_toReal]
    change jointError bits nonempty timePositive good Nc ≤ _
    calc
      _ ≤ jointError bits nonempty timePositive Bx (fun raw => Nm raw ∧ Nc raw) +
          jointError bits nonempty timePositive Nm Nc + jointError bits nonempty timePositive Bx Nm := main
      _ ≤ 2344/(D:ℝ)+κ+1172/(D:ℝ) := add_le_add (add_le_add pairFail quietPair) oneFail
      _ = _ := by ring
  change |(startup).toReal.mass (fun ω => assignedNeutral old R missing bits x ω = true ∧
       Nc (fun w => (ω w).1.1)) - (target:ℝ)*(rawLaw).mass Nc| ≤ _
  rw [← hQuiet,mass_toReal]
  exact assignedNeutral_and_raw_mass_error old R missing bits nonempty timePositive priorityPositive
    extra target nonnegative x test ((rawLaw).mass Nc) _ calibrates rawBound

end

end WeakTotalColoring.SparseStartup
