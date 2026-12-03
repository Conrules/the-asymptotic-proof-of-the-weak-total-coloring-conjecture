import Mathlib.Analysis.Complex.ExponentialBounds
import WeakTotalColoringMathlib.VirtualQuietJointRates
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (live : ∀ x, 0 < (crossingHeads G bits x).length) (m : 0 < M)

private theorem exp_neg_six_fifths_ge : (16/55 : ℝ) ≤ Real.exp (-(6/5 : ℝ)) := by
  have first : Real.exp 1 ≤ 11/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have second : Real.exp (1/5 : ℝ) ≤ 5/4 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have upper : Real.exp (6/5 : ℝ) ≤ 55/16 := by
    rw [show (6/5 : ℝ) = 1+1/5 by norm_num, Real.exp_add]
    exact (mul_le_mul first second (by positivity) (by positivity)).trans_eq (by norm_num)
  rw [Real.exp_neg, ← one_div, show (16/55 : ℝ) = 1/(55/16) by norm_num]
  exact div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) upper

private theorem exp_smallMark_le {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1/10) :
    Real.exp (-(10/9 : ℝ)*q) ≤ 1-q := by
  rw [show -(10/9 : ℝ)*q = -((10/9 : ℝ)*q) by ring, Real.exp_neg, ← one_div]
  have h := Real.add_one_le_exp ((10/9 : ℝ)*q)
  have r : 0 ≤ 1-q := by linarith only [q1]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ (1-q)*((10/9 : ℝ)*q+1) := by
      have gain := mul_nonneg q0 (show 0 ≤ (1/10 : ℝ)-q by linarith only [q1])
      nlinarith only [gain]
    _ ≤ _ := mul_le_mul_of_nonneg_left h r

/-- Dropping the retention filter gives a product lower bound for the
probability that no neighbor retains a specified color. -/
theorem neighborColorQuiet_mass_lower_of_cutBalance {E : ℝ} (balance : CutBalance old bits E)
    (large : 32 ≤ D) (slack : E ≤ (D : ℝ)/1000) (x : Fin n) (c : Fin (D+1)) :
    (16/55 : ℝ) ≤ (proposalLaw bits live m).mass (neighborColorQuiet old bits x c) := by
  let trial := fun i => (rowTrials bits live m i).toReal
  let arrives (i : Fin n) (a : RawDraw G bits M i) := G.Adj x i ∧ drawnColor old bits i a = c
  let q := fun i => (trial i).mass (arrives i)
  let sites := neighboringColorSites old bits x c
  have d0 : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have d32 : (32 : ℝ) ≤ D := by exact_mod_cast large
  have q0 (i : Fin n) : 0 ≤ q i := mass_nonneg _ _
  have crosses (i : Fin n) : (499/1000 : ℝ)*(D : ℝ) ≤ (crossingHeads G bits i).length := by
    linarith only [(abs_le.mp (balance.crossing i)).1,slack]
  have qcap (i : Fin n) : q i ≤ (21/10 : ℝ)/(D : ℝ) := by
    have hi : (0 : ℝ) < (crossingHeads G bits i).length := by exact_mod_cast live i
    calc
      _ ≤ (trial i).mass (fun a => drawnColor old bits i a = c) :=
        mass_mono_of_event_imp _ (fun _ h => h.2)
      _ ≤ 1/((crossingHeads G bits i).length : ℝ) := rowTrial_color_mass_le old bits live m i c
      _ ≤ _ := by
        apply (div_le_div_iff₀ hi d0).mpr
        linarith only [crosses i,d0]
  have qsmall (i : Fin n) : q i ≤ 1/10 := (qcap i).trans
    ((div_le_iff₀ d0).mpr (by linarith only [d32]))
  have qzero (i : Fin n) (outside : i ∉ sites) : q i = 0 := by
    have none (a : RawDraw G bits M i) : ¬ arrives i a := by
      intro h
      apply outside
      have cross := ((mem_crossingHeads bits i _).mp (drawnHead_mem bits i a)).2
      exact (mem_neighboringColorSites old bits x i c).mpr
        ⟨h.1, drawnHead bits i a, h.2 ▸ drawnCell old bits i a, cross⟩
    have eq : arrives i = fun _ => False := funext fun a => propext (iff_false_intro (none a))
    change (trial i).mass (arrives i) = 0
    rw [eq,mass_const,if_false]
  have card : (sites.card : ℝ) ≤ (501/1000 : ℝ)*(D : ℝ) := by
    linarith only [(abs_le.mp (balance.color x c)).2,slack]
  have qsum : (∑ i, q i) ≤ 27/25 := by
    calc
      _ = ∑ i, if i ∈ sites then q i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ sites
        · simp [h]
        · simp [h,qzero i h]
      _ = ∑ i ∈ sites, q i := by simp
      _ ≤ ∑ _ ∈ sites, (21/10 : ℝ)/(D:ℝ) := Finset.sum_le_sum fun i _ => qcap i
      _ = (sites.card : ℝ)*((21/10 : ℝ)/(D:ℝ)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ d0).mpr
        nlinarith only [card,d0]
  have siteEq (i : Fin n) : (trial i).mass (fun a => ¬ arrives i a) = 1-q i :=
    FiniteProbability.real_mass_compl (rowTrials bits live m i) (arrives i)
  have product : (proposalLaw bits live m).mass (fun raw => ∀ i, ¬ arrives i (raw i)) = ∏ i, (1-q i) := by
    change (RealFiniteProbability.independentTrials trial).mass (fun raw => ∀ i, ¬ arrives i (raw i)) = _
    rw [mass_all_coordinates trial (fun i a => ¬ arrives i a)]
    simp only [siteEq]
  calc
    _ ≤ Real.exp (-(6/5 : ℝ)) := exp_neg_six_fifths_ge
    _ ≤ Real.exp (∑ i, -(10/9 : ℝ)*q i) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      linarith only [qsum]
    _ = ∏ i, Real.exp (-(10/9 : ℝ)*q i) := Real.exp_sum Finset.univ (fun i : Fin n => -(10/9 : ℝ)*q i)
    _ ≤ ∏ i, (1-q i) := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
      (fun i _ => exp_smallMark_le (q0 i) (qsmall i))
    _ ≤ _ := by
      rw [← product]
      apply mass_mono_of_event_imp
      intro raw h y adjacent _ cEq
      exact h y ⟨adjacent,cEq⟩

end

end WeakTotalColoring.VirtualColoring

namespace WeakTotalColoring.SparseStartup

open scoped Classical
open FiniteProbability RealFiniteProbability VirtualColoring

noncomputable section

universe u

variable {B : Type u} {n D M : Nat} {G : Graph (Fin n)}
    (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
    (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (live : ∀ x, 0 < (crossingHeads G bits x).length) (m : 0 < M)

/-- At a sparse nonheavy source, the actual neutral eligibility event
has the uniform positive probability needed to calibrate its coin. -/
theorem neutralEligible_mass_lower_of_cutBalance (regular : G.Regular D) {E : ℝ}
    (balance : CutBalance old bits E) (large : 1000000 ≤ D) (grid : D ≤ M)
    (slack : E ≤ (D : ℝ)/1000) {x : Fin n} (sparse : x ∈ R.sparse) (nonheavy : R.heavyBlocks x = ∅) :
    (1/8 : ℝ) ≤ ((FiniteProbability.independentTrials (rowTrials bits live m)).mass
      (neutralEligibleEvent old R missing bits x) : ℝ) := by
  let law := proposalLaw bits live m
  let failed := fun raw : (i : Fin n) → RawDraw G bits M i => ¬ retainedAt old bits raw x
  let quiet := neighborColorQuiet (M := M) old bits x (missing x)
  have e0 : 0 ≤ E := (abs_nonneg _).trans (balance.crossing x)
  have d : (1000000 : ℝ) ≤ D := by exact_mod_cast large
  have d0 : 0 < (D : ℝ) := by linarith only [d]
  have dr : (D : ℝ) ≤ M := by exact_mod_cast grid
  have sl : E ≤ (D : ℝ)/4 := by linarith only [slack,d0]
  have failApprox := failure_marginal_limit_error old bits live m regular balance (by omega) (by omega) e0 sl x
  have rate1 : 20*E/(D:ℝ) ≤ 1/50 := (div_le_iff₀ d0).mpr (by linarith only [slack])
  have rate2 : (66 : ℝ)/(D:ℝ)+(10 : ℝ)/(M:ℝ) ≤ 1/100 := by
    calc
      _ ≤ (66 : ℝ)/(D:ℝ)+(10 : ℝ)/(D:ℝ) := add_le_add_right (div_le_div_of_nonneg_left (by norm_num) d0 dr) _
      _ = (76 : ℝ)/(D:ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ d0).mpr (by linarith only [d])
  have base : (1/2 : ℝ) ≤ failureLimit := by
    unfold failureLimit retentionLimit
    linarith only [Real.exp_pos (-2)]
  have failLower : (47/100 : ℝ) ≤ law.mass failed := by
    change |law.mass failed - failureLimit| ≤ _ at failApprox
    linarith only [(abs_le.mp failApprox).1,rate1,rate2,base]
  have quietLower : (16/55 : ℝ) ≤ law.mass quiet :=
    neighborColorQuiet_mass_lower_of_cutBalance old bits live m balance (by omega) slack x (missing x)
  have covariance := colorQuiet_failureCovariance_bound old bits live m regular balance (by omega) sl x x (missing x)
  have small : (1172 : ℝ)/(D:ℝ) ≤ 1/100 := (div_le_iff₀ d0).mpr (by linarith only [d])
  have product : (16/55 : ℝ)*(47/100 : ℝ) ≤ law.mass quiet * law.mass failed :=
    mul_le_mul quietLower failLower (by norm_num) (mass_nonneg _ _)
  change |law.mass (fun raw => quiet raw ∧ failed raw) - law.mass quiet * law.mass failed| ≤ _ at covariance
  have shape : (fun raw => neutralEligibleEvent old R missing bits x raw = true) =
      fun raw => quiet raw ∧ failed raw := by
    funext raw
    exact propext ((neutralEligibleEvent_eq_failure_quiet old R missing bits sparse nonheavy raw).trans and_comm)
  rw [← mass_toReal, shape, ← proposalLaw_mass_eq_toReal bits live m]
  change (1/8 : ℝ) ≤ law.mass _
  linarith only [(abs_le.mp covariance).1,small,product]

end

end WeakTotalColoring.SparseStartup
