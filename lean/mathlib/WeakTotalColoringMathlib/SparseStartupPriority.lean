import WeakTotalColoringMathlib.SparseStartupLaw
import Mathlib.Algebra.Order.Ring.Pow

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D P : ℕ} {G : Graph (Fin n)} (missing : Fin n → Fin (D+1)) (positive : 0 < P)

/-- Finite independent priorities give each vertex a probability of order
one over its same-missing neighborhood to win the priority comparison.
The lower bound counts only strict wins. -/
theorem neutralFirst_mass_lower (x : Fin n) (K : ℕ)
    (few : ((neighbors G x).filter (fun y => missing y = missing x)).card ≤ K)
    (grid : 4*(K+1) ≤ P) :
    (1:ℝ)/(8*((K:ℝ)+1)) ≤
      ((FiniteProbability.independentTrials (fun _ : Fin n => uniformFin P positive)).mass
        (neutralFirstEvent (G := G) missing (P := P) x) : ℝ) := by
  let rivals := (neighbors G x).filter (fun y => missing y = missing x)
  let divisor := 2*(K+1)
  let cut := P/divisor
  let r : ℝ := (cut:ℝ)/P
  have divisorPos : 0 < divisor := by dsimp [divisor]; omega
  have cutPos : 0 < cut := Nat.div_pos (by dsimp [divisor]; omega) divisorPos
  have cutLe : cut ≤ P := Nat.div_le_self _ _
  have notRival : x ∉ rivals := by
    intro h
    exact G.adj_ne ((mem_neighbors G x x).mp (Finset.mem_filter.mp h).1) rfl
  have productUpper : divisor*cut ≤ P := Nat.mul_div_le _ _
  have productLower : P ≤ 4*(K+1)*cut := by
    calc
      P = P % divisor + divisor*cut := (Nat.mod_add_div _ _).symm
      _ ≤ divisor + divisor*cut := Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt _ divisorPos)) _
      _ ≤ divisor*cut + divisor*cut := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ cutPos) _
      _ = _ := by unfold divisor; ring
  have P0 : 0 < (P:ℝ) := by exact_mod_cast positive
  have κ0 : 0 < (K:ℝ)+1 := by positivity
  have lower : 1/(4*((K:ℝ)+1)) ≤ r := by
    apply (div_le_div_iff₀ (by positivity) P0).mpr
    have h : (P:ℝ) ≤ 4*((K:ℝ)+1)*(cut:ℝ) := by exact_mod_cast productLower
    linarith only [h]
  have upper : r ≤ 1/(2*((K:ℝ)+1)) := by
    apply (div_le_div_iff₀ P0 (by positivity)).mpr
    have h : 2*((K:ℝ)+1)*(cut:ℝ) ≤ (P:ℝ) := by exact_mod_cast productUpper
    linarith only [h]
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have r1 : r ≤ 1 := (div_le_one P0).mpr (by exact_mod_cast cutLe)
  let trial (_ : Fin n) := uniformFin P positive
  let Q := (FiniteProbability.independentTrials trial).toReal
  let small (y : Fin n) (v : Fin P) : Prop :=
    if y = x then v.val < cut else if y ∈ rivals then cut ≤ v.val else True
  have implies (a : Fin n → Fin P) (smallAll : ∀ y, small y (a y)) :
      NeutralFirst (G := G) missing a x := by
    intro y adj color
    have hx : (a x).val < cut := by simpa only [small,if_pos rfl] using smallAll x
    have hy : y ∈ rivals := Finset.mem_filter.mpr ⟨(mem_neighbors G x y).mpr adj,color.symm⟩
    have hi : cut ≤ (a y).val := by simpa only [small,if_neg (G.adj_ne adj).symm,if_pos hy] using smallAll y
    exact .inl (hx.trans_le hi)
  have eventProb : Q.mass (fun a => ∀ y, small y (a y)) =
      ∏ y, (trial y).toReal.mass (small y) := by
    change (FiniteProbability.independentTrials trial).toReal.expectation _ = _
    rw [expectation_toReal_independentTrials]
    exact mass_all_coordinates (fun y => (trial y).toReal) small
  let term (y : Fin n) := (trial y).toReal.mass (small y)
  have termX : term x = r := by
    change (trial x).toReal.mass (small x) = _
    have eq : small x = (fun t => t.val < cut) := by funext t; simp [small]
    rw [eq]
    exact uniformFin_mass_initial _ positive _ cutLe
  have termY (y : Fin n) (hy : y ∈ rivals) : term y = 1-r := by
    have different : y ≠ x := fun h => notRival (h ▸ hy)
    have eq : small y = fun t => ¬ t.val < cut := by
      funext t
      simp [small,different,hy]
    change (trial y).toReal.mass (small y) = _
    rw [eq,real_mass_compl,uniformFin_mass_initial _ positive _ cutLe]
  have outside : ∀ y ∉ insert x rivals, term y = 1 := by
    intro y outside
    have different : y ≠ x := fun same => outside (Finset.mem_insert.mpr (.inl same))
    have notListed : y ∉ rivals := fun yes => outside (Finset.mem_insert.mpr (.inr yes))
    have eq : small y = (fun _ => True) := by funext t; simp [small,different,notListed]
    change (trial y).toReal.mass (small y) = _
    rw [eq,real_mass_true]
  have probability : Q.mass (fun a => ∀ y, small y (a y)) = r*(1-r)^rivals.card := by
    rw [eventProb]
    change (∏ y, term y) = _
    rw [← Finset.prod_subset (Finset.subset_univ _) (fun y _ no => outside y no),
      Finset.prod_insert notRival,termX]
    rw [show (∏ y ∈ rivals, term y) = ∏ _y ∈ rivals, (1-r) from Finset.prod_congr rfl termY]
    simp
  have rivalReal : (rivals.card : ℝ) ≤ K := by exact_mod_cast few
  have pairBound : (rivals.card : ℝ)*r ≤ 1/2 := by
    calc
      _ ≤ (K:ℝ)*r := mul_le_mul_of_nonneg_right rivalReal r0
      _ ≤ (K:ℝ)*(1/(2*((K:ℝ)+1))) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc,mul_one]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [κ0]
  have polyBound : 1/2 ≤ (1-r)^rivals.card := by
    have bernoulli := one_add_mul_le_pow (by linarith : -(2:ℝ) ≤ -r) rivals.card
    rw [← sub_eq_add_neg] at bernoulli
    linarith only [bernoulli,pairBound]
  have lowerProb : (1:ℝ)/(8*((K:ℝ)+1)) ≤ r*(1-r)^rivals.card := by
    calc
      _ = (1/(4*((K:ℝ)+1)))*(1/2) := by field_simp [κ0.ne']; ring
      _ ≤ r*(1/2) := mul_le_mul_of_nonneg_right lower (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left polyBound r0
  rw [show ((FiniteProbability.independentTrials trial).mass (neutralFirstEvent (G := G) missing x) : ℝ) =
    Q.mass (fun a => NeutralFirst (G := G) missing a x) from (real_mass_as_rat _ _).symm]
  rw [← probability] at lowerProb
  exact lowerProb.trans (Q.mass_mono_of_event_imp implies)

universe u
open VirtualColoring

variable {B : Type u} {M : ℕ} (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
    (bits : Fin n → Bool) (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

theorem beforeThinningMass_lower_of_eligible (x : Fin n) (K : ℕ) (lower : ℝ) (lower0 : 0 ≤ lower)
    (few : ((neighbors G x).filter (fun y => missing y = missing x)).card ≤ K)
    (grid : 4*(K+1) ≤ P)
    (eligible : lower ≤ ((FiniteProbability.independentTrials (rowTrials bits nonempty timePositive)).mass
      (neutralEligibleEvent old R missing bits x) : ℝ)) :
    lower/(8*((K:ℝ)+1)) ≤ (beforeThinningMass old R missing bits nonempty timePositive positive x : ℝ) := by
  have first := neutralFirst_mass_lower (G := G) missing positive x K few grid
  rw [beforeThinningMass,Rat.cast_mul,div_eq_mul_inv]
  exact mul_le_mul eligible (by simpa only [one_div] using first) (by positivity) (lower0.trans eligible)

/-- A lower bound on virtual eligibility and the priority grid bound give
an explicit upper bound for the calibrated independent thinning coin. -/
theorem thinningProbability_le_of_eligible (x : Fin n) (K : ℕ) (lower : ℝ) (lowerPos : 0 < lower)
    (few : ((neighbors G x).filter (fun y => missing y = missing x)).card ≤ K) (grid : 4*(K+1) ≤ P)
    (eligible : lower ≤ ((FiniteProbability.independentTrials (rowTrials bits nonempty timePositive)).mass
      (neutralEligibleEvent old R missing bits x) : ℝ))
    (target : Rat) (nonnegative : 0 ≤ target) :
    (thinningProbability old R missing bits nonempty timePositive positive target x : ℝ) ≤
      (target:ℝ)*(8*((K:ℝ)+1))/lower := by
  have bound := beforeThinningMass_lower_of_eligible missing positive old R bits nonempty timePositive x K lower
    lowerPos.le few grid eligible
  unfold thinningProbability
  rw [Rat.cast_min,Rat.cast_one,Rat.cast_div]
  refine (min_le_right _ _).trans ?_
  have h := div_le_div_of_nonneg_left (by exact_mod_cast nonnegative : (0:ℝ) ≤ (target:ℝ))
    (by positivity : 0 < lower/(8*((K:ℝ)+1))) bound
  refine h.trans_eq ?_
  field_simp [lowerPos.ne']

end
end WeakTotalColoring.SparseStartup
