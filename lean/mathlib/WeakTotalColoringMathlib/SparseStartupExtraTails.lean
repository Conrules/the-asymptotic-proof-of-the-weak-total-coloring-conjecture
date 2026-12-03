import WeakTotalColoringMathlib.StartupCoinFactoring
import WeakTotalColoringMathlib.StartupWeightedCoins

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
variable (timePositive : 0 < M) (priorityPositive : 0 < P)
variable (target : Rat) (target0 : 0 ≤ target)
variable (rate : Fin n → Rat) (rate0 : ∀ x, 0 ≤ rate x) (rate1 : ∀ x, rate x ≤ 1)

set_option hygiene false in
local notation "extraLaw" => extraOptionTrials (D := D) rate rate0 rate1
set_option hygiene false in
local notation "fullLaw" => independentTrials
  (startupTrials old R missing bits nonempty timePositive priorityPositive extraLaw target target0)

private theorem real_mass_coordinate {A : Fin n → Type u}
    (trials : (i : Fin n) → FiniteProbability (A i)) (i : Fin n) (event : A i → Prop) :
    (independentTrials trials).toReal.mass (fun ω => event (ω i)) = (trials i).toReal.mass event := by
  let e (a : A i) := decide (event a)
  have hit : (fun ω : (i : Fin n) → A i => event (ω i)) = (fun ω => e (ω i) = true) := by
    funext ω
    exact decide_eq_true_eq.symm
  have hit' : event = (fun a => e a = true) := by
    funext a
    exact decide_eq_true_eq.symm
  rw [hit,hit',mass_toReal,mass_toReal,mass_coordinate]

private theorem extraBeforeCoins_same
    (base : (i : Fin n) → StartupBeforeExtra G bits M P i)
    (coins fixed : Fin n → Fin (D+1) → Bool) (x : Fin n) :
    extraBeforeCoins old bits owner x (addExtras bits base coins) =
      extraBeforeCoins old bits owner x (addExtras bits base fixed) := by
  ext e
  simp only [extraBeforeCoins,Finset.mem_filter]
  rfl

private theorem extraNeutralBeforeCoins_same
    (base : (i : Fin n) → StartupBeforeExtra G bits M P i)
    (coins fixed : Fin n → Fin (D+1) → Bool) (x : Fin n) :
    extraNeutralBeforeCoins old R missing bits x (addExtras bits base coins) =
      extraNeutralBeforeCoins old R missing bits x (addExtras bits base fixed) := by
  ext u
  simp only [extraNeutralBeforeCoins,Finset.mem_filter]
  rfl

theorem extraOptions_coin_abs_tail (x : Fin n) (heavy : (R.heavyBlocks x).Nonempty) (z : ℝ) (z0 : 0 < z) :
    (fullLaw).toReal.mass (fun ω => z ≤
      |((extraOptions old R bits owner ω x).card : ℝ) -
        (rate x : ℝ)*((extraBeforeCoins old bits owner x ω).card : ℝ)|) ≤
      2*Real.exp (-(z^2)/(2*((D+1 : Nat)+1+z))) := by
  apply startup_mass_extra_conditioned_le old R missing bits nonempty timePositive priorityPositive target target0
    extraLaw
  intro base
  let S := extraBeforeCoins old bits owner x (addExtras bits base (fun _ _ => false))
  have cap (c : Fin (D+1)) : (colorFiberSize S Prod.fst c : ℝ) ≤ 1 := by
    have h : colorFiberSize S Prod.fst c ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro e he f hf
      obtain ⟨heIn,eColor⟩ := Finset.mem_filter.mp he
      obtain ⟨hfIn,fColor⟩ := Finset.mem_filter.mp hf
      have heCross : e ∈ crossingOptionSites old bits x := (Finset.mem_filter.mp (Finset.mem_filter.mp heIn).1).1
      have hfCross : f ∈ crossingOptionSites old bits x := (Finset.mem_filter.mp (Finset.mem_filter.mp hfIn).1).1
      have eCell := ((mem_crossingOptionSites old bits x e).mp heCross).1
      have fCell := ((mem_crossingOptionSites old bits x f).mp hfCross).1
      have same := eColor.trans fColor.symm
      exact Prod.ext same (old.headCell_unique_head (same ▸ eCell) fCell)
    exact_mod_cast h
  have testEq :
      (fun coins : Fin n → Fin (D+1) → Bool => z ≤
          |((extraOptions old R bits owner (addExtras bits base coins) x).card : ℝ) -
            (rate x : ℝ)*((extraBeforeCoins old bits owner x (addExtras bits base coins)).card : ℝ)|) =
      (fun coins => z ≤ |((S.filter (fun e => coins x e.1 = true)).card : ℝ) - (rate x : ℝ)*(S.card : ℝ)|) := by
    funext coins
    rw [extraOptions_filter_coins old R bits owner x _ heavy,
      extraBeforeCoins_same old bits owner base coins (fun _ _ => false) x]
    rfl
  change (independentTrials extraLaw).toReal.mass _ ≤ _
  rw [testEq,real_mass_coordinate extraLaw x
    (fun coin => z ≤ |((S.filter (fun e => coin e.1 = true)).card : ℝ) - (rate x : ℝ)*(S.card : ℝ)|)]
  simpa only [extraOptionTrials,one_pow,mul_one,one_mul] using
    weightedCoinCount_abs_tail S Prod.fst (rate x) (rate0 x) (rate1 x) 1 z (by norm_num) z0 cap

theorem extraNeutralCharge_coin_abs_tail (x : Fin n) {K : Nat}
    (K0 : 0 < K) (missingCap : ∀ c, ((neighbors G x).filter (fun u => missing u = c)).card ≤ K)
    (z : ℝ) (z0 : 0 < z) :
    (fullLaw).toReal.mass (fun ω => z ≤
      |(extraNeutralCharge old R missing bits x ω : ℝ) -
        (rate x : ℝ)*((extraNeutralBeforeCoins old R missing bits x ω).card : ℝ)|) ≤
      2*Real.exp (-(z^2)/(2*((D+1 : Nat)*(K : ℝ)^2+1+(K : ℝ)*z))) := by
  apply startup_mass_extra_conditioned_le old R missing bits nonempty timePositive priorityPositive target target0
    extraLaw
  intro base
  let S := extraNeutralBeforeCoins old R missing bits x (addExtras bits base (fun _ _ => false))
  have cap (c : Fin (D+1)) : (colorFiberSize S missing c : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (missingCap c)
  have testEq :
      (fun coins : Fin n → Fin (D+1) → Bool => z ≤
          |(extraNeutralCharge old R missing bits x (addExtras bits base coins) : ℝ) -
            (rate x : ℝ)*((extraNeutralBeforeCoins old R missing bits x (addExtras bits base coins)).card : ℝ)|) =
      (fun coins => z ≤ |((S.filter (fun u => coins x (missing u) = true)).card : ℝ) - (rate x : ℝ)*(S.card : ℝ)|) := by
    funext coins
    rw [extraNeutralCharge_filter_coins,extraNeutralBeforeCoins_same old R missing bits base coins (fun _ _ => false) x]
    rfl
  change (independentTrials extraLaw).toReal.mass _ ≤ _
  rw [testEq,real_mass_coordinate extraLaw x
    (fun coin => z ≤ |((S.filter (fun u => coin (missing u) = true)).card : ℝ) - (rate x : ℝ)*(S.card : ℝ)|)]
  simpa only [extraOptionTrials] using
    weightedCoinCount_abs_tail S missing (rate x) (rate0 x) (rate1 x) K z (by exact_mod_cast K0) z0 cap

end
end WeakTotalColoring.SparseStartup
