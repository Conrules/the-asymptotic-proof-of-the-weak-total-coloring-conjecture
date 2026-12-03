import WeakTotalColoring.MatchingSelection
import WeakTotalColoringMathlib.MatchingRowConcentration
import WeakTotalColoringMathlib.DegreeScales
import Mathlib.Algebra.Order.Floor.Semiring

namespace WeakTotalColoring.Nibble

noncomputable section
open FiniteProbability RealFiniteProbability ConflictCleanup

universe u v w

/-- A uniform mean bound on the final uncovered slots yields one
conflict-free matching meeting all of the prescribed coverage tests. -/
theorem eventually_matching_meets_rows_of_mean {M δ : ℝ} (M0 : 0 ≤ M) (δ0 : 0 < δ)
    (rounds A a k cap slotCap : Nat) (k0 : 0 < k) (cap0 : 0 < cap) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {S : Type u} {n : Nat} {Seed : Type v} {Test : Type w} [DecidableEq Test]
        (H : MultiHypergraph S (Fin n)) (conflict : ItemConflicts (Fin n))
        (initial : State (H.nibbleRelations conflict)) (rules : Nat → LocalRule (H.nibbleRelations conflict) Seed)
        (fallback : Seed) (trials : Fin n → FiniteProbability (Fin rounds → Seed))
        (tests : List Test) (_nodup : tests.Nodup) (row : Test → List S)
        (neighbors : Fin n → List (Fin n))
        (_adjacent : ∀ i j, j ∈ neighbors i ↔ (H.nibbleRelations conflict).Neighbor i j),
      H.IsUniform k → (∀ i, (neighbors i).length ≤ cap) → (∀ s, H.degree s ≤ slotCap) →
      (∀ t ∈ tests, (row t).length ≤ A * D) → (∀ t ∈ tests, (row t).Nodup) →
      (∀ s, (testsAtSlot tests row s).length ≤ D^a) →
      (∀ t ∈ tests, (independentTrials trials).toReal.expectation
        (finalUncovered H rules initial rounds fallback (row t)) ≤ M * (D : ℝ)) →
      ∃ chosen : List (Fin n), H.IsMatching chosen ∧
        chosen.Pairwise (fun i j => conflict.adjacent i j = false) ∧
        ∀ t ∈ tests, (((row t).filter (fun s => open Classical in
          decide (¬ H.Covers chosen s))).length : ℝ) ≤ (M+δ)*(D : ℝ) := by
  let V₀ : ℝ := 1 + (A : ℝ) * (slotCap : ℝ) * (cap : ℝ)^(2*rounds) *
    ((cap : ℝ)^(2*rounds) * (k : ℝ))^2
  have V₀pos : 0 < V₀ := by dsimp [V₀]; positivity
  let C : ℝ := ((a+3 : Nat) : ℝ) * V₀ / (2*δ^2)
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  let K := A * slotCap * (cap ^ (2*rounds + 2*rounds) * k)
  obtain ⟨R, R0, growth⟩ := eventually_log2_succ_pow_le_degree C C0 1
  refine ⟨max R (4*(K+1)+2), Nat.lt_of_lt_of_le R0 (Nat.le_max_left _ _), ?_⟩
  intro D big S n Seed Test _ H conflict initial rules fallback trials tests testsDistinct row neighbors adjacent
    uniform degree slotBound rows rowDistinct multiple mean
  have DR : R ≤ D := (Nat.le_max_left _ _).trans big
  have Dsmall : 4*(K+1)+2 ≤ D := (Nat.le_max_right _ _).trans big
  have D0 : 0 < D := by omega
  have realD : 0 < (D : ℝ) := by exact_mod_cast D0
  have ratD : 0 < (D : ℚ) := by exact_mod_cast D0
  have twoD : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
  let p : ℚ := 1/(D : ℚ)^(a+2)
  let limit := ⌊(M+δ)*(D : ℝ)⌋₊
  have pReal : (p : ℝ) = 1/(D : ℝ)^(a+2) := by push_cast [p]; rfl
  have tailRate : ((a+3 : Nat) : ℝ)*((Nat.log2 D : ℝ)+1) ≤ 2 * δ^2 * (D : ℝ) / V₀ := by
    have g := growth D DR
    rw [pow_one] at g
    have g' := mul_le_mul_of_nonneg_right g (show 0 ≤ 2*δ^2 by positivity)
    have eq : C * ((Nat.log2 D : ℝ)+1) * (2*δ^2) =
        ((a+3 : Nat) : ℝ)*((Nat.log2 D : ℝ)+1)*V₀ := by
      dsimp [C]
      field_simp
    rw [eq] at g'
    exact (le_div_iff₀ V₀pos).mpr (by linarith only [g'])
  have tailBound : 2*Real.exp (-(2*(δ*(D : ℝ))^2)/(V₀*(D : ℝ))) ≤ (p : ℝ) := by
    have eq : (-(2*(δ*(D : ℝ))^2)/(V₀*(D : ℝ))) = -(2*δ^2*(D : ℝ)/V₀) := by field_simp
    rw [eq, pReal]
    calc
      _ ≤ 2*(1/(D : ℝ)^(a+3)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_inverse_power_of_degree D0 (a+3) tailRate) (by norm_num)
      _ = (1/(D : ℝ)^(a+2)) * (2/(D : ℝ)) := by rw [show a+3 = (a+2)+1 by omega, pow_succ]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ realD).mpr (by linarith))
  have each : ∀ t ∈ tests, (independentTrials trials).mass
      (badCoverage rules initial rounds fallback (fun i s => H.contains i s = true) (row t) limit) ≤ p := by
    intro t ht
    let P := (independentTrials trials).toReal
    have roots : ((rowItems H (row t)).length : ℝ) ≤ (A : ℝ) * (D : ℝ) * (slotCap : ℝ) := by
      exact_mod_cast ((rowItems_length_le _ slotCap slotBound).trans (Nat.mul_le_mul_right _ (rows t ht)))
    have variance : (((rowItems H (row t)).length * cap^(2*rounds) : Nat) : ℝ) *
        ((((cap^(2*rounds)*k : Nat) : ℝ))^2) ≤ V₀*(D : ℝ) := by
      push_cast
      calc
        _ ≤ ((A : ℝ)*(D : ℝ)*(slotCap : ℝ))*(cap : ℝ)^(2*rounds)*
              ((cap : ℝ)^(2*rounds)*(k : ℝ))^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right roots (by positivity)) (by positivity)
        _ ≤ _ := by dsimp [V₀]; nlinarith only [realD]
    have estimate := finalUncovered_upper_tail H neighbors adjacent cap cap0 degree k0 uniform
      rules initial rounds fallback (row t) (rowDistinct t ht) trials
      (M*(D : ℝ)) (V₀*(D : ℝ)) (δ*(D : ℝ)) (by positivity) (by positivity) variance (mean t ht)
    have castMass : ((independentTrials trials).mass
        (badCoverage rules initial rounds fallback (fun i s => H.contains i s = true) (row t) limit) : ℝ) ≤ (p : ℝ) := by
      rw [← FiniteProbability.mass_toReal]
      refine (P.mass_mono_of_event_imp ?_).trans (estimate.trans tailBound)
      intro stream miss
      unfold badCoverage at miss
      have strict := of_decide_eq_true miss
      have exceeds := Nat.lt_of_floor_lt (R := ℝ) strict
      change M*(D : ℝ)+δ*(D : ℝ) ≤ finalUncovered H rules initial rounds fallback (row t) stream
      unfold finalUncovered
      nlinarith only [exceeds]
    exact_mod_cast castMass
  have small : 4*p*((A*D*slotCap*(cap^(2*rounds+2*rounds)*(k*D^a)) : Nat) + 1 : ℚ) ≤ 1 := by
    have denom : 0 < (D : ℚ)^(a+2) := pow_pos ratD _
    have gate : (4 : ℚ)*((K : ℚ)+1) ≤ D := by
      exact_mod_cast (show 4*(K+1) ≤ D by omega)
    have oneD : (1 : ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have power : (1 : ℚ) ≤ (D : ℚ)^(a+1) := one_le_pow₀ oneD
    have countEq : (((A*D*slotCap*(cap^(2*rounds+2*rounds)*(k*D^a))) : Nat) : ℚ) =
        (K : ℚ)*(D : ℚ)^(a+1) := by
      push_cast [K]
      rw [pow_succ (D : ℚ)]
      ring
    rw [countEq]
    change 4*(1/(D : ℚ)^(a+2))*((K : ℚ)*(D : ℚ)^(a+1)+1) ≤ 1
    rw [show (4 : ℚ)*(1/(D : ℚ)^(a+2))*((K : ℚ)*(D : ℚ)^(a+1)+1) =
      (4*((K : ℚ)*(D : ℚ)^(a+1)+1))/(D : ℚ)^(a+2) by ring]
    apply (div_le_iff₀ denom).mpr
    calc
      _ ≤ (4*((K : ℚ)+1))*(D : ℚ)^(a+1) := by nlinarith only [power]
      _ ≤ (D : ℚ)*(D : ℚ)^(a+1) := mul_le_mul_of_nonneg_right gate (by positivity)
      _ = _ := by rw [show a+2 = (a+1)+1 by omega, pow_succ (D : ℚ) (a+1)]; ring
  obtain ⟨chosen, matching, compatible, coverage⟩ := exists_matching_meets_rows_of_mass_bounds H conflict
    initial rules rounds fallback trials tests testsDistinct row (fun _ => limit) neighbors adjacent uniform
    degree slotBound rows multiple p each small
  refine ⟨chosen, matching, compatible, ?_⟩
  intro t ht
  have bound : (((row t).filter (fun s => open Classical in decide (¬ H.Covers chosen s))).length : ℝ) ≤
      (limit : ℝ) := by exact_mod_cast coverage t ht
  exact bound.trans (Nat.floor_le (by positivity))

end
end WeakTotalColoring.Nibble
