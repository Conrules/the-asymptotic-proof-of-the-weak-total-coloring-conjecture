import WeakTotalColoring.MainReductions
import WeakTotalColoringMathlib.SampledArcSystem
import WeakTotalColoringMathlib.WeightedStarColoring

namespace WeakTotalColoring

universe u
noncomputable section
open scoped Classical BigOperators
open MissingColorStats StarSegmentation GraphFinsets

/-- The output from the old-coloring and within-group mixing stages
needed to build the weighted stars. -/
def OldColoringForTheorem19 {V : Type u} (G : Graph V) (D : Nat) (regular : G.Regular D) : Prop :=
  ∃ (old : EdgeColoring G (Fin (D+1))) (active : V → Finset V),
    let missing := old.missingColor regular
    (∀ x, (ReserveTargetTests.missingRow (G := G) missing x (missing x)).length ≤ 2*(2^160+1)) ∧
    (∀ x, (∑ v ∈ neighbors G x,
      (((ReserveTargetTests.missingRow (G := G) missing v (missing x)).length-1 : Nat) : ℝ)) ≤
        (1001/1000:ℝ)*(D : ℝ)) ∧
    ∀ x, (1.01079 : Rat)*(D : Rat) ≤ tailWeight G missing active x+centerWeight G missing active x

/-- Theorem 1.9 from the old-coloring estimates alone. All cutoffs and
the graph codegree constant are chosen uniformly in the graph. -/
theorem theorem_1_9_of_old_coloring {muMax : ℝ} (muMax0 : 0 < muMax) (Dold : Nat)
    (construct : ∀ {V : Type u} (G : Graph V) (D : Nat), Dold ≤ D →
      ∀ regular : G.Regular D,
        (∀ x y, x ≠ y → (G.codegree x y : ℝ) ≤ muMax*(D : ℝ)) →
        OldColoringForTheorem19 G D regular) : Theorem19.{u} := by
  obtain ⟨mu, Dmatch, mu0, muSmall, matchGate, downstream⟩ :=
    WeightedStars.eventually_totalColorable_of_weightedStars.{u} muMax muMax0
  obtain ⟨Dsamp, sampGate, sampling⟩ := exists_arc_sampling_threshold
  obtain ⟨muQ, muQ0, muQlt⟩ := exists_rat_btwn mu0
  have positive : 0 < muQ := by exact_mod_cast muQ0
  obtain ⟨Dextension, enough⟩ := exists_nat_gt ((1 : Rat)/muQ)
  let K : Nat := 2*(2^160+1)
  let margin : Nat := 40000*(K+2)
  let D₀ := max Dold (max Dmatch (max Dsamp (max Dextension margin)))
  have sampAt : Dsamp ≤ D₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have extAt : Dextension ≤ D₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have marginAt : margin ≤ D₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine theorem_1_9_of_regular_case muQ D₀ positive
    (Nat.lt_of_lt_of_le (by decide : 0 < 10000) (sampGate.trans sampAt)) ?_ ?_
  · have gate : (Dextension : Rat) ≤ (D₀ : Rat) := by exact_mod_cast extAt
    have h := (div_le_iff₀ positive).mp (enough.le.trans gate)
    simpa only [mul_comm] using h
  · intro V G D large regular codegree
    let _ : Fintype V := G.vertexFintype
    have Dsample : Dsamp ≤ D := sampAt.trans large
    have Dlarge : 10000 ≤ D := sampGate.trans Dsample
    have threshold := sampling D Dsample
    have small (x y : V) (different : x ≠ y) : (G.codegree x y : ℝ) ≤ mu*(D : ℝ) := by
      have h : (G.codegree x y : ℝ) ≤ (muQ : ℝ)*(D : ℝ) := by exact_mod_cast codegree x y different
      exact h.trans (mul_le_mul_of_nonneg_right muQlt.le (by positivity))
    obtain ⟨old, active, sameMissing, load, arcWeight⟩ :=
      construct G D ((le_max_left _ _).trans large) regular
        (fun x y ne => (small x y ne).trans (mul_le_mul_of_nonneg_right muSmall (by positivity)))
    obtain ⟨palette, _, paletteSize⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (D+1)))) (n := D/10000) (by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.div_le_self _ _).trans (Nat.le_succ _))
    have sizeBound : (palette.card : Rat) ≤ (D : Rat)/10000 := by
      rw [paletteSize]
      apply (le_div_iff₀ (by norm_num : (0 : Rat) < 10000)).mpr
      have h : D/10000*10000 ≤ D := Nat.div_mul_le_self _ _
      exact_mod_cast h
    let missing := old.missingColor regular
    have present (v : V) (c : Fin (D+1)) (different : c ≠ missing v) : ¬old.IsMissing v c :=
      fun no => different (old.eq_missingColor_of_isMissing regular no)
    obtain ⟨n, family, trials, position, targets, shared, roles⟩ :=
      exists_weighted_stars_of_arc_weights (old := old) (active := active) palette present regular
        Dlarge sizeBound threshold.2 threshold.1 arcWeight
    have actualSame (x : V) :
        ((ReserveTargetTests.missingRow (G := G) missing x (missing x)).length : ℝ)+2 ≤ (D : ℝ)/40000 := by
      have sufficient : (40000:ℝ)*((K : ℝ)+2) ≤ (D : ℝ) := by
        have h : (margin : ℝ) ≤ (D : ℝ) := by exact_mod_cast marginAt.trans large
        simpa [margin, Nat.cast_add, Nat.cast_mul] using h
      have h : ((ReserveTargetTests.missingRow (G := G) missing x (missing x)).length : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast sameMissing x
      exact (add_le_add h (le_rfl : (2 : ℝ) ≤ 2)).trans
        ((le_div_iff₀ (by norm_num)).mpr (by linarith only [sufficient]))
    exact downstream D ((le_max_left _ _).trans ((le_max_right _ _).trans large)) G regular old palette
      n family trials small paletteSize actualSame load position targets shared roles

end
end WeakTotalColoring
