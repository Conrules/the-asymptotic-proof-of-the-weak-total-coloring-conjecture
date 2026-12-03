import WeakTotalColoringMathlib.VirtualAuxiliaryOrbitFields

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n D : Nat} {G : Graph (Fin n)}

theorem orbitMismatchBound_row (partner : Fin n → Fin n) (p : ℝ) (p0 : 0 ≤ p)
    {K : Nat} (regular : G.Regular D)
    (absent : ∀ y, ((GraphFinsets.neighbors G y).filter (fun z => partner z = z)).card ≤ K)
    (y : Fin n) :
    (∑ z ∈ GraphFinsets.neighbors G y, orbitMismatchBound partner p z) ≤
      (D : ℝ) * (2*p^2) + (K : ℝ)*p := by
  let N := GraphFinsets.neighbors G y
  have emptyMass : (∑ z ∈ N, if partner z = z then p else 0) =
      ((N.filter (fun z => partner z = z)).card : ℝ)*p := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have card : (N.card : ℝ) = D := by rw [GraphFinsets.neighbors_card, regular y]
  have capped : ((N.filter (fun z => partner z = z)).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (absent y)
  calc
    _ ≤ ∑ z ∈ N, (2*p^2 + if partner z = z then p else 0) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : partner z = z
      · simp [orbitMismatchBound, hz, sq_nonneg]
      · simp [orbitMismatchBound, hz]
    _ = (D : ℝ) * (2*p^2) + ((N.filter (fun z => partner z = z)).card : ℝ)*p := by
      rw [Finset.sum_add_distrib, emptyMass, Finset.sum_const, nsmul_eq_mul, card]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right capped p0) _

/-- The total conditional-cut averaging error is controlled by the local
number of vertices lacking the old color. This estimate holds with any
shared clock and approval law independent of the marks. -/
theorem abs_mass_orbitField_noNeighbor_le {C : Type} (clock : RealFiniteProbability C)
    (approved : C → Fin n → Prop) (earlier : C → Fin n → Fin n → Prop)
    (partner : Fin n → Fin n) (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) {K : Nat} (regular : G.Regular D)
    (absent : ∀ y, ((GraphFinsets.neighbors G y).filter (fun z => partner z = z)).card ≤ K)
    (root : Fin n) :
    let coupling := independentPair clock (sampledOrbitMarks partner p p0 pHalf)
    let left := coupling.mass (fun s => noRetainedNeighbor G (fun _ => True)
      (fun x => orbitFieldA partner s.2 x = true) (approved s.1) (earlier s.1) root)
    let right := coupling.mass (fun s => noRetainedNeighbor G (fun _ => True)
      (fun x => orbitFieldB partner s.2 x = true) (approved s.1) (earlier s.1) root)
    let A := (D : ℝ) * (2*p^2) + (K : ℝ)*p
    |left - right| ≤ A + (D : ℝ) * (A*(2*p) + 2*p^2) := by
  dsimp only
  let samples := sampledOrbitMarks partner p p0 pHalf
  let coupling := independentPair clock samples
  let a := fun (s : C × OrbitSample n) x => orbitFieldA partner s.2 x = true
  let b := fun (s : C × OrbitSample n) x => orbitFieldB partner s.2 x = true
  have projection (event : OrbitSample n → Prop) :
      coupling.mass (fun s => event s.2) = samples.mass event := by
    rw [mass_independentPair_bind]
    change clock.expectation (fun _ => samples.mass event) = samples.mass event
    exact clock.expectation_const (samples.mass event)
  exact auxiliary_mark_law_comparison_paired coupling a b
    (fun s => approved s.1) (fun s => earlier s.1) regular partner (orbitMismatchBound partner p)
    (by positivity) (by positivity) (orbitMismatchBound_row partner p p0 regular absent)
    (fun z => by
      change coupling.mass (fun s => ¬ (orbitFieldA partner s.2 z = true ↔ orbitFieldB partner s.2 z = true)) ≤ _
      rw [projection (fun z' => ¬ (orbitFieldA partner z' z = true ↔ orbitFieldB partner z' z = true))]
      exact sampledOrbitMarks_mismatch_le partner inv p p0 pHalf z)
    (fun y different => by
      let event := fun s : OrbitSample n =>
        ¬ (orbitFieldA partner s (partner y) = true ↔ orbitFieldB partner s (partner y) = true) ∧
          (orbitFieldA partner s y = true ∨ orbitFieldB partner s y = true)
      change coupling.mass (fun s => event s.2) ≤ _
      rw [projection event]
      exact sampledOrbitMarks_joint_same_orbit_le partner inv p p0 pHalf different)
    (fun y z different separate => by
      let event := fun s : OrbitSample n => ¬ (orbitFieldA partner s z = true ↔ orbitFieldB partner s z = true) ∧
        (orbitFieldA partner s y = true ∨ orbitFieldB partner s y = true)
      change coupling.mass (fun s => event s.2) ≤ _
      rw [projection event]
      exact sampledOrbitMarks_joint_off_orbit_le partner inv p p0 pHalf different separate)
    root

end

end WeakTotalColoring.VirtualAuxiliary
