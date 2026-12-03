import WeakTotalColoringMathlib.VirtualAuxiliaryOrbitLaws
import WeakTotalColoringMathlib.VirtualAuxiliaryMarkCoupling
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n : Nat} (partner : Fin n → Fin n)

abbrev OrbitSample (n : Nat) := Fin n → CoupledMarks

def sampledOrbitMarks (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) :
    RealFiniteProbability (OrbitSample n) :=
  finiteTrials (orbitCoupling partner p p0 pHalf)

def orbitFieldA (sample : OrbitSample n) (x : Fin n) : Bool :=
  orbitAt partner (sample (orbitLead partner x)).1 ⟨x,rfl⟩

def orbitFieldB (sample : OrbitSample n) (x : Fin n) : Bool :=
  orbitAt partner (sample (orbitLead partner x)).2 ⟨x,rfl⟩

/-- Assemble the cut-gated mark at an arbitrary vertex. -/
def cutGatedField (raw : Fin n → Bool × Bool) (x : Fin n) : Bool :=
  (raw x).2 && decide ((raw x).1 ≠ (raw (partner x)).1)

theorem mass_sampledOrbitMarks_left (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (event : (Fin n → Bool) → Prop) :
    (sampledOrbitMarks partner p p0 pHalf).mass (fun sample => event (orbitFieldA partner sample)) =
      let raw := rawCutSite (2*p) (by positivity) (by linarith)
      (finiteTrials fun _ : Fin n => raw).mass (fun z => event (cutGatedField partner z)) := by
  let raw := rawCutSite (2*p) (by positivity) (by linarith)
  let blocks := fun j : Fin n => finiteTrials (fun _ : OrbitSites partner j => raw)
  let localGate := fun (j : Fin n) => orbitGate partner inv (j := j)
  let projection := fun (j : Fin n) (z : CoupledMarks) => orbitAt partner (j := j) z.1
  let assemble := fun (block : (j : Fin n) → OrbitSites partner j → Bool) x => block (orbitLead partner x) ⟨x,rfl⟩
  change (finiteTrials (orbitCoupling partner p p0 pHalf)).mass
      (fun z => event (assemble fun j => projection j (z j))) = _
  rw [mass_finiteTrials_map_each (orbitCoupling partner p p0 pHalf) projection (fun b => event (assemble b))]
  rw [mass_finiteTrials_replace (fun j => (orbitCoupling partner p p0 pHalf j).map (projection j))
    (fun j => (blocks j).map (localGate j))]
  · rw [← mass_finiteTrials_map_each blocks localGate (fun b => event (assemble b))]
    let unpack := fun (z : (j : Fin n) → OrbitSites partner j → Bool × Bool) x => z (orbitLead partner x) ⟨x,rfl⟩
    have assemble_gate (z : (j : Fin n) → OrbitSites partner j → Bool × Bool) :
        assemble (fun j => localGate j (z j)) = cutGatedField partner (unpack z) := by
      funext x
      have same : ∀ (i j : Fin n) (h : orbitLead partner i = j),
          z j ⟨i,h⟩ = unpack z i := by
        intro i j h
        unfold unpack
        subst j
        rfl
      change ((z (orbitLead partner x) ⟨x,rfl⟩).2 && decide
        ((z (orbitLead partner x) ⟨x,rfl⟩).1 ≠
          (z (orbitLead partner x) ⟨partner x, orbitLead_partner partner inv x⟩).1)) = _
      rw [same (partner x) (orbitLead partner x) (orbitLead_partner partner inv x)]
      rfl
    simp_rw [assemble_gate]
    exact mass_finiteTrials_group (orbitLead partner) (fun _ => raw) (fun z => event (cutGatedField partner z))
  · intro j test
    rw [mass_map, mass_map]
    exact mass_orbitCoupling_left partner inv p p0 pHalf j test

theorem mass_sampledOrbitMarks_right (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (event : (Fin n → Bool) → Prop) :
    (sampledOrbitMarks partner p p0 pHalf).mass (fun sample => event (orbitFieldB partner sample)) =
      (finiteTrials fun _ : Fin n => bernoulli p p0 (by linarith)).mass event := by
  let bern := bernoulli p p0 (by linarith)
  let projection := fun (j : Fin n) (z : CoupledMarks) => orbitAt partner (j := j) z.2
  let assemble := fun (block : (j : Fin n) → OrbitSites partner j → Bool) x => block (orbitLead partner x) ⟨x,rfl⟩
  change (finiteTrials (orbitCoupling partner p p0 pHalf)).mass
      (fun z => event (assemble fun j => projection j (z j))) = _
  rw [mass_finiteTrials_map_each (orbitCoupling partner p p0 pHalf) projection (fun b => event (assemble b))]
  rw [mass_finiteTrials_replace (fun j => (orbitCoupling partner p p0 pHalf j).map (projection j))
    (fun j => finiteTrials fun _ : OrbitSites partner j => bern)]
  · exact mass_finiteTrials_group (orbitLead partner) (fun _ => bern) event
  · intro j test
    rw [mass_map]
    exact mass_orbitCoupling_right partner inv p p0 pHalf j test

def orbitMismatchBound (p : ℝ) (x : Fin n) : ℝ :=
  if partner x = x then p else 2*p^2

private theorem orbitLead_fixedSite (x : Fin n) (fix : partner x = x) :
    orbitLead partner x = x := by simp [orbitLead, fix]

private theorem partner_orbitLead_fixed_iff (inv : Function.Involutive partner) (x : Fin n) :
    partner (orbitLead partner x) = orbitLead partner x ↔ partner x = x := by
  rcases orbitLead_cases partner x with h | h
  · rw [h]
  · rw [h, inv x, eq_comm]

private theorem orbit_local_mismatch_le (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (x : Fin n) :
    (orbitCoupling partner p p0 pHalf (orbitLead partner x)).mass (fun z =>
      orbitAt partner z.1 ⟨x,rfl⟩ ≠ orbitAt partner z.2 ⟨x,rfl⟩) ≤ orbitMismatchBound partner p x := by
  by_cases fix : partner x = x
  · have lead : orbitLead partner x = x := orbitLead_fixedSite partner x fix
    simp only [orbitMismatchBound, fix, if_true]
    have chosen : (fun z : CoupledMarks =>
        orbitAt partner z.1 (⟨x,rfl⟩ : OrbitSites partner (orbitLead partner x)) ≠
        orbitAt partner z.2 ⟨x,rfl⟩) = (fun z => z.1.1 ≠ z.2.1) := by
      funext z
      simp [orbitAt, pairMarkAt, lead]
    rw [chosen, orbitCoupling, if_pos ((partner_orbitLead_fixed_iff partner inv x).mpr fix),
      coupledMarkSingleton_mismatch]
  · rw [orbitCoupling, if_neg (fun h => fix ((partner_orbitLead_fixed_iff partner inv x).mp h)),
      orbitMismatchBound, if_neg fix]
    exact coupledMarkPair_mismatch_le p p0 pHalf (decide (x = orbitLead partner x))

private theorem orbit_local_union_le (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (x : Fin n) :
    (orbitCoupling partner p p0 pHalf (orbitLead partner x)).mass (fun z =>
      orbitAt partner z.1 ⟨x,rfl⟩ = true ∨ orbitAt partner z.2 ⟨x,rfl⟩ = true) ≤ 2*p := by
  by_cases fix : partner x = x
  · have lead : orbitLead partner x = x := orbitLead_fixedSite partner x fix
    have chosen : (fun z : CoupledMarks =>
        orbitAt partner z.1 (⟨x,rfl⟩ : OrbitSites partner (orbitLead partner x)) = true ∨
        orbitAt partner z.2 ⟨x,rfl⟩ = true) = (fun z => z.1.1 = true ∨ z.2.1 = true) := by
      funext z
      simp [orbitAt, pairMarkAt, lead]
    rw [chosen, orbitCoupling, if_pos ((partner_orbitLead_fixed_iff partner inv x).mpr fix),
      coupledMarkSingleton_union]
    linarith
  · rw [orbitCoupling, if_neg (fun h => fix ((partner_orbitLead_fixed_iff partner inv x).mp h))]
    exact coupledMarkPair_union_le p p0 pHalf (decide (x = orbitLead partner x))

private theorem marks_match_iff (a b : Bool) : ((a = true) ↔ (b = true)) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem sampledOrbitMarks_mismatch_le (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (x : Fin n) :
    (sampledOrbitMarks partner p p0 pHalf).mass (fun z =>
      ¬ (orbitFieldA partner z x = true ↔ orbitFieldB partner z x = true)) ≤ orbitMismatchBound partner p x := by
  simp only [marks_match_iff]
  exact (mass_finiteTrials_coordinate (orbitCoupling partner p p0 pHalf) (orbitLead partner x)
    (fun z => orbitAt partner z.1 (⟨x,rfl⟩ : OrbitSites partner (orbitLead partner x)) ≠
      orbitAt partner z.2 ⟨x,rfl⟩)).le.trans (orbit_local_mismatch_le partner inv p p0 pHalf x)

theorem sampledOrbitMarks_joint_off_orbit_le (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) {y z : Fin n}
    (different : y ≠ z) (sep : z ≠ partner y) :
    (sampledOrbitMarks partner p p0 pHalf).mass (fun s =>
      ¬ (orbitFieldA partner s z = true ↔ orbitFieldB partner s z = true) ∧
        (orbitFieldA partner s y = true ∨ orbitFieldB partner s y = true)) ≤ orbitMismatchBound partner p z * (2*p) := by
  have separate : orbitLead partner z ≠ orbitLead partner y := fun h =>
    ((orbitLead_eq_iff partner inv z y).mp h).elim (fun he => different he.symm) sep
  simp only [marks_match_iff]
  let diff := fun s : CoupledMarks => orbitAt partner s.1
    (⟨z,rfl⟩ : OrbitSites partner (orbitLead partner z)) ≠ orbitAt partner s.2 ⟨z,rfl⟩
  let active := fun s : CoupledMarks => orbitAt partner s.1
    (⟨y,rfl⟩ : OrbitSites partner (orbitLead partner y)) = true ∨ orbitAt partner s.2 ⟨y,rfl⟩ = true
  change (finiteTrials (orbitCoupling partner p p0 pHalf)).mass (fun s =>
    diff (s (orbitLead partner z)) ∧ active (s (orbitLead partner y))) ≤ _
  rw [mass_finiteTrials_coordinates (orbitCoupling partner p p0 pHalf) separate diff active]
  have h := orbit_local_mismatch_le partner inv p p0 pHalf z
  exact mul_le_mul h (orbit_local_union_le partner inv p p0 pHalf y) (mass_nonneg _ _)
    ((mass_nonneg _ _).trans h)

theorem sampledOrbitMarks_joint_same_orbit_le (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) {y : Fin n} (different : y ≠ partner y) :
    (sampledOrbitMarks partner p p0 pHalf).mass (fun s =>
      ¬ (orbitFieldA partner s (partner y) = true ↔ orbitFieldB partner s (partner y) = true) ∧
        (orbitFieldA partner s y = true ∨ orbitFieldB partner s y = true)) ≤ 2*p^2 := by
  have bound := sampledOrbitMarks_mismatch_le partner inv p p0 pHalf (partner y)
  rw [orbitMismatchBound, inv, if_neg different] at bound
  exact (mass_mono_of_event_imp _ (fun _ h => h.1)).trans bound

end

end WeakTotalColoring.VirtualAuxiliary
