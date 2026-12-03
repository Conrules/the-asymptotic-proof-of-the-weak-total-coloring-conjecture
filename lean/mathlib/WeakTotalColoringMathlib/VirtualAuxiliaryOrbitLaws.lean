import WeakTotalColoringMathlib.VirtualAuxiliaryPairLaw

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n : Nat} (partner : Fin n → Fin n)

def orbitLead (x : Fin n) : Fin n := min x (partner x)

theorem orbitLead_cases (x : Fin n) : orbitLead partner x = x ∨ orbitLead partner x = partner x := by
  rcases le_total x (partner x) with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

@[simp] theorem orbitLead_partner (inv : Function.Involutive partner) (x : Fin n) :
    orbitLead partner (partner x) = orbitLead partner x := by
  unfold orbitLead
  rw [inv x, min_comm]

theorem orbitLead_idempotent (inv : Function.Involutive partner) (x : Fin n) :
    orbitLead partner (orbitLead partner x) = orbitLead partner x := by
  rcases orbitLead_cases partner x with h | h
  · exact congrArg (orbitLead partner) h
  · rw [h, orbitLead_partner partner inv, h]

theorem orbitLead_eq_iff (inv : Function.Involutive partner) (x y : Fin n) :
    orbitLead partner x = orbitLead partner y ↔ x = y ∨ x = partner y := by
  constructor
  · intro h
    rcases orbitLead_cases partner x with hx | hx <;> rcases orbitLead_cases partner y with hy | hy
    · exact Or.inl (hx.symm.trans (h.trans hy))
    · exact Or.inr (hx.symm.trans (h.trans hy))
    · have eq := congrArg partner (hx.symm.trans (h.trans hy))
      rw [inv x] at eq
      exact Or.inr eq
    · exact Or.inl (inv.injective (hx.symm.trans (h.trans hy)))
  · rintro (rfl | rfl)
    · rfl
    · exact orbitLead_partner partner inv y

abbrev OrbitSites (j : Fin n) := {i : Fin n // orbitLead partner i = j}

def orbitAt {j : Fin n} (bits : TwoMarks) (i : OrbitSites partner j) : Bool :=
  pairMarkAt bits (decide (i.val = j))

private def partnerInOrbit (inv : Function.Involutive partner) {j : Fin n} (i : OrbitSites partner j) :
    OrbitSites partner j :=
  ⟨partner i.val, (orbitLead_partner partner inv i.val).trans i.property⟩

def orbitGate (inv : Function.Involutive partner) {j : Fin n}
    (raw : OrbitSites partner j → Bool × Bool) (i : OrbitSites partner j) : Bool :=
  (raw i).2 && decide ((raw i).1 ≠ (raw (partnerInOrbit partner inv i)).1)

/-- The block draw is a singleton or a coupled pair. Unused indices
have no vertices in their fiber. -/
def orbitCoupling (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (j : Fin n) :
    RealFiniteProbability CoupledMarks :=
  if partner j = j then coupledMarkSingleton p p0 (by linarith) else coupledMarkPair p p0 pHalf

private theorem orbitSites_eq (inv : Function.Involutive partner) {j : Fin n}
    (h : orbitLead partner j = j) (i : OrbitSites partner j) :
    i.val = j ∨ i.val = partner j :=
  (orbitLead_eq_iff partner inv i.val j).mp (i.property.trans h.symm)

private theorem orbitSites_empty (inv : Function.Involutive partner) {j : Fin n}
    (h : orbitLead partner j ≠ j) (i : OrbitSites partner j) : False :=
  h (by rw [← i.property, orbitLead_idempotent partner inv])

private theorem orbitAt_pair (inv : Function.Involutive partner) {j : Fin n}
    (lead : orbitLead partner j = j) (hp : partner j ≠ j)
    (raw : OrbitSites partner j → Bool × Bool) :
    let j₀ : OrbitSites partner j := ⟨j,lead⟩
    let j₁ : OrbitSites partner j := partnerInOrbit partner inv j₀
    orbitGate partner inv raw = orbitAt partner (cutPairMarks (raw j₀,raw j₁)) := by
  dsimp only
  let j₀ : OrbitSites partner j := ⟨j,lead⟩
  let j₁ : OrbitSites partner j := partnerInOrbit partner inv j₀
  change orbitGate partner inv raw = orbitAt partner (cutPairMarks (raw j₀,raw j₁))
  have j₁val : j₁.val = partner j := rfl
  have back : partnerInOrbit partner inv j₁ = j₀ := Subtype.ext (inv j)
  funext i
  rcases orbitSites_eq partner inv lead i with hi | hi
  · have same : i = j₀ := Subtype.ext hi
    subst i
    change ((raw j₀).2 && decide ((raw j₀).1 ≠ (raw j₁).1)) =
      pairMarkAt (cutPairMarks (raw j₀,raw j₁)) (decide (j = j))
    by_cases cross : (raw j₀).1 = (raw j₁).1 <;> simp [pairMarkAt, cutPairMarks, cross]
  · have same : i = j₁ := Subtype.ext hi
    subst i
    change ((raw j₁).2 && decide ((raw j₁).1 ≠ (raw (partnerInOrbit partner inv j₁)).1)) =
      pairMarkAt (cutPairMarks (raw j₀,raw j₁)) (decide (partner j = j))
    rw [back]
    by_cases cross : (raw j₀).1 = (raw j₁).1
    · rw [cutPairMarks, if_pos cross]
      have noReverse : ¬ ((raw j₁).1 ≠ (raw j₀).1) := fun h => h cross.symm
      simp [pairMarkAt, hp, noReverse]
    · rw [cutPairMarks, if_neg cross]
      simp [pairMarkAt, hp, Ne.symm cross]

private theorem orbitAt_original (inv : Function.Involutive partner) {j : Fin n}
    (lead : orbitLead partner j = j) (field : OrbitSites partner j → Bool) :
    let j₀ : OrbitSites partner j := ⟨j,lead⟩
    let j₁ : OrbitSites partner j := partnerInOrbit partner inv j₀
    orbitAt partner (field j₀, field j₁) = field := by
  dsimp only
  let j₀ : OrbitSites partner j := ⟨j,lead⟩
  let j₁ : OrbitSites partner j := partnerInOrbit partner inv j₀
  change orbitAt partner (field j₀,field j₁) = field
  funext i
  by_cases hi : i.val = j
  · have same : i = j₀ := Subtype.ext hi
    subst i
    simp [orbitAt, pairMarkAt, j₀]
  · have same : i = j₁ := Subtype.ext ((orbitSites_eq partner inv lead i).resolve_left hi)
    simpa [orbitAt, pairMarkAt, hi] using congrArg field same.symm

/-- The first projection of each coupled block has exactly the distribution
of independently drawing the two cut bits and the two raw marks, then
gating both marks by the cut crossing. -/
theorem mass_orbitCoupling_left (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (j : Fin n)
    (event : (OrbitSites partner j → Bool) → Prop) :
    (orbitCoupling partner p p0 pHalf j).mass (fun z => event (orbitAt partner z.1)) =
      let raw := rawCutSite (2*p) (by positivity) (by linarith)
      (finiteTrials fun _ : OrbitSites partner j => raw).mass (fun z => event (orbitGate partner inv z)) := by
  let raw := rawCutSite (2*p) (by positivity) (by linarith)
  change _ = (finiteTrials fun _ : OrbitSites partner j => raw).mass (fun z => event (orbitGate partner inv z))
  by_cases lead : orbitLead partner j = j
  · by_cases hp : partner j = j
    · have left : ∀ z : TwoMarks, orbitAt partner (j := j) z = fun _ => z.1 := by
        intro z
        funext i
        have hi : i.val = j := by simpa [hp] using orbitSites_eq partner inv lead i
        simp [orbitAt, pairMarkAt, hi]
      have right : ∀ z : OrbitSites partner j → Bool × Bool,
          orbitGate partner inv z = fun _ => false := by
        intro z
        funext i
        have hi : i.val = j := by simpa [hp] using orbitSites_eq partner inv lead i
        have same : partnerInOrbit partner inv i = i := Subtype.ext (by simp [partnerInOrbit, hi, hp])
        simp [orbitGate, same]
      simp [orbitCoupling, hp, coupledMarkSingleton, mass_map, left, right]
    · let j₀ : OrbitSites partner j := ⟨j,lead⟩
      let j₁ : OrbitSites partner j := partnerInOrbit partner inv j₀
      have different : j₀ ≠ j₁ := fun h => hp (congrArg Subtype.val h).symm
      rw [orbitCoupling, if_neg hp, coupledMarkPair_mass_fst p p0 pHalf (fun z => event (orbitAt partner z))]
      calc
        _ = (finiteTrials fun _ : OrbitSites partner j => raw).mass
            (fun z => event (orbitAt partner (cutPairMarks (z j₀,z j₁)))) :=
          (mass_finiteTrials_coordinate_pair (fun _ => raw) different
            (fun z => event (orbitAt partner (cutPairMarks z)))).symm
        _ = _ := mass_congr_event _ (fun z => by rw [orbitAt_pair partner inv lead hp z])
  · let allFalse : OrbitSites partner j → Bool := fun _ => false
    have unique (x : OrbitSites partner j → Bool) : x = allFalse :=
      funext fun i => False.elim (orbitSites_empty partner inv lead i)
    have left := mass_congr_event (orbitCoupling partner p p0 pHalf j)
      (a := fun z => event (orbitAt partner z.1)) (b := fun _ => event allFalse)
      (fun z => Iff.of_eq (congrArg event (unique (orbitAt partner z.1))))
    have right := mass_congr_event (finiteTrials fun _ : OrbitSites partner j => raw)
      (a := fun z => event (orbitGate partner inv z)) (b := fun _ => event allFalse)
      (fun z => Iff.of_eq (congrArg event (unique (orbitGate partner inv z))))
    rw [left, right, mass_const, mass_const]

/-- The second projection is the unrestricted iid mark law on the block. -/
theorem mass_orbitCoupling_right (inv : Function.Involutive partner)
    (p : ℝ) (p0 : 0 ≤ p) (pHalf : p ≤ 1/2) (j : Fin n)
    (event : (OrbitSites partner j → Bool) → Prop) :
    (orbitCoupling partner p p0 pHalf j).mass (fun z => event (orbitAt partner z.2)) =
      (finiteTrials fun _ : OrbitSites partner j => bernoulli p p0 (by linarith)).mass event := by
  let bern := bernoulli p p0 (by linarith)
  change _ = (finiteTrials fun _ : OrbitSites partner j => bern).mass event
  by_cases lead : orbitLead partner j = j
  · let j₀ : OrbitSites partner j := ⟨j,lead⟩
    let j₁ : OrbitSites partner j := partnerInOrbit partner inv j₀
    have reconstruct (field : OrbitSites partner j → Bool) :
        orbitAt partner (field j₀,field j₁) = field := orbitAt_original partner inv lead field
    by_cases hp : partner j = j
    · have same : j₁ = j₀ := Subtype.ext hp
      have left (b : Bool) : orbitAt partner (b,false) = fun _ : OrbitSites partner j => b := by
        funext i
        have hi : i.val = j := by simpa [hp] using orbitSites_eq partner inv lead i
        simp [orbitAt, pairMarkAt, hi]
      have right (field : OrbitSites partner j → Bool) : (fun _ : OrbitSites partner j => field j₀) = field := by
        funext i
        have hi : i.val = j := by simpa [hp] using orbitSites_eq partner inv lead i
        exact congrArg field (Subtype.ext hi).symm
      rw [orbitCoupling, if_pos hp, coupledMarkSingleton, mass_map]
      calc
        _ = bern.mass (fun b => event (fun _ => b)) := mass_congr_event _ (fun b => by rw [left b])
        _ = (finiteTrials fun _ : OrbitSites partner j => bern).mass (fun z => event (fun _ => z j₀)) :=
          (mass_finiteTrials_coordinate (fun _ => bern) j₀ (fun b => event (fun _ => b))).symm
        _ = _ := mass_congr_event _ (fun z => by rw [right z])
    · have different : j₀ ≠ j₁ := fun h => hp (congrArg Subtype.val h).symm
      rw [orbitCoupling, if_neg hp, coupledMarkPair_mass_snd p p0 pHalf (fun z => event (orbitAt partner z))]
      calc
        _ = (finiteTrials fun _ : OrbitSites partner j => bern).mass
            (fun z => event (orbitAt partner (z j₀,z j₁))) :=
          (mass_finiteTrials_coordinate_pair (fun _ => bern) different (fun z => event (orbitAt partner z))).symm
        _ = _ := mass_congr_event _ (fun z => by rw [reconstruct z])
  · let allFalse : OrbitSites partner j → Bool := fun _ => false
    have unique (x : OrbitSites partner j → Bool) : x = allFalse :=
      funext fun i => False.elim (orbitSites_empty partner inv lead i)
    have left := (mass_congr_event (orbitCoupling partner p p0 pHalf j)
      (a := fun z => event (orbitAt partner z.2)) (b := fun _ => event allFalse)
      (fun z => Iff.of_eq (congrArg event (unique (orbitAt partner z.2)))))
    have right := (mass_congr_event (finiteTrials fun _ : OrbitSites partner j => bern)
      (a := event) (b := fun _ => event allFalse) (fun z => Iff.of_eq (congrArg event (unique z))))
    rw [left, right, mass_const, mass_const]

end

end WeakTotalColoring.VirtualAuxiliary
