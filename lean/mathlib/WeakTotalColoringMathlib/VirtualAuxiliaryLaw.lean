import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.FiniteUniformMass
import WeakTotalColoringMathlib.VirtualPriorityEstimates
import WeakTotalColoring.VirtualAuxiliary

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n M : Nat}

abbrev SiteSample (M : Nat) := Bool × Fin M × Bool
abbrev Sample (n M : Nat) := Fin n → SiteSample M

def mark (outcome : Sample n M) (x : Fin n) : Prop := (outcome x).1 = true
def approve (outcome : Sample n M) (x : Fin n) : Prop := (outcome x).2.2 = true
def before (outcome : Sample n M) (x y : Fin n) : Prop := (outcome x).2.1 < (outcome y).2.1

def approvalLaw (t : Fin M) : RealFiniteProbability Bool :=
  bernoulli (Real.exp (-(t.val : ℝ) / M)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))

/-- A mark is independent of the uniform grid time; its approval coin
conditional on that time has mean `exp(-t/M)`. -/
def siteLaw (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M) : RealFiniteProbability (SiteSample M) :=
  (FiniteProbability.uniformFin M m).toReal.bind fun t =>
    (bernoulli p p0 p1).bind fun active =>
      (approvalLaw t).map fun good => (active,t,good)

/-- The time and its conditional approval coin, sampled independently of the mark. -/
def clockSiteLaw (m : 0 < M) : RealFiniteProbability (Fin M × Bool) :=
  (FiniteProbability.uniformFin M m).toReal.bind fun t => (approvalLaw t).map fun good => (t,good)

def auxLaw (n : Nat) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M) : RealFiniteProbability (Sample n M) :=
  independentTrials (fun _ => siteLaw p p0 p1 m)

private theorem mass_bind_eq {A B : Type*} (P : RealFiniteProbability A) (Q : A → RealFiniteProbability B)
    (event : B → Prop) :
    (P.bind Q).mass event = P.expectation (fun a => (Q a).mass event) := by
  unfold RealFiniteProbability.mass
  rw [expectation_bind]

private theorem expectation_coin (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (f : Bool → ℝ) :
    (bernoulli p p0 p1).expectation f = (1 - p) * f false + p * f true := by
  simp [bernoulli, expectation, weightedSum]

private theorem coin_mass_true (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (bernoulli p p0 p1).mass (fun x => x = true) = p := by
  unfold RealFiniteProbability.mass
  rw [expectation_coin]
  simp

theorem siteLaw_mass_mark_clock (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M)
    (markTest : Bool → Prop) (clockTest : Fin M × Bool → Prop) :
    (siteLaw p p0 p1 m).mass (fun s => markTest s.1 ∧ clockTest s.2) =
      (bernoulli p p0 p1).mass markTest * (clockSiteLaw m).mass clockTest := by
  unfold siteLaw clockSiteLaw
  simp only [mass_bind_eq, mass_map]
  rw [← expectation_mul]
  congr 1
  funext t
  simp only [expectation_coin]
  have markMass : (bernoulli p p0 p1).mass markTest =
      (1-p) * (if markTest false then 1 else 0) + p * (if markTest true then 1 else 0) := by
    unfold mass
    exact expectation_coin p p0 p1 _
  rw [markMass]
  by_cases ht : markTest true <;> by_cases hf : markTest false <;> simp [ht, hf]
  ring

variable {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M)

theorem siteLaw_mass_mark_and_time (time : Fin M → Prop) :
    (siteLaw p p0 p1 m).mass (fun s => s.1 = true ∧ time s.2.1) =
      p * (FiniteProbability.uniformFin M m).toReal.mass time := by
  unfold siteLaw
  rw [mass_bind_eq]
  simp_rw [mass_bind_eq, mass_map, expectation_coin]
  have eq (t : Fin M) :
      (1 - p) * (approvalLaw t).mass (fun _ => false = true ∧ time t) +
          p * (approvalLaw t).mass (fun _ => True ∧ time t) = p * (if time t then 1 else 0) := by
    by_cases h : time t <;> simp [h]
  change (FiniteProbability.uniformFin M m).toReal.expectation (fun t =>
    (1 - p) * (approvalLaw t).mass (fun _ => false = true ∧ time t) +
    p * (approvalLaw t).mass (fun _ => True ∧ time t)) = _
  rw [funext eq]
  rw [expectation_mul]
  rfl

theorem siteLaw_mass_mark :
    (siteLaw p p0 p1 m).mass (fun s => s.1 = true) = p := by
  have h := siteLaw_mass_mark_and_time p0 p1 m (fun _ => True)
  simpa using h

theorem siteLaw_mass_mark_before (t : Fin M) :
    (siteLaw p p0 p1 m).mass (fun s => s.1 = true ∧ s.2.1 < t) = p * ((t.val : ℝ) / M) := by
  rw [siteLaw_mass_mark_and_time p0 p1 m (fun t' : Fin M => t' < t)]
  exact congrArg (fun a => p * a)
    (FiniteProbability.uniformFin_mass_initial M m t.val t.isLt.le)

theorem siteLaw_mass_mark_no :
    (siteLaw p p0 p1 m).mass (fun s => s.1 ≠ true) = 1 - p := by
  have all : (fun s : SiteSample M => s.1 = true ∨ s.1 ≠ true) = fun _ => True := by
    funext s; simp
  have h := FiniteProbability.real_mass_disjoint_add (siteLaw p p0 p1 m)
    (fun s => s.1 = true) (fun s => s.1 ≠ true) (fun _ eq ne => ne eq)
  rw [all, RealFiniteProbability.mass_const, if_pos trivial, siteLaw_mass_mark] at h
  linarith

theorem siteLaw_mass_mark_and_approve_at (t : Fin M) :
    (siteLaw p p0 p1 m).mass (fun s => s.1 = true ∧ s.2.1 = t ∧ s.2.2 = true) =
      p * (1 / (M : ℝ)) * Real.exp (-(t.val : ℝ) / M) := by
  unfold siteLaw
  rw [mass_bind_eq]
  simp_rw [mass_bind_eq, mass_map, expectation_coin]
  have form (u : Fin M) :
      ((1 - p) * (approvalLaw u).mass (fun ok => false = true ∧ u = t ∧ ok = true) +
      p * (approvalLaw u).mass (fun ok => True ∧ u = t ∧ ok = true)) =
      (p * Real.exp (-(t.val : ℝ) / M)) * (@ite ℝ (u = t) (Classical.propDecidable _) 1 0) := by
    by_cases eq : u = t
    · subst u
      simp [approvalLaw, coin_mass_true]
    · simp [eq]
  change (FiniteProbability.uniformFin M m).toReal.expectation (fun u =>
    (1 - p) * (approvalLaw u).mass (fun ok => false = true ∧ u = t ∧ ok = true) +
    p * (approvalLaw u).mass (fun ok => True ∧ u = t ∧ ok = true)) = _
  rw [funext form, expectation_mul]
  let U := (FiniteProbability.uniformFin M m).toReal
  change (p * Real.exp (-(t.val : ℝ) / M)) * U.mass (fun u => u = t) = _
  rw [show U = (FiniteProbability.uniformFin M m).toReal from rfl]
  rw [FiniteProbability.uniformFin_mass_unique _ _ _ (fun a b ha hb => ha.trans hb.symm)]
  simp
  ring

theorem siteLaw_mass_mark_and_approve_ge :
    Real.exp (-1) * p ≤ (siteLaw p p0 p1 m).mass (fun s => s.1 = true ∧ s.2.2 = true) := by
  let P := siteLaw p p0 p1 m
  let event := fun (t : Fin M) (s : SiteSample M) => s.1 = true ∧ s.2.1 = t ∧ s.2.2 = true
  have layout : (fun s : SiteSample M => s.1 = true ∧ s.2.2 = true) =
      fun s => ∃ t ∈ (Finset.univ : Finset (Fin M)), event t s := by
    funext s
    apply propext
    exact ⟨fun h => ⟨s.2.1, Finset.mem_univ _, h.1, rfl, h.2⟩, fun ⟨_, _, h, _, ok⟩ => ⟨h, ok⟩⟩
  rw [layout, FiniteProbability.real_mass_union_unique P Finset.univ event
    (fun s a b _ _ ha hb => ha.2.1.symm.trans hb.2.1)]
  have each (t : Fin M) : P.mass (event t) = p * (1 / (M : ℝ)) * Real.exp (-(t.val : ℝ) / M) :=
    siteLaw_mass_mark_and_approve_at p0 p1 m t
  have mp : (0 : ℝ) < M := by exact_mod_cast m
  have bound (t : Fin M) : Real.exp (-1) ≤ Real.exp (-(t.val : ℝ) / M) := by
    apply Real.exp_le_exp.mpr
    have hi : (t.val : ℝ) ≤ M := by exact_mod_cast t.isLt.le
    apply (le_div_iff₀ mp).mpr
    linarith
  calc
    _ = ∑ _ : Fin M, p * (1 / (M : ℝ)) * Real.exp (-1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [mp.ne']
    _ ≤ _ := Finset.sum_le_sum (fun t _ => by rw [each]; exact mul_le_mul_of_nonneg_left (bound t) (by positivity))

private theorem mark_both_mass {x y : Fin n} (different : x ≠ y) :
    (auxLaw n p p0 p1 m).mass (fun sample => mark sample x ∧ mark sample y) = p ^ 2 := by
  let test (i : Fin n) (s : SiteSample M) : Prop := if i = x ∨ i = y then s.1 = true else True
  have layout : (fun sample : Sample n M => mark sample x ∧ mark sample y) = fun sample =>
      ∀ i, test i (sample i) := by
    funext sample
    apply propext
    constructor
    · intro both i
      by_cases hx : i = x
      · subst i; simpa [test, mark] using both.1
      · by_cases hy : i = y
        · subst i; simpa [test, mark] using both.2
        · simp [test, hx, hy]
    · intro all
      exact ⟨by simpa [test, mark] using all x, by simpa [test, mark] using all y⟩
  rw [layout, auxLaw, mass_all_coordinates]
  let s := (Finset.univ : Finset (Fin n)).erase x
  let r := s.erase y
  have sx : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have sy : y ∈ s := Finset.mem_erase.mpr ⟨Ne.symm different, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ sx, ← Finset.mul_prod_erase s _ sy]
  have f (i : Fin n) (off : i ∈ r) : (siteLaw p p0 p1 m).mass (test i) = 1 := by
    have hx : i ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp off).2).1
    have hy : i ≠ y := (Finset.mem_erase.mp off).1
    simp [test, hx, hy]
  rw [Finset.prod_congr rfl f]
  simp [test, siteLaw_mass_mark, pow_two]

theorem auxLaw_mark_pair {x y : Fin n} (different : x ≠ y) :
    (auxLaw n p p0 p1 m).mass (fun sample => mark sample x ∧ mark sample y) = p ^ 2 :=
  mark_both_mass p0 p1 m different

theorem auxLaw_mark_single (x : Fin n) :
    (auxLaw n p p0 p1 m).mass (fun sample => mark sample x) = p := by
  let test (i : Fin n) (s : SiteSample M) : Prop := if i = x then s.1 = true else True
  have layout : (fun sample : Sample n M => mark sample x) = fun sample => ∀ i, test i (sample i) := by
    funext sample
    apply propext
    constructor
    · intro hit i
      by_cases eq : i = x
      · subst i
        simpa [test, mark] using hit
      · simp [test, eq]
    · intro all
      simpa [test, mark] using all x
  rw [layout, auxLaw, mass_all_coordinates, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  have no (i : Fin n) (away : i ∈ (Finset.univ : Finset (Fin n)).erase x) :
      (siteLaw p p0 p1 m).mass (test i) = 1 := by
    simp [test, (Finset.mem_erase.mp away).1]
  rw [Finset.prod_congr rfl no]
  simp [test, siteLaw_mass_mark]

end

end WeakTotalColoring.VirtualAuxiliary

