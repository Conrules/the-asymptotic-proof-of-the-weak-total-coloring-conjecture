import WeakTotalColoringMathlib.VirtualAuxiliaryMarkCoupling
import WeakTotalColoringMathlib.VirtualAuxiliaryLaw
import WeakTotalColoringMathlib.FiniteProductComparison

namespace WeakTotalColoring.VirtualAuxiliary

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (m : 0 < M)

def heterogeneousAuxLaw (p : Fin n → ℝ) (p0 : ∀ w, 0 ≤ p w) (p1 : ∀ w, p w ≤ 1) :
    RealFiniteProbability (Sample n M) :=
  independentTrials (fun w => siteLaw (p w) (p0 w) (p1 w) m)

private theorem boolLaw_mass_congr (P Q : RealFiniteProbability Bool)
    (rate : P.mass (fun b => b = true) = Q.mass (fun b => b = true)) (event : Bool → Prop) :
    P.mass event = Q.mass event := by
  rw [mass_bool_eq_bernoulli P event,mass_bool_eq_bernoulli Q event]
  have coins (a b : ℝ) (h : a = b) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
      bernoulli a a0 a1 = bernoulli b b0 b1 := by subst a; rfl
  rw [coins _ _ rate _ _ _ _]

private theorem projectClockPair_mass_eq (P : RealFiniteProbability (Bool × Bool)) (read : Bool × Bool → Bool)
    {rate : ℝ} (p0 : 0 ≤ rate) (p1 : rate ≤ 1) (rateEq : P.mass (fun b => read b = true) = rate)
    (event : SiteSample M → Prop) :
    (independentPair P (clockSiteLaw m)).mass (fun z => event (read z.1,z.2)) =
      (siteLaw rate p0 p1 m).mass event := by
  rw [← mass_map (independentPair P (clockSiteLaw m)) (fun z => (read z.1,z.2))]
  apply mass_eq_of_point_masses
  intro s
  rw [mass_map]
  have left : (fun z : (Bool × Bool) × (Fin M × Bool) => (read z.1,z.2) = s) =
      fun z => read z.1 = s.1 ∧ z.2 = s.2 := by
    funext z
    exact propext Prod.ext_iff
  have right : (fun z : SiteSample M => z = s) = fun z => z.1 = s.1 ∧ z.2 = s.2 := by
    funext z
    exact propext Prod.ext_iff
  rw [left,right,mass_independentPair P (clockSiteLaw m) (fun z => read z = s.1) (fun z => z = s.2),
    siteLaw_mass_mark_clock rate p0 p1 m (fun z => z = s.1) (fun z => z = s.2)]
  congr 1
  rw [← mass_map P read (fun z => z = s.1)]
  apply boolLaw_mass_congr
  rw [mass_map,mass_bernoulli_eq_prob]
  exact rateEq

/-- Uniform rate perturbations of independent marks change the
neighborhood event in proportion to its one-site and two-site
influence weights. The grid times and approvals are shared. -/
theorem heterogeneousAuxLaw_mark_error
    (p q : Fin n → ℝ) (p0 : ∀ w, 0 ≤ p w) (p1 : ∀ w, p w ≤ 1)
    (q0 : ∀ w, 0 ≤ q w) (q1 : ∀ w, q w ≤ 1)
    (regular : G.Regular D) {δ π : ℝ}
    (close : ∀ w, |p w-q w| ≤ δ) (pπ : ∀ w, p w ≤ π) (qπ : ∀ w, q w ≤ π)
    (root : Fin n) :
    |(heterogeneousAuxLaw m p p0 p1).mass (fun s => noRetainedNeighbor G (fun _ => True)
      (mark s) (approve s) (before s) root) -
      (heterogeneousAuxLaw m q q0 q1).mass (fun s => noRetainedNeighbor G (fun _ => True)
        (mark s) (approve s) (before s) root)| ≤ (D:ℝ)*δ+(D:ℝ)^2*(δ*π) := by
  let couple (w : Fin n) := coupledBernoulli (p w) (q w) (p0 w) (p1 w) (q0 w) (q1 w)
  let draw (w : Fin n) := independentPair (couple w) (clockSiteLaw m)
  let J := finiteTrials draw
  let left (s : Fin n → (Bool × Bool) × (Fin M × Bool)) (w : Fin n) := (s w).1.1 = true
  let right (s : Fin n → (Bool × Bool) × (Fin M × Bool)) (w : Fin n) := (s w).1.2 = true
  let keeps (s : Fin n → (Bool × Bool) × (Fin M × Bool)) (w : Fin n) := (s w).2.2 = true
  let earlier (s : Fin n → (Bool × Bool) × (Fin M × Bool)) (u v : Fin n) := (s u).2.1 < (s v).2.1
  let read (select : Bool × Bool → Bool) (s : (Bool × Bool) × (Fin M × Bool)) : SiteSample M :=
    (select s.1,s.2)
  have readAll (select : Bool × Bool → Bool) (a : Fin n → ℝ) (a0 : ∀ w, 0 ≤ a w) (a1 : ∀ w, a w ≤ 1)
      (eq : ∀ w, (couple w).mass (fun b => select b = true) = a w)
      (event : Sample n M → Prop) :
      J.mass (fun s => event (fun w => read select (s w))) = (heterogeneousAuxLaw m a a0 a1).mass event := by
    rw [mass_finiteTrials_map_each draw (fun _ => read select) event]
    refine (mass_finiteTrials_replace _ (fun w => siteLaw (a w) (a0 w) (a1 w) m) (fun w test => ?_) _).trans
      (mass_finiteTrials_eq_independentTrials _ _)
    rw [mass_map]
    exact projectClockPair_mass_eq m (couple w) select (a0 w) (a1 w) (eq w) test
  have leftMass := readAll Prod.fst p p0 p1 (fun w => coupledBernoulli_mass_a (p0 w) (p1 w) (q0 w) (q1 w))
    (fun s => noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (before s) root)
  have rightMass := readAll Prod.snd q q0 q1 (fun w => coupledBernoulli_mass_b (p0 w) (p1 w) (q0 w) (q1 w))
    (fun s => noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (before s) root)
  have point (w : Fin n) : (draw w).mass (fun z => ¬ (z.1.1 = true ↔ z.1.2 = true)) = |p w-q w| := by
    rw [mass_independentPair_fst (couple w) (clockSiteLaw m) (fun z => ¬ (z.1 = true ↔ z.2 = true))]
    refine (mass_congr_event (couple w) (b := fun z => z.1 ≠ z.2) ?_).trans
      (coupledBernoulli_mismatch (p0 w) (p1 w) (q0 w) (q1 w))
    intro z
    obtain ⟨x,y⟩ := z
    cases x <;> cases y <;> simp
  have union (w : Fin n) : (draw w).mass (fun z => z.1.1 = true ∨ z.1.2 = true) = max (p w) (q w) := by
    rw [mass_independentPair_fst (couple w) (clockSiteLaw m) (fun z => z.1 = true ∨ z.2 = true),
      coupledBernoulli_union]
  have hsmall (z : Fin n) : J.mass (fun s => ¬ (left s z ↔ right s z)) ≤ δ := by
    rw [mass_finiteTrials_coordinate draw z (fun s => ¬ (s.1.1 = true ↔ s.1.2 = true)),point]
    exact close z
  have hjoint (y z : Fin n) (different : y ≠ z) :
      J.mass (fun s => ¬ (left s z ↔ right s z) ∧ (left s y ∨ right s y)) ≤ δ*π := by
    rw [mass_finiteTrials_coordinates draw different.symm (fun s => ¬ (s.1.1 = true ↔ s.1.2 = true))
      (fun s => s.1.1 = true ∨ s.1.2 = true),point,union]
    exact mul_le_mul (close z) (max_le (pπ y) (qπ y)) (le_trans (p0 y) (le_max_left _ _))
      ((abs_nonneg _).trans (close z))
  rw [← leftMass,← rightMass]
  exact auxiliary_mark_law_comparison J left right keeps earlier regular hsmall hjoint root

end
end WeakTotalColoring.VirtualAuxiliary
