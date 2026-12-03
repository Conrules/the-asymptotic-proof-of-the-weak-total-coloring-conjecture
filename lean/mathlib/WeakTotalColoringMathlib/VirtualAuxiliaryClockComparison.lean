import WeakTotalColoringMathlib.VirtualAuxiliaryRateComparison
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.VirtualAuxiliary

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (m : 0 < M)

theorem siteLaw_uniform_time_mass (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (t : Fin M) :
    (siteLaw p p0 p1 m).mass (fun s => s.2.1 = t) = 1/(M:ℝ) := by
  have h := siteLaw_mass_mark_clock p p0 p1 m (fun _ => True) (fun s => s.1 = t)
  simp only [true_and,mass_const,if_true,one_mul] at h
  rw [h]
  unfold clockSiteLaw RealFiniteProbability.mass
  rw [expectation_bind]
  simp only [expectation_map]
  change (FiniteProbability.uniformFin M m).toReal.expectation
    (fun u => (approvalLaw u).expectation (fun _ => @ite ℝ (u = t) (Classical.propDecidable _) 1 0)) = _
  simp only [expectation_const]
  exact (FiniteProbability.uniformFin_mass_unique _ m (fun u => u = t)
    (fun _ _ a b => a.trans b.symm)).trans (by simp)

def beforeWithTies (outcome : Sample n M) (u v : Fin n) : Prop :=
  before outcome u v ∨ ((outcome u).2.1 = (outcome v).2.1 ∧ u < v)

/-- The deterministic tie rule matters only at a grid collision
between a tested neighbor and one of its neighbors. -/
theorem heterogeneousAuxLaw_tie_error (p : Fin n → ℝ) (p0 : ∀ w, 0 ≤ p w) (p1 : ∀ w, p w ≤ 1)
    (regular : G.Regular D) (root : Fin n) :
    |(heterogeneousAuxLaw m p p0 p1).mass (fun s => noRetainedNeighbor G (fun _ => True)
      (mark s) (approve s) (beforeWithTies s) root) -
      (heterogeneousAuxLaw m p p0 p1).mass (fun s => noRetainedNeighbor G (fun _ => True)
        (mark s) (approve s) (before s) root)| ≤ (D:ℝ)^2/(M:ℝ) := by
  let trials (w : Fin n) := siteLaw (p w) (p0 w) (p1 w) m
  let P := finiteTrials trials
  let clash (v w : Fin n) (s : Sample n M) := (s v).2.1 = (s w).2.1
  let tie (s : Sample n M) := ∃ v ∈ neighbors G root, ∃ w ∈ neighbors G v, clash v w s
  have row (v w : Fin n) (different : v ≠ w) : P.mass (clash v w) ≤ 1/(M:ℝ) := by
    have e : clash v w = fun s => ∃ t ∈ (Finset.univ : Finset (Fin M)), (s v).2.1 = t ∧ (s w).2.1 = t := by
      funext s
      exact propext ⟨fun a => ⟨(s v).2.1,Finset.mem_univ _,rfl,a.symm⟩,fun ⟨_,_,a,b⟩ => a.trans b.symm⟩
    rw [e]
    refine (P.mass_exists_finset_le Finset.univ _).trans ?_
    have eq (t : Fin M) : P.mass (fun s => (s v).2.1 = t ∧ (s w).2.1 = t) = (1/(M:ℝ))*(1/(M:ℝ)) := by
      rw [mass_finiteTrials_coordinates trials different (fun a => a.2.1 = t) (fun a => a.2.1 = t)]
      exact congrArg₂ (·*·) (siteLaw_uniform_time_mass m (p v) (p0 v) (p1 v) t)
        (siteLaw_uniform_time_mass m (p w) (p0 w) (p1 w) t)
    simp_rw [eq]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast m.ne'
    field_simp [M0]
    norm_num
  have tied : P.mass tie ≤ (D:ℝ)^2/(M:ℝ) := by
    refine (P.mass_exists_finset_le (neighbors G root) _).trans ?_
    calc
      _ ≤ ∑ v ∈ neighbors G root, ∑ w ∈ neighbors G v, 1/(M:ℝ) := Finset.sum_le_sum (fun v _ =>
        (P.mass_exists_finset_le (neighbors G v) _).trans
          (Finset.sum_le_sum (fun w hw => row v w (G.adj_ne ((mem_neighbors G v w).mp hw)))))
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,neighbors_card]
        simp_rw [show ∀ v, G.degree v = D from regular, Finset.sum_const,nsmul_eq_mul,neighbors_card,
          show G.degree root = D from regular root]
        ring
  have localAgreement (s : Sample n M) (ht : ¬ tie s) :
      noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (beforeWithTies s) root ↔
        noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (before s) root := by
    have same (v w : Fin n) (edge : G.Adj root v) (adj : G.Adj v w) :
        beforeWithTies s w v ↔ before s w v := by
      have ne : (s v).2.1 ≠ (s w).2.1 :=
        fun h => ht ⟨v,(mem_neighbors G root v).mpr edge,w,(mem_neighbors G v w).mpr adj,h⟩
      simp only [beforeWithTies]
      exact ⟨fun h => h.elim id (fun t => (ne t.1.symm).elim),Or.inl⟩
    have retainedEq (v : Fin n) (edge : G.Adj root v) :
        retained G (fun _ => True) (mark s) (approve s) (beforeWithTies s) v ↔
          retained G (fun _ => True) (mark s) (approve s) (before s) v := by
      constructor
      · rintro ⟨h,used,yes,keep⟩
        exact ⟨h,used,yes,fun w adj bad => keep w adj ⟨bad.1,bad.2.1,(same v w edge adj).mpr bad.2.2⟩⟩
      · rintro ⟨h,used,yes,keep⟩
        exact ⟨h,used,yes,fun w adj bad => keep w adj ⟨bad.1,bad.2.1,(same v w edge adj).mp bad.2.2⟩⟩
    exact ⟨fun h v adj keep => h v adj ((retainedEq v adj).mpr keep),
      fun h v adj keep => h v adj ((retainedEq v adj).mp keep)⟩
  unfold heterogeneousAuxLaw
  rw [← mass_finiteTrials_eq_independentTrials,← mass_finiteTrials_eq_independentTrials]
  exact (mass_abs_sub_le_of_agreement P _ _ tie localAgreement).trans tied

theorem siteLaw_mass_gate (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (active : Prop)
    (event : SiteSample M → Prop) :
    (siteLaw p p0 p1 m).mass (fun z => event (if active then z.1 else false,z.2)) =
      (siteLaw (if active then p else 0) (by split <;> positivity)
        (by split <;> linarith only [p1]) m).mass event := by
  by_cases h : active
  · simp [h]
  · simp only [if_neg h]
    rw [← mass_map (siteLaw p p0 p1 m) (fun z => (false,z.2))]
    apply mass_eq_of_point_masses
    intro v
    rw [mass_map]
    have left : (fun s : SiteSample M => (false,s.2) = v) = fun s => false = v.1 ∧ s.2 = v.2 := by
      funext s
      exact propext Prod.ext_iff
    have right : (fun s : SiteSample M => s = v) = fun s => s.1 = v.1 ∧ s.2 = v.2 := by
      funext s
      exact propext Prod.ext_iff
    rw [left,right,siteLaw_mass_mark_clock p p0 p1 m (fun _ => false = v.1) (fun x => x = v.2),
      siteLaw_mass_mark_clock 0 _ _ m (fun a => a = v.1) (fun x => x = v.2)]
    congr 1
    cases v.1 <;> simp [RealFiniteProbability.bernoulli,RealFiniteProbability.mass,RealFiniteProbability.expectation,
      RealFiniteProbability.weightedSum]

theorem heterogeneousAuxLaw_gate_eq (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (eligible : Fin n → Prop) (root : Fin n) :
    (auxLaw n p p0 p1 m).mass (fun s => noRetainedNeighbor G eligible (mark s) (approve s) (before s) root) =
      (heterogeneousAuxLaw m (fun w => if eligible w then p else 0)
        (fun w => by split <;> positivity) (fun w => by split <;> linarith only [p1])).mass
          (fun s => noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (before s) root) := by
  let P (w : Fin n) := siteLaw p p0 p1 m
  let Q (w : Fin n) := siteLaw (if eligible w then p else 0) (by split <;> positivity)
    (by split <;> linarith only [p1]) m
  let gate (w : Fin n) (s : SiteSample M) : SiteSample M := (if eligible w then s.1 else false,s.2)
  let test (s : Sample n M) := noRetainedNeighbor G (fun _ => True) (mark s) (approve s) (before s) root
  have agree (s : Sample n M) : noRetainedNeighbor G eligible (mark s) (approve s) (before s) root ↔
      test (fun w => gate w (s w)) := by
    have markEq (w : Fin n) : (gate w (s w)).1 = true ↔ eligible w ∧ (s w).1 = true := by
      by_cases h : eligible w <;> simp [gate,h]
    unfold test noRetainedNeighbor retained
    simp only [mark,approve,before,gate,markEq,true_and,and_assoc]
  change (independentTrials P).mass _ = (independentTrials Q).mass test
  rw [← mass_finiteTrials_eq_independentTrials P,← mass_finiteTrials_eq_independentTrials Q]
  refine (mass_congr_event (finiteTrials P) agree).trans ?_
  rw [mass_finiteTrials_map_each P gate test]
  apply mass_finiteTrials_replace
  intro w e
  rw [mass_map]
  exact siteLaw_mass_gate m p p0 p1 (eligible w) e

end
end WeakTotalColoring.VirtualAuxiliary
