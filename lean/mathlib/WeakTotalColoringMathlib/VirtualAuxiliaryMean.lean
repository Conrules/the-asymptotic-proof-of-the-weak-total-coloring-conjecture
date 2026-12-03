import WeakTotalColoringMathlib.VirtualAuxiliaryLaw

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}

def neighborhood (G : Graph (Fin n)) (u : Fin n) : Finset (Fin n) :=
  (G.vertices.filter (G.adj u)).toFinset

@[simp] theorem mem_neighborhood (u v : Fin n) : v ∈ neighborhood G u ↔ G.Adj u v := by
  simp [neighborhood, G.mem_vertices, Graph.Adj]

theorem card_neighborhood (u : Fin n) : (neighborhood G u).card = G.degree u :=
  List.toFinset_card_of_nodup (G.vertices_nodup.filter _)

/-- Both the marked-neighbor event and its probability refer to the
fully active auxiliary experiment in Section 5. -/
def auxiliaryRetained (G : Graph (Fin n)) (outcome : Sample n M) (u : Fin n) : Prop :=
  retained G (fun _ => True) (mark outcome) (approve outcome) (before outcome) u

def retainedCount (G : Graph (Fin n)) (root : Fin n) (outcome : Sample n M) : Nat :=
  ((neighborhood G root).filter (auxiliaryRetained G outcome)).card

def auxiliaryEmpty (G : Graph (Fin n)) (root : Fin n) (outcome : Sample n M) : Prop :=
  noRetainedNeighbor G (fun _ => True) (mark outcome) (approve outcome) (before outcome) root

private theorem mass_not_mark_before {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M) (t : Fin M) :
    (siteLaw p p0 p1 m).mass (fun s => ¬ (s.1 = true ∧ s.2.1 < t)) =
      1 - p * ((t.val : ℝ) / M) := by
  let P := siteLaw p p0 p1 m
  let event : SiteSample M → Prop := fun s => s.1 = true ∧ s.2.1 < t
  have all : (fun s => event s ∨ ¬ event s) = fun _ => True := by
    funext s
    exact propext (iff_true_intro (Classical.em (event s)))
  have h := FiniteProbability.real_mass_disjoint_add P event (fun s => ¬ event s) (fun _ hit no => no hit)
  rw [all, RealFiniteProbability.mass_const, if_pos trivial] at h
  change 1 = _ at h
  rw [show P.mass event = p * ((t.val : ℝ) / M) from siteLaw_mass_mark_before p0 p1 m t] at h
  linarith

private theorem prod_ite_in_neighborhood (u : Fin n) (a : ℝ) :
    (∏ v ∈ (Finset.univ : Finset (Fin n)).erase u, if G.Adj u v then a else 1) =
      a ^ (G.degree u) := by
  rw [← Finset.prod_filter]
  have eq : ((Finset.univ : Finset (Fin n)).erase u).filter (G.Adj u) = neighborhood G u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborhood]
    exact ⟨And.right, fun h => ⟨Ne.symm (G.adj_ne h), h⟩⟩
  rw [eq, Finset.prod_const, card_neighborhood]

theorem retained_at_priority_mass {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M)
    (u : Fin n) (t : Fin M) :
    (auxLaw n p p0 p1 m).mass (fun outcome => auxiliaryRetained G outcome u ∧ (outcome u).2.1 = t) =
      p * (1 / (M : ℝ)) * Real.exp (-(t.val : ℝ) / M) *
        (1 - p * ((t.val : ℝ) / M)) ^ (G.degree u) := by
  let test (v : Fin n) (s : SiteSample M) : Prop :=
    if v = u then (s.1 = true ∧ s.2.1 = t ∧ s.2.2 = true)
    else if G.Adj u v then ¬ (s.1 = true ∧ s.2.1 < t) else True
  have shape : (fun outcome : Sample n M => auxiliaryRetained G outcome u ∧ (outcome u).2.1 = t) =
      fun outcome => ∀ v, test v (outcome v) := by
    funext outcome
    apply propext
    constructor
    · rintro ⟨⟨_, hit, ok, clean⟩, time⟩ v
      by_cases uv : v = u
      · subst v
        simpa [test, mark, approve] using And.intro hit (And.intro time ok)
      · by_cases edge : G.Adj u v
        · simp only [test, if_neg uv, if_pos edge]
          rintro ⟨markV, early⟩
          exact clean v edge ⟨trivial, markV, by simpa only [before, time] using early⟩
        · simp [test, uv, edge]
    · intro good
      have h : (outcome u).1 = true ∧ (outcome u).2.1 = t ∧ (outcome u).2.2 = true := by simpa [test] using good u
      refine ⟨⟨trivial, h.1, h.2.2, ?_⟩, h.2.1⟩
      intro v edge blocked
      have vu := Ne.symm (G.adj_ne edge)
      have clear : ¬ ((outcome v).1 = true ∧ (outcome v).2.1 < t) := by
        simpa only [test, if_neg vu, if_pos edge] using good v
      exact clear ⟨blocked.2.1, by simpa only [before, h.2.1] using blocked.2.2⟩
  rw [shape, auxLaw, mass_all_coordinates, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
  have row (v : Fin n) (hv : v ∈ (Finset.univ : Finset (Fin n)).erase u) :
      (siteLaw p p0 p1 m).mass (test v) = if G.Adj u v then 1 - p * ((t.val : ℝ) / M) else 1 := by
    have away := (Finset.mem_erase.mp hv).1
    by_cases edge : G.Adj u v
    · simpa only [test, if_neg away, if_pos edge] using mass_not_mark_before p0 p1 m t
    · simp [test, away, edge]
  rw [Finset.prod_congr rfl row, prod_ite_in_neighborhood]
  have center : (siteLaw p p0 p1 m).mass (test u) = p * (1 / (M : ℝ)) * Real.exp (-(t.val : ℝ) / M) := by
    simpa [test] using siteLaw_mass_mark_and_approve_at p0 p1 m t
  rw [center]

private theorem expectation_sum {Ω I : Type*} (P : RealFiniteProbability Ω) (s : Finset I)
    (f : I → Ω → ℝ) :
    P.expectation (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expectation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [P.expectation_add, ih]

private theorem retainedCount_expectation_eq (P : RealFiniteProbability (Sample n M)) (root : Fin n) :
    P.expectation (fun outcome => (retainedCount G root outcome : ℝ)) =
      ∑ v ∈ neighborhood G root, P.mass (fun outcome => auxiliaryRetained G outcome v) := by
  have eq : (fun outcome : Sample n M => (retainedCount G root outcome : ℝ)) =
      fun outcome => ∑ v ∈ neighborhood G root, @ite ℝ (auxiliaryRetained G outcome v) (Classical.propDecidable _) 1 0 := by
    funext outcome
    rw [← Finset.sum_filter]
    simp [retainedCount]
  rw [eq, expectation_sum]
  rfl

/-- In the finite auxiliary experiment, the mean number of retained
neighbors exceeds the limiting constant by at most the grid error. -/
theorem retainedCount_mean_upper (regular : G.Regular D) (degree : 0 < D) (grid : 4 ≤ M)
    (m : 0 < M) (root : Fin n) :
    let p := 1 / (D : ℝ)
    let P := auxLaw n p (by positivity) (by
      have d : (1 : ℝ) ≤ D := by exact_mod_cast Nat.succ_le_of_lt degree
      exact div_le_one_of_le₀ d (by positivity)) m
    P.expectation (fun outcome => (retainedCount G root outcome : ℝ)) ≤
      VirtualColoring.retentionLimit + 2 / (M : ℝ) := by
  let p := 1 / (D : ℝ)
  have d : (0 : ℝ) < D := by exact_mod_cast degree
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.succ_le_of_lt degree
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := div_le_one_of_le₀ d1 d.le
  let P := auxLaw n p p0 p1 m
  let F := (∑ t : Fin M, Real.exp (-2 * (t.val : ℝ) / M)) / (M : ℝ)
  have estimate (u : Fin n) : P.mass (fun outcome => auxiliaryRetained G outcome u) ≤ p * F := by
    let event := fun t (outcome : Sample n M) => auxiliaryRetained G outcome u ∧ (outcome u).2.1 = t
    have rt : (fun outcome : Sample n M => auxiliaryRetained G outcome u) =
        fun outcome => ∃ t ∈ (Finset.univ : Finset (Fin M)), event t outcome := by
      funext outcome
      apply propext
      exact ⟨fun h => ⟨(outcome u).2.1, Finset.mem_univ _, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    rw [rt, FiniteProbability.real_mass_union_unique P Finset.univ event
      (fun sample a b _ _ ha hb => ha.2.symm.trans hb.2)]
    have term (t : Fin M) : P.mass (event t) ≤ p * (1 / (M : ℝ)) * Real.exp (-2 * (t.val : ℝ) / M) := by
      rw [show P.mass (event t) = _ from retained_at_priority_mass (G := G) p0 p1 m u t, regular u]
      let s : ℝ := (t.val : ℝ) / M
      have s0 : 0 ≤ s := by positivity
      have s1 : s ≤ 1 := by
        apply div_le_one_of_le₀
        · exact_mod_cast t.isLt.le
        · positivity
      have unit : 0 ≤ 1 - p * s := sub_nonneg.mpr
        (by simpa only [one_mul] using mul_le_mul p1 s1 s0 zero_le_one)
      have pD : p * (D : ℝ) = 1 := by dsimp [p]; field_simp
      have product : (1 - p * s) ^ D ≤ Real.exp (-s) := by
        have each : 1 - p * s ≤ Real.exp (-(p * s)) := by linarith [Real.add_one_le_exp (-(p * s))]
        calc
          _ ≤ Real.exp (-(p * s)) ^ D := pow_le_pow_left₀ unit each _
          _ = _ := by
            rw [← Real.exp_nat_mul]
            congr 1
            calc
              _ = -(p * (D : ℝ)) * s := by ring
              _ = _ := by rw [pD]; ring
      have h := mul_le_mul_of_nonneg_left product
        (show 0 ≤ p * (1 / (M : ℝ)) * Real.exp (-(t.val : ℝ) / M) by positivity)
      apply h.trans_eq
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [s]
      ring
    calc
      _ ≤ ∑ t : Fin M, p * (1 / (M : ℝ)) * Real.exp (-2 * (t.val : ℝ) / M) :=
        Finset.sum_le_sum (fun t _ => term t)
      _ = _ := by rw [← Finset.mul_sum]; unfold F; ring
  have gridBound : F ≤ VirtualColoring.retentionLimit + 2 / (M : ℝ) := by
    have abs : |F - VirtualColoring.retentionLimit| ≤ 2 / (M : ℝ) := by
      unfold F
      rw [Fin.sum_univ_eq_sum_range (fun j : Nat => Real.exp (-2 * (j : ℝ) / M))]
      exact VirtualColoring.priority_average_error grid
    linarith only [le_abs_self (F - VirtualColoring.retentionLimit), abs]
  change P.expectation _ ≤ _
  rw [retainedCount_expectation_eq]
  calc
    _ ≤ ∑ _ ∈ neighborhood G root, p * F := Finset.sum_le_sum (fun u _ => estimate u)
    _ = F := by
      rw [Finset.sum_const, nsmul_eq_mul, card_neighborhood, regular root]
      dsimp [p]
      field_simp
    _ ≤ _ := gridBound

end

end WeakTotalColoring.VirtualAuxiliary

