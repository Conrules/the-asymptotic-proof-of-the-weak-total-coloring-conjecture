import WeakTotalColoring.VirtualAuxiliary
import WeakTotalColoringMathlib.BernoulliCount

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

universe u

/-- If two events agree outside a third event, their probability
difference is bounded by the mass of that third event. -/
theorem mass_abs_sub_le_of_agreement {Ω : Type u} (P : RealFiniteProbability Ω)
    (p q error : Ω → Prop) (agree : ∀ ω, ¬ error ω → (p ω ↔ q ω)) :
    |P.mass p - P.mass q| ≤ P.mass error := by
  have upper (a b : Ω → Prop) (h : ∀ ω, ¬ error ω → (a ω ↔ b ω)) :
      P.mass a ≤ P.mass b + P.mass error := by
    unfold RealFiniteProbability.mass
    rw [← P.expectation_add]
    apply P.expectation_mono_of_almostSure
    intro row _ _
    by_cases bad : error row.1
    · by_cases ha : a row.1 <;> by_cases hb : b row.1 <;> simp [bad, ha, hb]
    · have h := h row.1 bad
      by_cases ha : a row.1 <;> simp [bad, ha, ← h]
  have forward := upper p q agree
  have backward := upper q p (fun ω hw => (agree ω hw).symm)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {n D : Nat} (G : Graph (Fin n))

/-- The set of common neighbors in the finite graph enumeration. -/
def commonNeighbors (x z : Fin n) : Finset (Fin n) :=
  (G.vertices.filter (fun y => G.adj x y && G.adj z y)).toFinset

theorem mem_commonNeighbors (x z y : Fin n) :
    y ∈ commonNeighbors G x z ↔ G.Adj x y ∧ G.Adj z y := by
  simp [commonNeighbors, Graph.Adj, G.mem_vertices]

theorem commonNeighbors_card (x z : Fin n) : (commonNeighbors G x z).card = G.codegree x z :=
  List.toFinset_card_of_nodup (G.vertices_nodup.filter _)

private theorem codegree_le_degree (x z : Fin n) : G.codegree x z ≤ G.degree x := by
  apply (List.filter_sublist.nodup G.vertices_nodup).length_le_of_subset
  intro y h
  obtain ⟨hy, hEdges⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨hy, (Bool.and_eq_true_iff.mp hEdges).1⟩

private def neigh (x : Fin n) : Finset (Fin n) := (G.vertices.filter (G.adj x)).toFinset

private theorem mem_neigh {x y : Fin n} : y ∈ neigh G x ↔ G.Adj x y := by
  simp [neigh, Graph.Adj, G.mem_vertices]

private theorem neigh_card (x : Fin n) : (neigh G x).card = G.degree x :=
  List.toFinset_card_of_nodup (G.vertices_nodup.filter _)

private theorem sum_ite_neigh (x : Fin n) (a : ℝ) :
    (∑ y : Fin n, if G.Adj x y then a else 0) = (G.degree x : ℝ) * a := by
  rw [← Finset.sum_filter]
  have eq : (Finset.univ.filter (G.Adj x)) = neigh G x := by
    ext y
    simp [mem_neigh]
  rw [eq, Finset.sum_const, nsmul_eq_mul, neigh_card]

theorem sum_codegree_regular (regular : G.Regular D) (x : Fin n) :
    (∑ z : Fin n, (G.codegree x z : ℝ)) = (D : ℝ) ^ 2 := by
  have weight (z : Fin n) : (G.codegree x z : ℝ) =
      ∑ y : Fin n, if G.Adj x y ∧ G.Adj z y then (1 : ℝ) else 0 := by
    rw [← commonNeighbors_card, ← Finset.sum_filter]
    have eq : (Finset.univ.filter fun y => G.Adj x y ∧ G.Adj z y) = commonNeighbors G x z := by
      ext y
      simp [mem_commonNeighbors]
    rw [eq]
    simp
  simp_rw [weight]
  rw [Finset.sum_comm]
  have row (y : Fin n) : (∑ z : Fin n, if G.Adj x y ∧ G.Adj z y then (1 : ℝ) else 0) =
      if G.Adj x y then (D : ℝ) else 0 := by
    by_cases h : G.Adj x y
    · have symm (z : Fin n) : G.Adj z y ↔ G.Adj y z := ⟨G.adj_symm, G.adj_symm⟩
      simp only [h, true_and, if_true, symm]
      rw [sum_ite_neigh G y 1, regular y, mul_one]
    · simp [h]
  simp_rw [row]
  rw [sum_ite_neigh, regular x, pow_two]

/-- The per-site influence bound in the auxiliary experiment. -/
def siteInfluence (p : ℝ) (x z : Fin n) : ℝ :=
  if G.Adj x z then p else p ^ 2 * G.codegree x z

theorem siteInfluence_nonneg {p : ℝ} (hp : 0 ≤ p) (x z : Fin n) :
    0 ≤ siteInfluence G p x z := by
  unfold siteInfluence
  split <;> positivity

theorem influence_mass_le {Ω : Type u} (P : RealFiniteProbability Ω) (marked : Ω → Fin n → Prop)
    {p : ℝ} (single : ∀ z, P.mass (fun ω => marked ω z) = p)
    (pair : ∀ x z, x ≠ z → P.mass (fun ω => marked ω x ∧ marked ω z) = p ^ 2)
    (x z : Fin n) :
    P.mass (fun ω => influences G (marked ω) x z) ≤ siteInfluence G p x z := by
  by_cases h : G.Adj x z
  · rw [siteInfluence, if_pos h, ← single z]
    exact P.mass_mono_of_event_imp (fun _ hw => hw.1)
  · rw [siteInfluence, if_neg h]
    have subset : ∀ ω, influences G (marked ω) x z →
        ∃ y ∈ commonNeighbors G x z, marked ω z ∧ marked ω y := by
      rintro ω ⟨markZ, impossible | ⟨y, hx, hz, markY⟩⟩
      · exact False.elim (h impossible)
      · exact ⟨y, (mem_commonNeighbors G x z y).mpr ⟨hx, G.adj_symm hz⟩, markZ, markY⟩
    refine (P.mass_mono_of_event_imp subset).trans ((P.mass_exists_finset_le (commonNeighbors G x z)
      (fun y ω => marked ω z ∧ marked ω y)).trans ?_)
    have each (y : Fin n) (hy : y ∈ commonNeighbors G x z) :
        P.mass (fun ω => marked ω z ∧ marked ω y) = p ^ 2 :=
      pair z y (G.adj_ne ((mem_commonNeighbors G x z y).mp hy).2)
    rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul, commonNeighbors_card, mul_comm]

theorem probability_change_le_single_toggle {Ω : Type u} (P : RealFiniteProbability Ω)
    (marked approved : Ω → Fin n → Prop) (earlier : Ω → Fin n → Fin n → Prop)
    {p : ℝ} (single : ∀ z, P.mass (fun ω => marked ω z) = p)
    (pair : ∀ x z, x ≠ z → P.mass (fun ω => marked ω x ∧ marked ω z) = p ^ 2)
    (x z : Fin n) (a b : Fin n → Prop) (outside : ∀ y, y ≠ z → (a y ↔ b y)) :
    |P.mass (fun ω => noRetainedNeighbor G a (marked ω) (approved ω) (earlier ω) x) -
      P.mass (fun ω => noRetainedNeighbor G b (marked ω) (approved ω) (earlier ω) x)| ≤ siteInfluence G p x z := by
  exact (mass_abs_sub_le_of_agreement P _ _ (fun ω => influences G (marked ω) x z)
    (fun ω no => noRetainedNeighbor_single_toggle G a b (marked ω) (approved ω) (earlier ω) x z outside no)).trans
    (influence_mass_le G P marked single pair x z)

/-- The squared influence over all sites is small because total codegree
is (D^2), regardless of the number of vertices. -/
theorem siteInfluence_sq_sum (regular : G.Regular D) {p : ℝ} (x : Fin n) :
    (∑ z : Fin n, (siteInfluence G p x z) ^ 2) ≤ p ^ 2 * D + p ^ 4 * (D : ℝ) ^ 3 := by
  have term (z : Fin n) : (siteInfluence G p x z) ^ 2 ≤
      (if G.Adj x z then p ^ 2 else 0) + p ^ 4 * (D : ℝ) * G.codegree x z := by
    have cd : (G.codegree x z : ℝ) ≤ D := by exact_mod_cast (codegree_le_degree G x z).trans_eq (regular x)
    have c0 : (0 : ℝ) ≤ G.codegree x z := by positivity
    by_cases adjacent : G.Adj x z
    · rw [siteInfluence, if_pos adjacent, if_pos adjacent]
      exact le_add_of_nonneg_right (by positivity)
    · rw [siteInfluence, if_neg adjacent, if_neg adjacent, zero_add]
      calc
        _ = p ^ 4 * (G.codegree x z : ℝ) * G.codegree x z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cd (by positivity)) c0
  calc
    _ ≤ ∑ z : Fin n, ((if G.Adj x z then p ^ 2 else 0) + p ^ 4 * (D : ℝ) * G.codegree x z) :=
      Finset.sum_le_sum (fun z _ => term z)
    _ = _ := by rw [Finset.sum_add_distrib, sum_ite_neigh, ← Finset.mul_sum, regular x,
      sum_codegree_regular G regular x]; ring

end

end WeakTotalColoring.VirtualAuxiliary

