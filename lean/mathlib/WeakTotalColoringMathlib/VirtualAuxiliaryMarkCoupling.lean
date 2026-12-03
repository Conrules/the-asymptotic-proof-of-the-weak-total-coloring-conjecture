import WeakTotalColoring.VirtualMarkLocality
import WeakTotalColoringMathlib.VirtualAuxiliaryInfluence

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

universe u

variable {n D : Nat} {G : Graph (Fin n)} {Ω : Type u}

private def rootNeighbors (G : Graph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (G.vertices.filter (G.adj x)).toFinset

private theorem rootNeighbors_card (x : Fin n) : (rootNeighbors G x).card = G.degree x :=
  List.toFinset_card_of_nodup (G.vertices_nodup.filter _)

private theorem mem_rootNeighbors {x y : Fin n} : y ∈ rootNeighbors G x ↔ G.Adj x y := by
  simp [rootNeighbors, G.mem_vertices, Graph.Adj]

/-- A mark coupling need only control errors at neighbors and errors
that coincide with an occupied common neighbor. Thus the estimate is
independent of the total number of graph vertices. -/
theorem auxiliary_mark_law_comparison (P : RealFiniteProbability Ω)
    (a b approved : Ω → Fin n → Prop) (earlier : Ω → Fin n → Fin n → Prop)
    (regular : G.Regular D) {δ π : ℝ}
    (small : ∀ z, P.mass (fun ω => ¬ (a ω z ↔ b ω z)) ≤ δ)
    (joint : ∀ y z, y ≠ z → P.mass (fun ω => ¬ (a ω z ↔ b ω z) ∧ (a ω y ∨ b ω y)) ≤ δ * π)
    (root : Fin n) :
    |P.mass (fun ω => noRetainedNeighbor G (fun _ => True) (a ω) (approved ω) (earlier ω) root) -
      P.mass (fun ω => noRetainedNeighbor G (fun _ => True) (b ω) (approved ω) (earlier ω) root)| ≤
      (D : ℝ) * δ + (D : ℝ) ^ 2 * (δ * π) := by
  let diff := fun z ω => ¬ (a ω z ↔ b ω z)
  let meets := fun z y ω => diff z ω ∧ (a ω y ∨ b ω y)
  let near := fun ω => ∃ z ∈ rootNeighbors G root, diff z ω
  let farther := fun ω => ∃ z ∈ (Finset.univ : Finset (Fin n)), ∃ y ∈ commonNeighbors G root z, meets z y ω
  have witness (ω : Ω) (changed : markDisagreement G (a ω) (b ω) root) : near ω ∨ farther ω := by
    obtain ⟨z, hz, adj | ⟨y, hy, yz, active⟩⟩ := changed
    · exact .inl ⟨z, mem_rootNeighbors.mpr adj, hz⟩
    · exact .inr ⟨z, Finset.mem_univ _, y, (mem_commonNeighbors G root z y).mpr ⟨hy, G.adj_symm yz⟩, hz, active⟩
  have nearBound : P.mass near ≤ (D : ℝ) * δ := by
    calc
      _ ≤ ∑ z ∈ rootNeighbors G root, P.mass (diff z) := P.mass_exists_finset_le _ _
      _ ≤ ∑ _ ∈ rootNeighbors G root, δ := Finset.sum_le_sum fun z _ => small z
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, rootNeighbors_card, regular root]
  have farBound : P.mass farther ≤ (D : ℝ) ^ 2 * (δ * π) := by
    have each (z : Fin n) : P.mass (fun ω => ∃ y ∈ commonNeighbors G root z, meets z y ω) ≤
        (G.codegree root z : ℝ) * (δ * π) := by
      calc
        _ ≤ ∑ y ∈ commonNeighbors G root z, P.mass (meets z y) := P.mass_exists_finset_le _ _
        _ ≤ ∑ _ ∈ commonNeighbors G root z, δ * π := Finset.sum_le_sum (fun y hy =>
          joint y z (Ne.symm (G.adj_ne ((mem_commonNeighbors G root z y).mp hy).2)))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, commonNeighbors_card]
    calc
      _ ≤ ∑ z : Fin n, P.mass (fun ω => ∃ y ∈ commonNeighbors G root z, meets z y ω) :=
        P.mass_exists_finset_le _ _
      _ ≤ ∑ z : Fin n, (G.codegree root z : ℝ) * (δ * π) := Finset.sum_le_sum (fun z _ => each z)
      _ = _ := by rw [← Finset.sum_mul, sum_codegree_regular G regular root]
  have actual := mass_abs_sub_le_of_agreement P
    (fun ω => noRetainedNeighbor G (fun _ => True) (a ω) (approved ω) (earlier ω) root)
    (fun ω => noRetainedNeighbor G (fun _ => True) (b ω) (approved ω) (earlier ω) root)
    (fun ω => markDisagreement G (a ω) (b ω) root)
    (fun ω valid => noRetainedNeighbor_agrees_outside_markDisagreement G (a ω) (b ω) (approved ω) (earlier ω) root valid)
  exact actual.trans ((P.mass_mono_of_event_imp witness).trans
    ((P.mass_or_le near farther).trans (add_le_add nearBound farBound)))


/-- For a mark coupling grouped into pairs, only one second-neighbor mark
can share a sampled block with each neighboring mark. The remaining
disagreements are charged using the off-block joint bounds. -/
theorem auxiliary_mark_law_comparison_paired (P : RealFiniteProbability Ω)
    (a b approved : Ω → Fin n → Prop) (earlier : Ω → Fin n → Fin n → Prop)
    (regular : G.Regular D) (partner : Fin n → Fin n) (δ : Fin n → ℝ) {A π same : ℝ}
    (hSame : 0 ≤ same) (hπ : 0 ≤ π)
    (row : ∀ y, (∑ z ∈ rootNeighbors G y, δ z) ≤ A)
    (small : ∀ z, P.mass (fun ω => ¬ (a ω z ↔ b ω z)) ≤ δ z)
    (paired : ∀ y, y ≠ partner y →
      P.mass (fun ω => ¬ (a ω (partner y) ↔ b ω (partner y)) ∧ (a ω y ∨ b ω y)) ≤ same)
    (independent : ∀ y z, y ≠ z → z ≠ partner y →
      P.mass (fun ω => ¬ (a ω z ↔ b ω z) ∧ (a ω y ∨ b ω y)) ≤ δ z * π)
    (root : Fin n) :
    |P.mass (fun ω => noRetainedNeighbor G (fun _ => True) (a ω) (approved ω) (earlier ω) root) -
      P.mass (fun ω => noRetainedNeighbor G (fun _ => True) (b ω) (approved ω) (earlier ω) root)| ≤
      A + (D : ℝ) * (A * π + same) := by
  let diff := fun z ω => ¬ (a ω z ↔ b ω z)
  let meets := fun y z ω => diff z ω ∧ (a ω y ∨ b ω y)
  let near := fun ω => ∃ z ∈ rootNeighbors G root, diff z ω
  let farther := fun ω => ∃ y ∈ rootNeighbors G root, ∃ z ∈ rootNeighbors G y, meets y z ω
  have witness (ω : Ω) (changed : markDisagreement G (a ω) (b ω) root) : near ω ∨ farther ω := by
    obtain ⟨z, hz, adj | ⟨y, hy, yz, active⟩⟩ := changed
    · exact .inl ⟨z, mem_rootNeighbors.mpr adj, hz⟩
    · exact .inr ⟨y, mem_rootNeighbors.mpr hy, z, mem_rootNeighbors.mpr yz, hz, active⟩
  have nearBound : P.mass near ≤ A := by
    calc
      _ ≤ ∑ z ∈ rootNeighbors G root, P.mass (diff z) := P.mass_exists_finset_le _ _
      _ ≤ ∑ z ∈ rootNeighbors G root, δ z := Finset.sum_le_sum fun z _ => small z
      _ ≤ _ := row root
  have farRow (y : Fin n) : P.mass (fun ω => ∃ z ∈ rootNeighbors G y, meets y z ω) ≤
      A * π + same := by
    have single : (∑ z ∈ rootNeighbors G y, if z = partner y then same else 0) ≤ same := by
      rw [← Finset.sum_filter]
      by_cases included : partner y ∈ rootNeighbors G y
      · have one : (rootNeighbors G y).filter (fun z => z = partner y) = {partner y} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨And.right, fun h => ⟨h ▸ included, h⟩⟩
        simp [one]
      · have none : (rootNeighbors G y).filter (fun z => z = partner y) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨hm, he⟩ := Finset.mem_filter.mp hz
          exact included (he ▸ hm)
        simpa [none] using hSame
    calc
      _ ≤ ∑ z ∈ rootNeighbors G y, P.mass (meets y z) := P.mass_exists_finset_le _ _
      _ ≤ ∑ z ∈ rootNeighbors G y, (δ z * π + if z = partner y then same else 0) := by
        apply Finset.sum_le_sum
        intro z hz
        have ynz := G.adj_ne (mem_rootNeighbors.mp hz)
        by_cases hp : z = partner y
        · subst z
          rw [if_pos rfl]
          have bound := paired y ynz
          have nonneg := (P.mass_nonneg (diff (partner y))).trans (small (partner y))
          exact bound.trans (le_add_of_nonneg_left (mul_nonneg nonneg hπ))
        · simpa [hp] using independent y z ynz hp
      _ = (∑ z ∈ rootNeighbors G y, δ z) * π +
          ∑ z ∈ rootNeighbors G y, (if z = partner y then same else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (row y) hπ) single
  have farBound : P.mass farther ≤ (D : ℝ) * (A * π + same) := by
    calc
      _ ≤ ∑ y ∈ rootNeighbors G root, P.mass (fun ω => ∃ z ∈ rootNeighbors G y, meets y z ω) :=
        P.mass_exists_finset_le _ _
      _ ≤ ∑ _ ∈ rootNeighbors G root, (A * π + same) := Finset.sum_le_sum fun y _ => farRow y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, rootNeighbors_card, regular root]
  have actual := mass_abs_sub_le_of_agreement P
    (fun ω => noRetainedNeighbor G (fun _ => True) (a ω) (approved ω) (earlier ω) root)
    (fun ω => noRetainedNeighbor G (fun _ => True) (b ω) (approved ω) (earlier ω) root)
    (fun ω => markDisagreement G (a ω) (b ω) root)
    (fun ω valid => noRetainedNeighbor_agrees_outside_markDisagreement G (a ω) (b ω) (approved ω) (earlier ω) root valid)
  exact actual.trans ((P.mass_mono_of_event_imp witness).trans
    ((P.mass_or_le near farther).trans (add_le_add nearBound farBound)))

/-- Coupling two Bernoulli marks using the same threshold. -/
def coupledBernoulli (a b : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) : RealFiniteProbability (Bool × Bool) where
  support := [
    ((false,false), 1 - max a b),
    ((true,false), a - min a b),
    ((false,true), b - min a b),
    ((true,true), min a b)]
  nonneg := by
    intro row hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact sub_nonneg.mpr (max_le a1 b1)
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
    · exact le_min a0 b0
  normalized := by
    simp only [RealFiniteProbability.weightedSum, mul_one, add_zero]
    linarith [min_add_max a b]

theorem coupledBernoulli_mass_a {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (coupledBernoulli a b a0 a1 b0 b1).mass (fun bits => bits.1 = true) = a := by
  simp [coupledBernoulli, RealFiniteProbability.mass, expectation, weightedSum]

theorem coupledBernoulli_mass_b {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (coupledBernoulli a b a0 a1 b0 b1).mass (fun bits => bits.2 = true) = b := by
  simp [coupledBernoulli, RealFiniteProbability.mass, expectation, weightedSum]

theorem coupledBernoulli_mismatch {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (coupledBernoulli a b a0 a1 b0 b1).mass (fun bits => bits.1 ≠ bits.2) = |a - b| := by
  rcases le_total a b with h | h
  · simp [coupledBernoulli, RealFiniteProbability.mass, expectation, weightedSum, min_eq_left h,
      abs_of_nonpos (sub_nonpos.mpr h)]
  · simp [coupledBernoulli, RealFiniteProbability.mass, expectation, weightedSum, min_eq_right h,
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem coupledBernoulli_union {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (coupledBernoulli a b a0 a1 b0 b1).mass (fun bits => bits.1 = true ∨ bits.2 = true) = max a b := by
  simp [coupledBernoulli, RealFiniteProbability.mass, expectation, weightedSum]
  linarith [min_add_max a b]

end

end WeakTotalColoring.VirtualAuxiliary

