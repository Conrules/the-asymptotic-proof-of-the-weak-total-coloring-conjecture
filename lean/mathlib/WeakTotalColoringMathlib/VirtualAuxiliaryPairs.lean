import WeakTotalColoringMathlib.VirtualAuxiliaryMean

namespace WeakTotalColoring.VirtualAuxiliary

open scoped BigOperators Classical
open RealFiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}

/-- Each unordered nonedge in the neighborhood is represented once. -/
def neighborhoodNonedges (G : Graph (Fin n)) (root : Fin n) : Finset (Fin n × Fin n) :=
  ((neighborhood G root).product (neighborhood G root)).filter
    fun pair => pair.1 < pair.2 ∧ ¬ G.Adj pair.1 pair.2

private theorem mem_neighborhoodNonedges {root : Fin n} {pair : Fin n × Fin n} :
    pair ∈ neighborhoodNonedges G root ↔
      G.Adj root pair.1 ∧ G.Adj root pair.2 ∧ pair.1 < pair.2 ∧ ¬ G.Adj pair.1 pair.2 := by
  simp [neighborhoodNonedges, and_assoc]

private def blockerSites (G : Graph (Fin n)) (root : Fin n) (pair : Fin n × Fin n) : Finset (Fin n) :=
  ((neighborhood G root ∪ neighborhood G pair.1 ∪ neighborhood G pair.2).erase pair.1).erase pair.2

private theorem mem_blockerSites {root w : Fin n} {pair : Fin n × Fin n} :
    w ∈ blockerSites G root pair ↔
      w ≠ pair.1 ∧ w ≠ pair.2 ∧ (G.Adj root w ∨ G.Adj pair.1 w ∨ G.Adj pair.2 w) := by
  simp only [blockerSites, Finset.mem_erase, Finset.mem_union, mem_neighborhood]
  tauto

private theorem blockerSites_card_le (regular : G.Regular D) (root : Fin n) (pair : Fin n × Fin n) :
    (blockerSites G root pair).card ≤ 3 * D := by
  calc
    _ ≤ (neighborhood G root ∪ neighborhood G pair.1 ∪ neighborhood G pair.2).card :=
      Finset.card_le_card (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _))
    _ ≤ (neighborhood G root ∪ neighborhood G pair.1).card + (neighborhood G pair.2).card :=
      Finset.card_union_le _ _
    _ ≤ _ := by
      have upper := Finset.card_union_le (neighborhood G root) (neighborhood G pair.1)
      simp only [card_neighborhood] at upper ⊢
      rw [regular root, regular pair.1] at upper
      rw [regular pair.2]
      omega

private def pairCertificate (G : Graph (Fin n)) (root : Fin n) (pair : Fin n × Fin n)
    (outcome : Sample n M) : Prop :=
  (mark outcome pair.1 ∧ approve outcome pair.1) ∧ (mark outcome pair.2 ∧ approve outcome pair.2) ∧
    ∀ w ∈ blockerSites G root pair, ¬ mark outcome w

private theorem pairCertificate_retains {root : Fin n} {pair : Fin n × Fin n}
    (found : pair ∈ neighborhoodNonedges G root) {outcome : Sample n M}
    (cert : pairCertificate G root pair outcome) :
    auxiliaryRetained G outcome pair.1 ∧ auxiliaryRetained G outcome pair.2 := by
  obtain ⟨_, _, _, nonedge⟩ := mem_neighborhoodNonedges.mp found
  constructor
  · refine ⟨trivial, cert.1.1, cert.1.2, ?_⟩
    intro w adj hit
    have apart : w ≠ pair.2 := fun eq => nonedge (eq ▸ adj)
    have blocking : w ∈ blockerSites G root pair :=
      mem_blockerSites.mpr ⟨Ne.symm (G.adj_ne adj), apart, Or.inr (Or.inl adj)⟩
    exact cert.2.2 w blocking hit.2.1
  · refine ⟨trivial, cert.2.1.1, cert.2.1.2, ?_⟩
    intro w adj hit
    have apart : w ≠ pair.1 := fun eq => nonedge (G.adj_symm (eq ▸ adj))
    have blocking : w ∈ blockerSites G root pair :=
      mem_blockerSites.mpr ⟨apart, Ne.symm (G.adj_ne adj), Or.inr (Or.inr adj)⟩
    exact cert.2.2 w blocking hit.2.1

private theorem pairCertificate_unique {root : Fin n} (outcome : Sample n M)
    (a b : Fin n × Fin n) (ha : a ∈ neighborhoodNonedges G root)
    (hb : b ∈ neighborhoodNonedges G root) (ca : pairCertificate G root a outcome)
    (cb : pairCertificate G root b outcome) : a = b := by
  have hits (w : Fin n) (adj : G.Adj root w) (marked : mark outcome w) : w = a.1 ∨ w = a.2 := by
    by_contra! ne
    exact ca.2.2 w (mem_blockerSites.mpr ⟨ne.1, ne.2, .inl adj⟩) marked
  obtain ⟨_, _, aLt, _⟩ := mem_neighborhoodNonedges.mp ha
  obtain ⟨b1, b2, bLt, _⟩ := mem_neighborhoodNonedges.mp hb
  apply Prod.ext
  · rcases hits b.1 b1 cb.1.1 with e1 | e1 <;>
      rcases hits b.2 b2 cb.2.1.1 with e2 | e2 <;> omega
  · rcases hits b.1 b1 cb.1.1 with e1 | e1 <;>
      rcases hits b.2 b2 cb.2.1.1 with e2 | e2 <;> omega

private theorem pairCertificate_mass_eq {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : 0 < M)
    {root : Fin n} {pair : Fin n × Fin n} (found : pair ∈ neighborhoodNonedges G root) :
    (auxLaw n p p0 p1 m).mass (pairCertificate G root pair) =
      ((siteLaw p p0 p1 m).mass (fun f => f.1 = true ∧ f.2.2 = true)) ^ 2 *
        (1 - p) ^ (blockerSites G root pair).card := by
  obtain ⟨_, _, ordered, _⟩ := mem_neighborhoodNonedges.mp found
  let pairSet : Finset (Fin n) := {pair.1, pair.2}
  let blocked := blockerSites G root pair
  let test (w : Fin n) (sample : SiteSample M) : Prop :=
    if w ∈ pairSet then sample.1 = true ∧ sample.2.2 = true
    else if w ∈ blocked then sample.1 ≠ true else True
  have disjoint (w : Fin n) (hw : w ∈ blocked) : w ∉ pairSet := by
    obtain ⟨first, second, _⟩ := mem_blockerSites.mp hw
    simp [pairSet, first, second]
  have eq : pairCertificate G root pair = fun outcome => ∀ w, test w (outcome w) := by
    funext outcome
    apply propext
    constructor
    · intro cert w
      by_cases member : w ∈ pairSet
      · have h : w = pair.1 ∨ w = pair.2 := by simpa [pairSet] using member
        simp only [test, if_pos member]
        rcases h with rfl | rfl
        · exact cert.1
        · exact cert.2.1
      · by_cases avoid : w ∈ blocked
        · have no : (outcome w).1 ≠ true := cert.2.2 w avoid
          simpa only [test, if_neg member, if_pos avoid] using no
        · simp [test, member, avoid]
    · intro all
      refine ⟨?_, ?_, ?_⟩
      · simpa [test, pairSet, mark, approve] using all pair.1
      · simpa [test, pairSet, mark, approve] using all pair.2
      · intro w hw
        have hw' : w ∈ blocked := hw
        change (outcome w).1 ≠ true
        simpa only [test, if_neg (disjoint w hw'), if_pos hw'] using all w
  rw [eq, auxLaw, mass_all_coordinates]
  let α := (siteLaw p p0 p1 m).mass (fun f => f.1 = true ∧ f.2.2 = true)
  have factor (w : Fin n) :
      (siteLaw p p0 p1 m).mass (test w) =
        (if w ∈ pairSet then α else 1) * (if w ∈ blocked then 1 - p else 1) := by
    by_cases hit : w ∈ blocked
    · simpa only [test, if_neg (disjoint w hit), if_pos hit, one_mul] using siteLaw_mass_mark_no p0 p1 m
    · by_cases inPair : w ∈ pairSet <;> simp [test, hit, inPair, α]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
  have setEq (s : Finset (Fin n)) : (Finset.univ.filter (fun x => x ∈ s)) = s := by ext; simp
  rw [setEq, setEq, Finset.prod_const, Finset.prod_const]
  have two : pairSet.card = 2 := by
    simp [pairSet, Finset.card_insert_of_notMem, ne_of_lt ordered]
  rw [two]

private theorem one_sub_inv_degree_pow_lower (large : 2 ≤ D) :
    Real.exp (-6) ≤ (1 - 1 / (D : ℝ)) ^ (3 * D) := by
  have size : (2 : ℝ) ≤ D := by exact_mod_cast large
  have d : (0 : ℝ) < D := by linarith
  let p := 1 / (D : ℝ)
  have p0 : 0 ≤ p := by positivity
  have half : p ≤ 1 / 2 := by
    dsimp [p]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) size
  have step : Real.exp (-(2 * p)) ≤ 1 - p := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity : 0 < 1 + 2 * p) (by linarith [Real.add_one_le_exp (2 * p)])).trans ?_
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0 < 1 + 2 * p)).mpr
    nlinarith only [mul_nonneg p0 (show 0 ≤ 1 - 2 * p by linarith)]
  have first := pow_le_pow_left₀ (Real.exp_pos _).le step (3 * D)
  have times : (Real.exp (-(2 * p))) ^ (3 * D) = Real.exp (-6) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    dsimp [p]
    field_simp
    ring
  rw [times] at first
  exact first

private theorem pairCertificate_lower (regular : G.Regular D) (large : 2 ≤ D) (m : 0 < M)
    (p0 : 0 ≤ 1 / (D : ℝ)) (p1 : 1 / (D : ℝ) ≤ 1)
    {root : Fin n} {pair : Fin n × Fin n} (picked : pair ∈ neighborhoodNonedges G root) :
    Real.exp (-8) / (D : ℝ) ^ 2 ≤ (auxLaw n (1 / (D : ℝ)) p0 p1 m).mass (pairCertificate G root pair) := by
  rw [pairCertificate_mass_eq p0 p1 m picked]
  let p := 1 / (D : ℝ)
  let α := (siteLaw p p0 p1 m).mass (fun f => f.1 = true ∧ f.2.2 = true)
  have αBound : Real.exp (-1) * p ≤ α := siteLaw_mass_mark_and_approve_ge p0 p1 m
  have pos : 0 ≤ 1 - p := sub_nonneg.mpr p1
  have top : 1 - p ≤ 1 := by linarith
  have powLower : (1 - p) ^ (3 * D) ≤ (1 - p) ^ (blockerSites G root pair).card := by
    obtain ⟨k, equal⟩ := Nat.exists_eq_add_of_le (blockerSites_card_le regular root pair)
    rw [equal, pow_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) pos top)
      (pow_nonneg pos (blockerSites G root pair).card)
  have main := mul_le_mul (pow_le_pow_left₀ (by positivity) αBound 2)
    ((one_sub_inv_degree_pow_lower large).trans powLower) (Real.exp_pos _).le (by positivity)
  have expCombine : (Real.exp (-1) * p) ^ 2 * Real.exp (-6) = Real.exp (-8) / (D : ℝ) ^ 2 := by
    rw [mul_pow, pow_two (Real.exp (-1)), ← Real.exp_add]
    calc
      _ = (Real.exp ((-1 : ℝ) + (-1)) * Real.exp (-6)) * p ^ 2 := by ring
      _ = _ := by rw [← Real.exp_add]; norm_num; dsimp [p]; ring
  rw [expCombine] at main
  exact main

/-- The positive margin in the auxiliary experiment is controlled by the
number of neighborhood nonedges. The only loss is the finite time grid. -/
theorem auxiliary_empty_margin (regular : G.Regular D) (large : 2 ≤ D) (grid : 4 ≤ M)
    (m : 0 < M) (root : Fin n)
    (p0 : 0 ≤ 1 / (D : ℝ)) (p1 : 1 / (D : ℝ) ≤ 1) :
    let P := auxLaw n (1 / (D : ℝ)) p0 p1 m
    1 - VirtualColoring.retentionLimit +
      Real.exp (-8) * ((neighborhoodNonedges G root).card : ℝ) / (D : ℝ) ^ 2 - 2 / (M : ℝ) ≤
      P.mass (auxiliaryEmpty G root) := by
  let P := auxLaw n (1 / (D : ℝ)) p0 p1 m
  let pairs := neighborhoodNonedges G root
  let two : Sample n M → Prop := fun ω => ∃ pair ∈ pairs, pairCertificate G root pair ω
  have twoMass : Real.exp (-8) * (pairs.card : ℝ) / (D : ℝ) ^ 2 ≤ P.mass two := by
    change _ ≤ P.mass (fun ω => ∃ pair ∈ pairs, pairCertificate G root pair ω)
    rw [FiniteProbability.real_mass_union_unique P pairs (pairCertificate G root) pairCertificate_unique]
    calc
      _ = ∑ _ ∈ pairs, Real.exp (-8) / (D : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun pair hp => pairCertificate_lower regular large m p0 p1 hp)
  have countOne (ω : Sample n M) (absent : ¬ auxiliaryEmpty G root ω) : 1 ≤ retainedCount G root ω := by
    unfold auxiliaryEmpty noRetainedNeighbor at absent
    push Not at absent
    obtain ⟨y, adj, success⟩ := absent
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨mem_neighborhood _ _ |>.mpr adj, success⟩⟩
  have countTwo (ω : Sample n M) (present : two ω) :
      2 ≤ retainedCount G root ω := by
    obtain ⟨pair, hpair, certified⟩ := present
    obtain ⟨a, b⟩ := pairCertificate_retains hpair certified
    obtain ⟨ha, hb, hu, _⟩ := mem_neighborhoodNonedges.mp hpair
    have included : ({pair.1, pair.2} : Finset (Fin n)) ⊆
        (neighborhood G root).filter (auxiliaryRetained G ω) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨mem_neighborhood _ _ |>.mpr (by assumption), by assumption⟩
    have hh := Finset.card_le_card included
    simpa [retainedCount, Finset.card_insert_of_notMem, ne_of_lt hu] using hh
  have comparison : 1 + P.mass two ≤ P.mass (auxiliaryEmpty G root) +
      P.expectation (fun ω => (retainedCount G root ω : ℝ)) := by
    unfold RealFiniteProbability.mass
    rw [← P.expectation_const (1 : ℝ), ← P.expectation_add, ← P.expectation_add]
    apply P.expectation_mono_of_almostSure
    intro row _ _
    simp only [P.expectation_const]
    by_cases existsPair : two row.1
    · have h : (2 : ℝ) ≤ retainedCount G root row.1 := by exact_mod_cast countTwo row.1 existsPair
      by_cases no : auxiliaryEmpty G root row.1
      · simp only [if_pos existsPair, if_pos no]
        linarith
      · simp only [if_pos existsPair, if_neg no, zero_add]
        linarith
    · by_cases no : auxiliaryEmpty G root row.1
      · simp only [if_neg existsPair, if_pos no, add_zero]
        exact le_add_of_nonneg_right (show (0 : ℝ) ≤ (retainedCount G root row.1 : ℝ) by positivity)
      · have h : (1 : ℝ) ≤ retainedCount G root row.1 := by exact_mod_cast countOne row.1 no
        simpa only [if_neg existsPair, if_neg no, add_zero, zero_add] using h
  have mean := retainedCount_mean_upper regular (by omega : 0 < D) grid m root
  change P.expectation (fun ω => (retainedCount G root ω : ℝ)) ≤
    VirtualColoring.retentionLimit + 2 / (M : ℝ) at mean
  change _ ≤ P.mass (auxiliaryEmpty G root)
  linarith only [comparison, twoMass, mean]

end

end WeakTotalColoring.VirtualAuxiliary

