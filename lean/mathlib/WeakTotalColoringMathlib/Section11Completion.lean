import WeakTotalColoringMathlib.StarMatching
import WeakTotalColoringMathlib.ReserveBitEligibility
import WeakTotalColoringMathlib.ConflictFreeMatching

namespace WeakTotalColoring.WeightedStars

universe u

noncomputable section
open scoped Classical
open StarTrialLayout StarRoleTrials CandidateGeometry MainOperationExperiment

variable {V : Type u} {k : ℕ} {G : Graph V} {old : EdgeColoring G (Fin k)} {missing : V → Fin k}
    {n r : ℕ} {family : WeightedStars old missing n} {trials : StarRoleTrials V}
    {hWeight : ∀ i, family.weight i ≤ 2} {reserves : ReserveGeometry old missing r}
    {absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a} {D D₂ : ℕ} {error : ℝ}

namespace CandidateOutcome

variable (outcome : family.CandidateOutcome trials hWeight reserves absent D D₂ error)

/-- The retained matching's covered target slots are exactly the vertices
colored by its main operations. -/
theorem covers_target_iff (chosen : List outcome.Retained) (matching : outcome.retainedHost.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => outcome.conflict.adjacent i j = false)) (ordinary : Fin k → Prop)
    (hOrdinary : ∀ (i : Fin n) (j : Fin (family.operations i).size),
      ordinary ((family.operations i).labelAt j).2 ↔ (family.operations i).isTarget j) (x : V) :
    outcome.retainedHost.Covers chosen (family.targetSlot x) ↔
      (outcome.mainMatchingData chosen matching compatible ordinary hOrdinary).Targeted x := by
  let main := outcome.mainMatchingData chosen matching compatible ordinary hOrdinary
  apply main.host_covered_iff_targeted outcome.retainedHost chosen family.targetSlot (fun i => i.val) _ _ x
  · intro j
    exact ⟨fun hj => ⟨⟨j,hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  · intro i y
    exact outcome.contains_public_iff i.val (.target y)

/-- Convert a matching satisfying the manuscript's reserve tests into
a total coloring with the extra color. -/
theorem totalColorable_of_matching (chosen : List outcome.Retained) (matching : outcome.retainedHost.IsMatching chosen)
    (compatible : chosen.Pairwise (fun i j => outcome.conflict.adjacent i j = false)) (ordinary : Fin k → Prop)
    (hOrdinary : ∀ (i : Fin n) (j : Fin (family.operations i).size),
      ordinary ((family.operations i).labelAt j).2 ↔ (family.operations i).isTarget j)
    (palette : ∀ t i, ¬ ordinary (reserves.options.color t i))
    (target_inj : Function.Injective reserves.target) (target_surj : Function.Surjective reserves.target)
    (smallMissing : ∀ o : reserves.options.Choice,
      (ReserveTargetTests.missingRow (G := G) missing (reserves.center o.1 o.2)
        (missing (reserves.target o.1))).length ≤ 80000)
    (hDegree : ∀ x, G.degree x ≤ D) (large : 10 ^ 40 ≤ D)
    (misses : ∀ z, (outcome.retainedHost.uncoveredIn chosen
      (ReserveTargetTests.slotRow missing old 80000 family.targetSlot z) : ℝ) ≤ (D : ℝ) / 10 ^ 40) :
    TotalColorable G (k + 1) := by
  classical
  let main := outcome.mainMatchingData chosen matching compatible ordinary hOrdinary
  let eligible : ReserveEligibility main reserves := reserves.eligibilityOfBits outcome.bits absent
    (fun _ hRole hMark => ⟨hRole, hMark⟩) (fun _ _ adj he => ⟨G.adj_ne adj, he⟩) (fun t i _ => palette t i)
  let R := D / 10 ^ 40
  let L := ⌈(D : ℝ) / 2500000000000000⌉₊
  have hLegal (t : Fin r) : L ≤ (eligible.legalIndices t).length := by
    apply Nat.ceil_le.mpr
    have hEq := eligible.legalIndices_length_eq_candidate family reserves (trials.ambient G) paperTheta
      paperTheta_nonneg (family.paper_proposal_le_one hWeight) outcome.bits absent (fun _ _ => rfl) t
    rw [hEq]
    have h := outcome.reserveCount t
    change (4 : ℝ) / 10000000000000000 * D ≤
      ((family.candidateData (trials.ambient G) paperTheta paperTheta_nonneg
        (family.paper_proposal_le_one hWeight) reserves absent).legalReserveCount t outcome.bits : ℝ) at h
    linarith only [h]
  have hL : D ≤ L * 2500000000000000 := by
    have h := Nat.le_ceil ((D : ℝ) / 2500000000000000)
    have h' : (D : ℝ) ≤ (L : ℝ) * 2500000000000000 := (div_le_iff₀ (by norm_num)).mp h
    exact_mod_cast h'
  have hR : R * 10 ^ 40 ≤ D := Nat.div_mul_le_self _ _
  refine eligible.totalColorable_from_tested_main (fun he => target_inj he) target_surj absent 80000
    (fun t i _ => smallMissing ⟨t,i⟩) large hR hL hLegal
    (fun t => (reserves.count_le_degree t).trans (hDegree _)) outcome.retainedHost chosen family.targetSlot
    (outcome.covers_target_iff chosen matching compatible ordinary hOrdinary) ?_
  intro z
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < (10 : ℕ) ^ 40)).mpr
  exact_mod_cast (le_div_iff₀ (by norm_num : 0 < (10 : ℝ) ^ 40)).mp (misses z)

end CandidateOutcome

theorem targetSlot_injective (family : WeightedStars old missing n) : Function.Injective family.targetSlot := by
  intro x y h
  exact OperationSlot.target.inj (Sum.inl.inj h)

theorem paperLambda_le_one : paperLambda ≤ 1 := by
  unfold paperLambda
  have h : (1 : Rat) ≤ (10 : Rat) ^ 7000 := one_le_pow₀ (by norm_num)
  exact inv_le_one_of_one_le₀ h

/-- The matching theorem instantiated with the concrete §11 host and the
reserve target rows of §12. The target-degree tolerance and graph codegree
fraction depend only on the constants of the two stages. -/
theorem exists_matching_scales_for_candidates :
    ∃ (gamma mu : ℝ) (D₀ : ℕ), 0 < gamma ∧ gamma ≤ 1 ∧ 0 < mu ∧ 10 ^ 40 ≤ D₀ ∧
      ∀ {V : Type u} {k n r : ℕ} {G : Graph V} {old : EdgeColoring G (Fin k)} {missing : V → Fin k}
        {family : WeightedStars old missing n} {trials : StarRoleTrials V}
        {hWeight : ∀ i, family.weight i ≤ 2} {reserves : ReserveGeometry old missing r}
        {absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a} {D D₂ : ℕ} {error : ℝ}
        (outcome : family.CandidateOutcome trials hWeight reserves absent D D₂ error),
        D₀ ≤ D → (∀ x, G.degree x ≤ D) → (∀ x y, x ≠ y → G.codegree x y ≤ D₂) →
        (D₂ : ℝ) ≤ mu * D → error ≤ (gamma / 100) * (paperLambda : ℝ) →
        ∃ chosen : List outcome.Retained, outcome.retainedHost.IsMatching chosen ∧
          chosen.Pairwise (fun i j => outcome.conflict.adjacent i j = false) ∧
          ∀ z, (outcome.retainedHost.uncoveredIn chosen
            (ReserveTargetTests.slotRow missing old 80000 family.targetSlot z) : ℝ) ≤ (D : ℝ) / 10 ^ 40 := by
  let missRate : ℝ := (10 ^ 40)⁻¹
  have hMiss : 0 < missRate := by unfold missRate; positivity
  obtain ⟨gamma, mu, N, hg, hg₁, hm, _, hMatch⟩ :=
    CleanupSampling.exists_conflictFree_matching_with_small_uncovered.{u,0,u,0,u}
      paperLambda_pos paperLambda_le_one hMiss 2001 2000 80001 2 (10 ^ 20) (by decide) (by decide) (by decide)
  refine ⟨gamma, mu, max (10 ^ 40) N, hg, hg₁, hm, le_max_left _ _, ?_⟩
  intro V k n r G old missing family trials hWeight reserves absent D D₂ error outcome large degree codegree rate hError
  let H := outcome.retainedHost
  let host := outcome.labelledHost
  let tests := G.vertices
  let row := ReserveTargetTests.slotRow missing old 80000 family.targetSlot
  let target (s : family.Slots) := decide (s ∈ family.targetSlots)
  have targetTrue (x : V) : target (family.targetSlot x) = true :=
    decide_eq_true ((family.mem_targetSlots _).mpr ⟨x,rfl⟩)
  have hWin (s : family.Slots) (yes : target s = true) :
      (1 - gamma / 100) * (paperLambda : ℝ) * D ≤ (H.degree s : ℝ) ∧
        (H.degree s : ℝ) ≤ (1 + gamma / 100) * (paperLambda : ℝ) * D := by
    obtain ⟨x,rfl⟩ := (family.mem_targetSlots _).mp (of_decide_eq_true yes)
    have h := outcome.targetDegree x
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (by nlinarith only [hError]) (Nat.cast_nonneg D)).trans h.1
    · exact h.2.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hError]) (Nat.cast_nonneg D))
  have hOther (s : family.Slots) (no : target s = false) : (H.degree s : ℝ) ≤ (paperLambda : ℝ) * D := by
    apply outcome.otherDegree
    intro h
    have he : target s = true := decide_eq_true h
    rw [no] at he
    contradiction
  have hCodeg {s t : family.Slots} (distinct : s ≠ t) :
      (H.codegree s t : ℝ) ≤ ((10 ^ 20 : ℕ) : ℝ) * (mu * (D : ℝ) + 1) := by
    have hD : 0 < (D : ℝ) := by
      have hNatural : 0 < D := (show (0 : ℕ) < 10 ^ 40 by decide).trans_le ((le_max_left _ _).trans large)
      exact_mod_cast hNatural
    have h := codegree_cap_le hD hm.le D₂ rate
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply le_trans _ h
    exact_mod_cast outcome.codegree s t distinct
  have hMultiplicity (s : family.Slots) : (ConflictCleanup.testsAtSlot tests row s).length ≤ D ^ 2 := by
    have h := ReserveTargetTests.slot_test_multiplicity_le (old := old) missing degree 80000 family.targetSlot
      (fun he => family.targetSlot_injective he) s
    have hD : 2 ≤ D := (show (2 : ℕ) ≤ 10 ^ 40 by decide).trans ((le_max_left _ _).trans large)
    exact h.trans (by rw [pow_two]; exact Nat.mul_le_mul_right D hD)
  obtain ⟨chosen, matching, compatible, misses⟩ := hMatch D ((le_max_right _ _).trans large) G H host tests
    G.vertices_nodup row target outcome.uniform outcome.labels_length_le degree
    (fun h => (show (_ : ℝ) ≤ D₂ by exact_mod_cast codegree _ _ h).trans rate) hWin hOther hCodeg
    outcome.conflict_disjoint
    (fun z _ => ReserveTargetTests.slotRow_length_le missing degree 80000 family.targetSlot z)
    (fun z _ => ReserveTargetTests.slotRow_nodup missing 80000 family.targetSlot (fun he => family.targetSlot_injective he) z)
    (fun z _ => ReserveTargetTests.slotRow_is_target missing 80000 family.targetSlot target targetTrue z)
    hMultiplicity
  refine ⟨chosen, matching, compatible, fun z => ?_⟩
  have h := misses z (G.mem_vertices z)
  simpa only [missRate, div_eq_mul_inv, mul_comm (D : ℝ)] using h

end
end WeakTotalColoring.WeightedStars
