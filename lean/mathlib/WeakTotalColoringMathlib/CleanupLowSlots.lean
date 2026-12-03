import WeakTotalColoring.CleanupTests
import WeakTotalColoringMathlib.BernoulliBoundedDifferences
import WeakTotalColoringMathlib.CleanupRuleTails

namespace WeakTotalColoring.CleanupSampling

universe u

noncomputable section
open scoped Classical BigOperators
open ConflictCleanup RealFiniteProbability

variable {S : Type u} {n : ℕ}

/-- Only items meeting the tested row have nonzero oscillation. -/
def lowSlotOscillation (H : MultiHypergraph S (Fin n)) (row : List S) (k : ℕ) (i : Fin n) : ℝ :=
  if i ∈ rowItems H row then (k : ℝ) else 0

private theorem slotDegree_same_of_away (H : MultiHypergraph S (Fin n)) (i : Fin n) (s : S)
    (a b : Fin n → Bool) (h : ∀ j ≠ i, a j = b j) (away : H.contains i s = false) :
    slotDegree (H := H) a s = slotDegree (H := H) b s := by
  change (H.items.filter (fun j => a j && H.contains j s)).length =
    (H.items.filter (fun j => b j && H.contains j s)).length
  have hFilter : (fun j => a j && H.contains j s) = fun j => b j && H.contains j s := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [away]
    · simp [h j hj]
  rw [hFilter]

/-- One sampling bit changes the number of low slots in a row of distinct slots by at
most the rank. The count is constant when the changed item misses the row. -/
theorem lowSlotCount_oscillation (H : MultiHypergraph S (Fin n)) (row : List S) (distinct : row.Nodup)
    (threshold k : ℕ) (uniform : H.IsUniform k)
    (i : Fin n) (a b : Fin n → Bool) (agree : ∀ j ≠ i, a j = b j) :
    (lowSlotCount H row threshold a : ℝ) ≤ (lowSlotCount H row threshold b : ℝ) +
      lowSlotOscillation H row k i := by
  let low (bits : Fin n → Bool) := row.toFinset.filter (fun s => slotDegree (H := H) bits s < threshold)
  let affected := row.toFinset.filter (fun s => H.contains i s = true)
  have hCount (bits : Fin n → Bool) : (low bits).card = lowSlotCount H row threshold bits := by
    have hToFinset : low bits = (row.filter fun s => decide (slotDegree (H := H) bits s < threshold)).toFinset := by
      ext s
      simp [low]
    rw [hToFinset]
    exact List.toFinset_card_of_nodup (distinct.filter _)
  have hInclusion : low a ⊆ low b ∪ affected := by
    intro s hs
    have ha := Finset.mem_filter.mp hs
    apply Finset.mem_union.mpr
    by_cases hAt : H.contains i s = true
    · exact .inr (Finset.mem_filter.mpr ⟨ha.1, hAt⟩)
    · have hEq := slotDegree_same_of_away H i s a b agree (Bool.eq_false_iff.mpr hAt)
      exact .inl (Finset.mem_filter.mpr ⟨ha.1, hEq ▸ ha.2⟩)
  have hRank : (affected.card : ℝ) ≤ lowSlotOscillation H row k i := by
    by_cases hAt : i ∈ rowItems H row
    · have hSubset : affected ⊆ (H.slots.filter (H.contains i)).toFinset := by
        intro s hs
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨H.mem_slots s, (Finset.mem_filter.mp hs).2⟩)
      have hCard := (Finset.card_le_card hSubset).trans (List.toFinset_card_le _)
      rw [uniform i] at hCard
      simpa only [lowSlotOscillation, if_pos hAt] using (show (affected.card : ℝ) ≤ (k : ℝ) by
        exact_mod_cast hCard)
    · have hEmpty : affected = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨hRow, hContains⟩ := Finset.mem_filter.mp hs
        exact hAt ((mem_rowItems row i).mpr ⟨s, List.mem_toFinset.mp hRow, hContains⟩)
      simp [lowSlotOscillation, hAt, hEmpty]
  have hCard := (Finset.card_le_card hInclusion).trans (Finset.card_union_le (low b) affected)
  simp only [hCount] at hCard
  exact (show (lowSlotCount H row threshold a : ℝ) ≤
    (lowSlotCount H row threshold b : ℝ) + (affected.card : ℝ) by exact_mod_cast hCard).trans
      (add_le_add le_rfl hRank)

/-- The sum of Bernoulli variance proxies charges only the distinct items meeting the row. -/
theorem lowSlotOscillation_variance (H : MultiHypergraph S (Fin n)) (row : List S)
    (k : ℕ) (p : ℝ) :
    ∑ i : Fin n, p * (lowSlotOscillation H row k i) ^ 2 =
      p * (k : ℝ) ^ 2 * ((rowItems H row).length : ℝ) := by
  have hSet : (Finset.univ.filter fun i : Fin n => i ∈ rowItems H row) = (rowItems H row).toFinset := by
    ext i
    simp
  calc
    _ = ∑ i : Fin n, if i ∈ rowItems H row then p * (k : ℝ) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ rowItems H row <;> simp [lowSlotOscillation, hi]
    _ = ∑ _ ∈ (rowItems H row).toFinset, p * (k : ℝ) ^ 2 := by
      rw [← Finset.sum_filter, hSet]
    _ = _ := by
      have hNodup : (rowItems H row).Nodup := H.items_nodup.filter _
      rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hNodup]
      ring

/-- A common per-slot risk bounds the mean low-slot count. -/
theorem lowSlotCount_expectation_le (H : MultiHypergraph S (Fin n)) (row : List S)
    (threshold : ℕ) (P : RealFiniteProbability (Fin n → Bool)) (risk : ℝ)
    (hRisk : ∀ s ∈ row, P.mass (fun bits => slotDegree (H := H) bits s < threshold) ≤ risk) :
    P.expectation (fun bits => (lowSlotCount H row threshold bits : ℝ)) ≤ (row.length : ℝ) * risk := by
  induction row with
  | nil => simp [lowSlotCount]
  | cons s row ih =>
    have hSplit : (fun bits => (lowSlotCount H (s :: row) threshold bits : ℝ)) =
        fun bits => (if slotDegree (H := H) bits s < threshold then 1 else 0) +
          (lowSlotCount H row threshold bits : ℝ) := by
      funext bits
      by_cases h : slotDegree (H := H) bits s < threshold <;>
        simp [lowSlotCount, h, Nat.cast_succ, add_comm]
    have hHead : P.expectation (fun bits => if slotDegree (H := H) bits s < threshold then 1 else 0) =
        P.mass (fun bits => slotDegree (H := H) bits s < threshold) := by
      unfold RealFiniteProbability.mass
      apply congrArg P.expectation
      funext bits
      by_cases h : slotDegree (H := H) bits s < threshold <;> simp [h]
    rw [hSplit, expectation_add, hHead]
    calc
      _ ≤ risk + (row.length : ℝ) * risk :=
        add_le_add (hRisk s List.mem_cons_self) (ih fun t ht => hRisk t (List.mem_cons_of_mem s ht))
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- The low-degree event for a slot is a lower tail of the independent sample on its incident items. -/
theorem slotDegree_low_mass_le (H : MultiHypergraph S (Fin n)) (s : S) (threshold : ℕ)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (rate : ℝ) (hRate : rate ≤ 0) :
    (realLaw n p p0 p1).mass (fun bits => slotDegree (H := H) bits s < threshold) ≤
      Real.exp (((H.degree s : ℝ) * (p : ℝ)) * (Real.exp rate - 1) - rate * (threshold : ℝ)) := by
  let P := realLaw n p p0 p1
  let items := (H.incident s).toFinset
  have hCount (bits : Fin n → Bool) : sampledCount items bits = (slotDegree (H := H) bits s : ℝ) := by
    unfold sampledCount
    change ((((H.incident s).toFinset.filter (fun j => bits j = true)).card : ℕ) : ℝ) = _
    have hNodup : (H.incident s).Nodup := H.items_nodup.filter _
    rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hNodup.filter bits)]
    simp only [MultiHypergraph.incident, List.filter_filter]
    rfl
  have hMass : P.mass (fun bits => slotDegree (H := H) bits s < threshold) ≤
      P.mass (fun bits => sampledCount items bits ≤ (threshold : ℝ)) := by
    apply P.mass_mono_of_event_imp
    intro bits h
    rw [hCount]
    exact_mod_cast h.le
  have hTail := sampledCount_lower_tail (fun _ : Fin n => (p : ℝ))
    (fun _ => by exact_mod_cast p0) (fun _ => by exact_mod_cast p1) items rate (threshold : ℝ) hRate
  rw [Finset.sum_const, nsmul_eq_mul] at hTail
  have hCard : items.card = H.degree s := List.toFinset_card_of_nodup (H.items_nodup.filter _)
  rw [hCard] at hTail
  exact hMass.trans hTail

/-- Apply the low-degree Chernoff bound uniformly over the row's degree lower bound. -/
theorem lowSlotCount_expectation_le_of_degree (H : MultiHypergraph S (Fin n))
    (row : List S) (threshold minimum : ℕ) (hDegree : ∀ s ∈ row, minimum ≤ H.degree s)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (rate : ℝ) (hRate : rate ≤ 0) :
    (realLaw n p p0 p1).expectation (fun bits => (lowSlotCount H row threshold bits : ℝ)) ≤
      (row.length : ℝ) * Real.exp (((minimum : ℝ) * (p : ℝ)) * (Real.exp rate - 1) - rate * (threshold : ℝ)) := by
  apply lowSlotCount_expectation_le
  intro s hs
  refine (slotDegree_low_mass_le H s threshold p0 p1 rate hRate).trans (Real.exp_le_exp.mpr ?_)
  have hp : 0 ≤ (p : ℝ) := by exact_mod_cast p0
  have hNeg : Real.exp rate - 1 ≤ 0 := by
    have h := Real.exp_le_exp.mpr hRate
    rw [Real.exp_zero] at h
    linarith
  have hD : (minimum : ℝ) ≤ (H.degree s : ℝ) := by exact_mod_cast hDegree s hs
  exact sub_le_sub_right (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hD hp) hNeg) _

/-- The cleanup low-slot event has the one-sided Bernstein bound with a variance cap
determined by the number of items that meet the tested row. -/
theorem lowSlotCount_high_tail (H : MultiHypergraph S (Fin n)) (row : List S) (distinct : row.Nodup)
    (threshold k : ℕ) (uniform : H.IsUniform k) (hk : 0 < k)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (M V z : ℝ) (hV : 0 < V) (hz : 0 < z)
    (hMean : (realLaw n p p0 p1).expectation (fun bits => (lowSlotCount H row threshold bits : ℝ)) ≤ M)
    (hVariance : (p : ℝ) * (k : ℝ) ^ 2 * ((rowItems H row).length : ℝ) ≤ V) :
    (realLaw n p p0 p1).mass (fun bits => M + z ≤ (lowSlotCount H row threshold bits : ℝ)) ≤
      Real.exp (-(z ^ 2) / (2 * (V + (k : ℝ) * z))) := by
  let P := realLaw n p p0 p1
  let f := fun bits => (lowSlotCount H row threshold bits : ℝ)
  let c := lowSlotOscillation H row k
  have hMax (i : Fin n) : c i ≤ (k : ℝ) := by
    by_cases hi : i ∈ rowItems H row <;> simp [c, lowSlotOscillation, hi]
  have hV' : ∑ i : Fin n, (p : ℝ) * c i ^ 2 ≤ V := by
    change ∑ i : Fin n, (p : ℝ) * (lowSlotOscillation H row k i) ^ 2 ≤ V
    rw [lowSlotOscillation_variance]
    exact hVariance
  have hTail := RealFiniteProbability.finite_bernoulli_bernstein
    (fun _ : Fin n => (p : ℝ)) c (fun _ => by exact_mod_cast p0) (fun _ => by exact_mod_cast p1)
    f (lowSlotCount_oscillation H row distinct threshold k uniform) (k : ℝ) V z
    (by exact_mod_cast hk) hMax hV hV' hz
  apply le_trans _ hTail
  apply P.mass_mono_of_event_imp
  intro bits h
  change M + z ≤ f bits at h
  change z ≤ f bits - P.expectation f
  change P.expectation f ≤ M at hMean
  linarith only [h, hMean]

/-- The strict integer overflow event, transferred to the rational law used by the local lemma. -/
theorem lowSlotCount_bad_mass_cast_le (H : MultiHypergraph S (Fin n)) (row : List S) (distinct : row.Nodup)
    (threshold k cap : ℕ) (uniform : H.IsUniform k) (hk : 0 < k)
    {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (M V z : ℝ) (hV : 0 < V) (hz : 0 < z)
    (hMean : (realLaw n p p0 p1).expectation (fun bits => (lowSlotCount H row threshold bits : ℝ)) ≤ M)
    (hVariance : (p : ℝ) * (k : ℝ) ^ 2 * ((rowItems H row).length : ℝ) ≤ V)
    (hCut : M + z ≤ (cap : ℝ) + 1) :
    ((law n p p0 p1).mass (fun bits => decide (cap < lowSlotCount H row threshold bits)) : ℝ) ≤
      Real.exp (-(z ^ 2) / (2 * (V + (k : ℝ) * z))) := by
  let event (bits : Fin n → Bool) := decide (cap < lowSlotCount H row threshold bits)
  have hMass : ((law n p p0 p1).mass event : ℝ) =
      (realLaw n p p0 p1).mass (fun bits => cap < lowSlotCount H row threshold bits) := by
    rw [← FiniteProbability.mass_toReal]
    simp only [RealFiniteProbability.mass, expectation_realLaw]
    apply congrArg (law n p p0 p1).toReal.expectation
    funext bits
    by_cases h : cap < lowSlotCount H row threshold bits <;> simp [event, h]
  change ((law n p p0 p1).mass event : ℝ) ≤ _
  rw [hMass]
  apply le_trans _ (lowSlotCount_high_tail H row distinct threshold k uniform hk p0 p1 M V z hV hz hMean hVariance)
  apply (realLaw n p p0 p1).mass_mono_of_event_imp
  intro bits h
  exact hCut.trans (by exact_mod_cast (show cap + 1 ≤ lowSlotCount H row threshold bits from h))

end
end WeakTotalColoring.CleanupSampling
