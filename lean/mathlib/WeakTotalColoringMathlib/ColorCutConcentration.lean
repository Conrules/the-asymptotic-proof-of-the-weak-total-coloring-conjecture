import Mathlib.Data.Finset.Card
import WeakTotalColoring.ColorCut
import WeakTotalColoringMathlib.ExponentialPowerTails
import WeakTotalColoringMathlib.FiniteProductConcentration

namespace WeakTotalColoring
namespace ColorCut

universe v

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

variable {n : ℕ} {G : Graph (Fin n)} {C : Type v} {old : EdgeColoring G C} {color : C}

private def activeIndices (sites : List (Site old color)) : Finset ℕ :=
  (sites.flatMap fun s => [s.vertex.1, s.head.1]).toFinset

private theorem mem_activeIndices (sites : List (Site old color)) (i : ℕ) :
    i ∈ activeIndices sites ↔ ∃ s ∈ sites, i = s.vertex.1 ∨ i = s.head.1 := by
  simp [activeIndices, List.mem_flatMap]

private theorem activeIndices_subset_range (sites : List (Site old color)) : activeIndices sites ⊆ Finset.range n := by
  intro i h
  obtain ⟨s, _, hs | hs⟩ := (mem_activeIndices sites i).mp h
  · exact Finset.mem_range.mpr (hs.symm ▸ s.vertex.isLt)
  · exact Finset.mem_range.mpr (hs.symm ▸ s.head.isLt)

private theorem activeIndices_card_le (sites : List (Site old color)) : (activeIndices sites).card ≤ 2 * sites.length := by
  refine (List.toFinset_card_le _).trans ?_
  induction sites with
  | nil => simp
  | cons s sites ih => simp [List.flatMap_cons]; omega

private def oscillation (sites : List (Site old color)) (i : ℕ) : ℝ :=
  if i ∈ activeIndices sites then 2 else 0

private theorem oscillation_nonneg (sites : List (Site old color)) (i : ℕ) : 0 ≤ oscillation sites i := by
  unfold oscillation
  split <;> norm_num

private theorem cut_oscillation (sites : List (Site old color)) (hnd : (sites.map Site.vertex).Nodup)
    (i : Fin n) (a b : Fin n → Bool) (h : ∀ j, j ≠ i → a j = b j) :
    (eligibleCount sites a : ℝ) ≤ (eligibleCount sites b : ℝ) + oscillation sites i.1 := by
  by_cases ha : i.1 ∈ activeIndices sites
  · rw [oscillation, if_pos ha]
    exact_mod_cast (eligibleCount_change_at_most_two sites hnd i a b h).1
  · have unchanged (s : Site old color) (hs : s ∈ sites) : s.eligible a = s.eligible b := by
      have hv : s.vertex ≠ i := fun eq => ha ((mem_activeIndices sites i.1).mpr
        ⟨s, hs, Or.inl (congrArg Fin.val eq).symm⟩)
      have hh : s.head ≠ i := fun eq => ha ((mem_activeIndices sites i.1).mpr
        ⟨s, hs, Or.inr (congrArg Fin.val eq).symm⟩)
      unfold Site.eligible
      rw [h _ hv, h _ hh]
    rw [oscillation, if_neg ha, add_zero, eligibleCount, eligibleCount, List.filter_congr unchanged]

private theorem total_oscillation_sq (sites : List (Site old color)) :
    (∑ i ∈ Finset.range n, oscillation sites i ^ 2) = 4 * ((activeIndices sites).card : ℝ) := by
  have hfilter : (Finset.range n).filter (fun j => j ∈ activeIndices sites) = activeIndices sites := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨activeIndices_subset_range sites h, h⟩⟩
  have hsq (j : ℕ) : oscillation sites j ^ 2 = if j ∈ activeIndices sites then 4 else 0 := by
    by_cases h : j ∈ activeIndices sites <;> norm_num [oscillation, h]
  simp_rw [hsq]
  rw [← Finset.sum_filter, hfilter]
  simp [mul_comm]

/-- The fixed-color cut count concentrates using only the bits of the tested old-color edges. -/
theorem eligibleCount_tail (sites : List (Site old color)) (hnd : (sites.map Site.vertex).Nodup)
    (hSites : 0 < sites.length) {z : ℝ} (hz : 0 < z) :
    (RandomCut.law n).toReal.mass (fun bits => z ≤ |(eligibleCount sites bits : ℝ) - (sites.length : ℝ) / 2|) ≤
      2 * Real.exp (-(z ^ 2) / (4 * (sites.length : ℝ))) := by
  have hActive : 0 < (activeIndices sites).card := by
    cases sites with
    | nil => simp at hSites
    | cons s sites =>
      apply Finset.card_pos.mpr
      exact ⟨s.vertex.1, (mem_activeIndices (s :: sites) s.vertex.1).mpr ⟨s, List.mem_cons_self, Or.inl rfl⟩⟩
  have hPositive : 0 < ∑ i ∈ Finset.range n, oscillation sites i ^ 2 := by
    rw [total_oscillation_sq]
    exact mul_pos (by norm_num) (by exact_mod_cast hActive)
  have hUpper : (∑ i ∈ Finset.range n, oscillation sites i ^ 2) ≤ 8 * (sites.length : ℝ) := by
    rw [total_oscillation_sq]
    have hc := activeIndices_card_le sites
    have hR : ((activeIndices sites).card : ℝ) ≤ 2 * (sites.length : ℝ) := by exact_mod_cast hc
    linarith
  have hMean : (RandomCut.law n).toReal.expectation (fun bits => (eligibleCount sites bits : ℝ)) =
      (sites.length : ℝ) / 2 := by
    calc
      _ = ((RandomCut.law n).expectation (fun bits => (eligibleCount sites bits : Rat)) : ℝ) := by
        simpa only [Rat.cast_natCast] using expectation_toReal (RandomCut.law n) (fun bits => (eligibleCount sites bits : Rat))
      _ = _ := by rw [expected_eligibleCount, Rat.cast_div]; norm_num
  have hTail := finite_mcdiarmid_independentTrials (fun _ => RandomCut.fairBit) n false
    (fun bits => (eligibleCount sites bits : ℝ)) (oscillation sites) (cut_oscillation sites hnd)
    (fun i _ => oscillation_nonneg sites i) hPositive hz
  change (RandomCut.law n).toReal.mass (fun bits => z ≤
    |(eligibleCount sites bits : ℝ) - (RandomCut.law n).toReal.expectation (fun x => (eligibleCount sites x : ℝ))|) ≤ _ at hTail
  rw [hMean] at hTail
  refine hTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hCmp := div_le_div_of_nonneg_left (a := 2 * z ^ 2) (by positivity) hPositive hUpper
  have hscale : (2 * z ^ 2) / (8 * (sites.length : ℝ)) = z ^ 2 / (4 * (sites.length : ℝ)) := by ring
  rw [hscale] at hCmp
  simpa only [neg_div] using neg_le_neg hCmp

/-- Cut coordinates used by a fixed-color test. -/
def reads (sites : List (Site old color)) (i : Fin n) : Prop :=
  ∃ s ∈ sites, s.vertex = i ∨ s.head = i

/-- The Boolean event used as input to the rational local lemma. -/
def countDeviation (sites : List (Site old color)) (z : Rat) (bits : Fin n → Bool) : Bool :=
  decide (z ≤ |(eligibleCount sites bits : Rat) - (sites.length : Rat) / 2|)

theorem countDeviation_depends (sites : List (Site old color)) (z : Rat) :
    FiniteProbability.DependsOn (countDeviation sites z) (reads sites) := by
  intro a b same
  have hf : eligibleCount sites a = eligibleCount sites b := by
    unfold eligibleCount
    have hsame (s : Site old color) (hs : s ∈ sites) : s.eligible a = s.eligible b := by
      unfold Site.eligible
      rw [same s.vertex ⟨s, hs, Or.inl rfl⟩, same s.head ⟨s, hs, Or.inr rfl⟩]
    exact congrArg List.length (List.filter_congr hsame)
  rw [countDeviation, countDeviation, hf]

theorem countDeviation_mass_cast_le (sites : List (Site old color)) (hnd : (sites.map Site.vertex).Nodup)
    (hSites : 0 < sites.length) {z : Rat} (hz : 0 < z) :
    ((RandomCut.law n).mass (countDeviation sites z) : ℝ) ≤
      2 * Real.exp (-((z : ℝ) ^ 2) / (4 * (sites.length : ℝ))) := by
  rw [← mass_toReal]
  have heq : (fun bits => countDeviation sites z bits = true) =
      fun bits => (z : ℝ) ≤ |(eligibleCount sites bits : ℝ) - (sites.length : ℝ) / 2| := by
    funext bits
    apply propext
    rw [countDeviation, decide_eq_true_eq]
    have hcast : ((|(eligibleCount sites bits : Rat) - (sites.length : Rat) / 2| : Rat) : ℝ) =
        |(eligibleCount sites bits : ℝ) - (sites.length : ℝ) / 2| := by push_cast; rfl
    rw [← hcast, Rat.cast_le]
  rw [heq]
  exact eligibleCount_tail sites hnd hSites (by exact_mod_cast hz)

/-- Convert an exponential cut tail into the rational inverse-power bound used by the local lemma. -/
theorem countDeviation_mass_le_inversePower (sites : List (Site old color))
    (hnd : (sites.map Site.vertex).Nodup) (hSites : 0 < sites.length) {z : Rat} (hz : 0 < z)
    (D k r : ℕ) (hD : 0 < D)
    (hGrowth : 2 * (r.factorial : ℝ) * (D : ℝ) ^ k ≤
      (((z : ℝ) ^ 2) / (4 * (sites.length : ℝ))) ^ r) :
    (RandomCut.law n).mass (countDeviation sites z) ≤ 1 / (D : Rat) ^ k := by
  let x := ((z : ℝ) ^ 2) / (4 * (sites.length : ℝ))
  have hzR : 0 < (z : ℝ) := by exact_mod_cast hz
  have hmR : 0 < (sites.length : ℝ) := by exact_mod_cast hSites
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hx : 0 < x := div_pos (sq_pos_of_pos hzR) (mul_pos (by norm_num) hmR)
  have hTail := countDeviation_mass_cast_le sites hnd hSites hz
  have hTail' : ((RandomCut.law n).mass (countDeviation sites z) : ℝ) ≤ 2 * Real.exp (-x) := by
    simpa only [x, neg_div] using hTail
  have hReal := hTail'.trans (two_exp_neg_le_inverse_power hx hDR k r hGrowth)
  have hcast : ((1 / (D : Rat) ^ k : Rat) : ℝ) = 1 / (D : ℝ) ^ k := by push_cast; rfl
  rw [← hcast] at hReal
  exact_mod_cast hReal

/-- Simultaneously choose a cut for a family of fixed-color tests when their exponential tails
meet the symmetric local lemma threshold. -/
theorem exists_cut_avoiding_count_deviations {Test : Type v} [DecidableEq Test]
    (indices : List Test) (hIndices : indices.Nodup) (testColor : Test → C)
    (sites : ∀ t, List (Site old (testColor t))) (threshold : Test → Rat)
    (hSites : ∀ t ∈ indices, 0 < (sites t).length)
    (hDistinct : ∀ t ∈ indices, ((sites t).map Site.vertex).Nodup)
    (hThreshold : ∀ t ∈ indices, 0 < threshold t)
    (adj : Test → Test → Bool) (d : ℕ) (p : Rat) (hSmall : 4 * p * ((d : Rat) + 1) ≤ 1)
    (hDegree : ∀ t ∈ indices, (indices.filter (adj t)).length ≤ d)
    (hDisjoint : ∀ t ∈ indices, ∀ u ∈ indices, u ≠ t → adj t u = false →
      ∀ i, reads (sites t) i → ¬ reads (sites u) i)
    (hTail : ∀ t ∈ indices,
      2 * Real.exp (-((threshold t : ℝ) ^ 2) / (4 * ((sites t).length : ℝ))) ≤ (p : ℝ)) :
    ∃ bits : Fin n → Bool, ∀ t ∈ indices,
      |(eligibleCount (sites t) bits : Rat) - ((sites t).length : Rat) / 2| < threshold t := by
  obtain ⟨bits, hBits⟩ := exists_avoiding_of_bounded_local_dependencies
    (fun _ : Fin n => RandomCut.fairBit) (fun t => countDeviation (sites t) (threshold t))
    indices adj (fun t => reads (sites t)) p d hIndices hSmall hDegree
    (fun t _ => countDeviation_depends (sites t) (threshold t)) hDisjoint (by
      intro t ht
      have h := (countDeviation_mass_cast_le (sites t) (hDistinct t ht) (hSites t ht) (hThreshold t ht)).trans (hTail t ht)
      change (RandomCut.law n).mass (countDeviation (sites t) (threshold t)) ≤ p
      exact_mod_cast h)
  exact ⟨bits, fun t ht => lt_of_not_ge (of_decide_eq_false (hBits t ht))⟩

end
end ColorCut
end WeakTotalColoring
