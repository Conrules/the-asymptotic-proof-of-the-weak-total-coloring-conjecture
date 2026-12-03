import WeakTotalColoring.IndexHypergraph
import WeakTotalColoringMathlib.RainbowPaletteTrials

namespace WeakTotalColoring.MultiHypergraph

open Rainbow.CutSampling Rainbow.PaletteSampling FiniteProbability
open scoped Classical
noncomputable section

universe u v
variable {S : Type u} {I : Type v} {n : Nat}

theorem restrict_codegree_le (H : MultiHypergraph S I) (active : I → Bool) (s t : S) :
    (H.restrictItems active).codegree s t ≤ H.codegree s t := by
  rw [H.restrict_codegree]
  unfold codegree incident
  rw [List.filter_filter]
  apply List.Nodup.length_le_of_subset (H.items_nodup.filter _)
  intro i hi
  obtain ⟨inItems, hit⟩ := List.mem_filter.mp hi
  obtain ⟨_, both⟩ := Bool.and_eq_true_iff.mp hit
  exact List.mem_filter.mpr ⟨inItems, Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp both).2, (Bool.and_eq_true_iff.mp both).1⟩⟩

variable (H : MultiHypergraph S (Fin n))

private theorem incident_nodup (s : S) : (H.incident s).Nodup := H.items_nodup.filter _

private def incidenceTest (s : S) : CountTest (Fin n) n :=
  degreeTest (Function.Embedding.refl _) true (H.incident s) (incident_nodup H s) some
    (fun _ _ _ atA atB => (Option.some.inj atA).trans (Option.some.inj atB).symm)

private theorem incidenceTest_eq (s : S) (bits : Fin n → Bool) :
    (incidenceTest H s).evaluate bits = (H.restrictItems bits).degree s := by
  unfold incidenceTest
  rw [degreeTest_evaluate, H.restrict_degree]
  simp only [Option.filter_some, Function.Embedding.refl_apply]
  have cell (i : Fin n) : (if decide (bits i = true) = true then some i else none).isSome = bits i := by
    cases bits i <;> rfl
  simp only [cell, List.countP_eq_length_filter, incident, List.filter_filter]

private theorem incidenceTest_mean (s : S) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (trialLaw p p0 p1 n).toReal.expectation (fun bits => ((incidenceTest H s).evaluate bits : ℝ)) =
      (p : ℝ) * (H.degree s : ℝ) := by
  unfold incidenceTest
  rw [expectation_degreeTest]
  simp [sideProbability, degree]

def activeSlots : List S := H.slots.filter fun s => decide (0 < H.degree s)

theorem activeSlots_length_le (k : Nat) (uniform : H.IsUniform k) :
    H.activeSlots.length ≤ k*H.items.length := by
  let fan (i : Fin n) := H.slots.filter (H.contains i)
  have counted (items : List (Fin n)) : (items.flatMap fan).length = k*items.length := by
    induction items with
    | nil => simp
    | cons i rest ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ,
        show (fan i).length = k from uniform i, Nat.add_comm]
  rw [← counted H.items]
  apply List.Nodup.length_le_of_subset (H.slots_nodup.filter _)
  intro s hs
  have positive : 0 < H.degree s := of_decide_eq_true (List.mem_filter.mp hs).2
  obtain ⟨i, listed, hit⟩ := List.length_filter_pos_iff.mp positive
  exact List.mem_flatMap.mpr ⟨i, listed, List.mem_filter.mpr ⟨H.mem_slots s, hit⟩⟩

/-- Thin an indexed host to a much smaller working degree. Only
positive-degree slots require random tests. -/
theorem exists_sparsified_degrees_active (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (V z : ℝ)
    (V0 : 0 < V) (z0 : 0 < z)
    (variance : ∀ s, 9 * (p : ℝ) * (H.degree s : ℝ) ≤ V)
    (small : ((H.activeSlots).length : ℝ) * (2 * Real.exp (-(z ^ 2) / (2 * (V + 3 * z)))) < 1) :
    ∃ bits : Fin n → Bool, ∀ s,
      |((H.restrictItems bits).degree s : ℝ) - (p : ℝ) * (H.degree s : ℝ)| < z := by
  let bad (s : S) (bits : Fin n → Bool) :=
    decide (z ≤ |((H.restrictItems bits).degree s : ℝ) - (p : ℝ) * (H.degree s : ℝ)|)
  obtain ⟨bits, _, good⟩ := exists_avoiding_under (trialLaw p p0 p1 n) (fun _ => True) (fun _ _ _ => trivial)
    (H.activeSlots.map bad) (2 * Real.exp (-(z ^ 2) / (2 * (V + 3 * z)))) (by
      intro e he
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
      have tail := (incidenceTest H s).mass_deviation_le_uniform p p0 p1 V z (variance s) V0 z0
      dsimp only at tail
      change (trialLaw p p0 p1 n).toReal.mass (fun bits => z ≤ |((incidenceTest H s).evaluate bits : ℝ) -
        (trialLaw p p0 p1 n).toReal.expectation (fun y => ((incidenceTest H s).evaluate y : ℝ))|) ≤ _ at tail
      rw [incidenceTest_mean] at tail
      simp_rw [incidenceTest_eq] at tail
      simpa [bad, ← mass_toReal] using tail)
    (by simpa using small)
  refine ⟨bits, fun s => ?_⟩
  by_cases h : 0 < H.degree s
  · have active : s ∈ H.activeSlots := List.mem_filter.mpr ⟨H.mem_slots s, decide_eq_true h⟩
    exact lt_of_not_ge (of_decide_eq_false (good (bad s) (List.mem_map_of_mem active)))
  · have degreeZero : H.degree s = 0 := Nat.eq_zero_of_not_pos h
    have sampleZero : (H.restrictItems bits).degree s = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [H.restrict_degree, ← degreeZero]
      simpa only [degree, incident, List.filter_filter] using List.length_filter_le bits (H.incident s)
    simpa [degreeZero, sampleZero] using z0

/-- The same thinning estimate using every enumerated slot as an
upper bound on the number of tests. -/
theorem exists_sparsified_degrees (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (V z : ℝ)
    (V0 : 0 < V) (z0 : 0 < z)
    (variance : ∀ s, 9 * (p : ℝ) * (H.degree s : ℝ) ≤ V)
    (small : (H.slots.length : ℝ) * (2 * Real.exp (-(z ^ 2) / (2 * (V + 3 * z)))) < 1) :
    ∃ bits : Fin n → Bool, ∀ s,
      |((H.restrictItems bits).degree s : ℝ) - (p : ℝ) * (H.degree s : ℝ)| < z := by
  apply H.exists_sparsified_degrees_active p p0 p1 V z V0 z0 variance
  have bound : ((H.activeSlots).length : ℝ) ≤ (H.slots.length : ℝ) := by
    exact_mod_cast List.length_filter_le (fun s => decide (0 < H.degree s)) H.slots
  exact (mul_le_mul_of_nonneg_right bound (by positivity)).trans_lt small

end
end WeakTotalColoring.MultiHypergraph
