import WeakTotalColoring.CompletionRows
import WeakTotalColoring.IndexHypergraph
import WeakTotalColoringMathlib.NormalizedCleanup

namespace WeakTotalColoring.DegreeCompletion

noncomputable section
open scoped Classical

universe u v

variable {S : Type u} {I : Type v}

/-- Fill the nontarget slots to the common lower integer degree. The
target slots retain their original incidences, including their degrees. -/
theorem normalized_degree_at_slot (H : MultiHypergraph S I) {k : Nat} (zero : Fin k)
    (target : S → Bool) {base γ D : ℝ} (base0 : 0 ≤ base) (γ0 : 0 ≤ γ) (D0 : 0 ≤ D)
    (large : (1 : ℝ) ≤ γ * base * D / 100)
    (targetDegree : ∀ s, target s = true →
      (1 - γ / 100) * base * D ≤ (H.degree s : ℝ) ∧
        (H.degree s : ℝ) ≤ (1 + γ / 100) * base * D)
    (outsideDegree : ∀ s, target s = false → (H.degree s : ℝ) ≤ base * D)
    (x : CopiedSlot S k ⌊base * D⌋₊) :
    let G := completed (zero := zero) (nontargetDeficit_le H target ⌊base * D⌋₊) H
    (1 - γ / 100) * base * D ≤ (G.degree x : ℝ) ∧
      (G.degree x : ℝ) ≤ (1 + γ / 100) * base * D := by
  dsimp only
  cases atTarget : target x.1
  · rw [completed_nontarget_degree H zero target _ x atTarget,
      max_eq_right (Nat.le_floor (outsideDegree x.1 atTarget))]
    have down := Nat.lt_floor_add_one (base * D)
    have up := Nat.floor_le (mul_nonneg base0 D0)
    constructor
    · linarith only [down, large]
    · linarith only [up, mul_nonneg (mul_nonneg γ0 base0) D0]
  · rw [completed_target_degree H zero target _ x atTarget]
    exact targetDegree x.1 atTarget

/-- Completion only introduces a possible codegree of one between copies
of the same original slot. Thus any real upper bound at least one persists. -/
theorem completed_codegree_real_le (H : MultiHypergraph S I) {k J : Nat}
    (zero : Fin k) {deficit : S → Nat} (cap : ∀ s, deficit s ≤ J)
    {B : ℝ} (B1 : 1 ≤ B) (codegree : ∀ {s t}, s ≠ t → (H.codegree s t : ℝ) ≤ B)
    {x y : CopiedSlot S k J} (different : x ≠ y) :
    ((completed (zero := zero) cap H).codegree x y : ℝ) ≤ B := by
  have upper := completed_codegree_bound (zero := zero) cap H ⌊B⌋₊
    (fun {s t} ne => Nat.le_floor (codegree (s := s) (t := t) ne)) different
  have one : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by simpa using B1)
  rw [max_eq_left one] at upper
  exact (by exact_mod_cast upper :
    ((completed (zero := zero) cap H).codegree x y : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans
      (Nat.floor_le (zero_le_one.trans B1))

end
end WeakTotalColoring.DegreeCompletion

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open scoped Classical
open DegreeCompletion ConflictCleanup

universe u v w z t

/-- Apply the sampled-host construction directly to target and nontarget
slots. Copying preserves the graph codegree, labels and test multiplicity. -/
theorem exists_cleanup_with_copied_targets {baseRate : ℚ} {γ δ : ℝ}
    (base0 : 0 < baseRate) (base1 : baseRate ≤ 1) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (δ0 : 0 < δ)
    (k b A a codegreeFactor dMin : Nat) (k0 : 0 < k) (b0 : 0 < b) (factor0 : 0 < codegreeFactor) :
    ∃ (d : Nat) (w₀ μ : ℝ) (D₀ : Nat), dMin ≤ d ∧ 0 < d ∧ 0 < w₀ ∧
      w₀ = (initialConflictFactor baseRate b : ℝ) ∧ 0 < μ ∧ 0 < D₀ ∧
      ∀ (D : Nat), D₀ ≤ D →
      ∀ {V : Type w} {S : Type u} {I : Type v} {C : Type z}
        (G : Graph V) (H : MultiHypergraph S I) (host : LabelledConflictHost G H C)
        {Test : Type t} (tests : List Test), tests.Nodup → ∀ (row : Test → List S) (target : S → Bool),
      H.IsUniform k →
      (∀ i, (host.labels i).length ≤ b) →
      (∀ x, G.degree x ≤ D) →
      (∀ {x y}, x ≠ y → (G.codegree x y : ℝ) ≤ μ * (D : ℝ)) →
      (∀ s, target s = true →
        (1 - γ / 100) * (baseRate : ℝ) * (D : ℝ) ≤ (H.degree s : ℝ) ∧
          (H.degree s : ℝ) ≤ (1 + γ / 100) * (baseRate : ℝ) * (D : ℝ)) →
      (∀ s, target s = false → (H.degree s : ℝ) ≤ (baseRate : ℝ) * (D : ℝ)) →
      (∀ {s t}, s ≠ t → (H.codegree s t : ℝ) ≤ (codegreeFactor : ℝ) * (μ * (D : ℝ) + 1)) →
      (∀ t ∈ tests, (row t).length ≤ A * D) →
      (∀ t ∈ tests, (row t).Nodup) →
      (∀ s, (testsAtSlot tests row s).length ≤ D ^ a) →
      let initial := ⌊(baseRate : ℝ) * (D : ℝ)⌋₊
      let zero : Fin k := ⟨0, k0⟩
      let H' := completed (zero := zero) (nontargetDeficit_le H target initial) H
      ∃ s : ConflictCleanup H'.indexed,
        s.conflict = H'.indexedConflicts (completedConflicts host.conflict) ∧
        s.degreeLimit = ⌊(1 + γ / 2) * (d : ℝ)⌋₊ ∧ s.conflictLimit = ⌊w₀ * (d : ℝ)⌋₊ ∧ s.mixedLimit = 2 ∧
        ∀ test ∈ cartesian tests (words k initial),
          lowSlotCount H'.indexed (copiedRow row test) ⌈(1 - γ / 2) * (d : ℝ)⌉₊ s.kept ≤
            ⌊2 * δ * (D : ℝ)⌋₊ + ⌊2 * δ * (D : ℝ)⌋₊ * k := by
  obtain ⟨d, w₀, μ, cutoff, dl, dp, wp, exactW, μp, cutoff0, selection⟩ :=
    exists_cleanup_of_normalized_degrees.{u,t,w,z} base0 base1 γ0 γ1 δ0 k b A a codegreeFactor dMin k0 b0
  have baseR0 : 0 < (baseRate : ℝ) := by exact_mod_cast base0
  obtain ⟨floorGate, floorLarge⟩ := exists_nat_gt (100 / (γ * (baseRate : ℝ)))
  refine ⟨d, w₀, μ, max cutoff floorGate, dl, dp, wp, exactW, μp,
    Nat.lt_of_lt_of_le cutoff0 (Nat.le_max_left _ _), ?_⟩
  intro D large V S I C G H host Test tests testsDistinct row target uniform labelCount degree codeg
    targetDegree outsideDegree hostCodeg rowSizes distinct multiplicity
  have cutoffD : cutoff ≤ D := (Nat.le_max_left _ _).trans large
  have D0 : 0 < (D : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le cutoff0 cutoffD
  have floorD : (floorGate : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.le_max_right _ _).trans large
  have margin : 1 ≤ γ * (baseRate : ℝ) * (D : ℝ) / 100 := by
    have h := (div_le_iff₀ (mul_pos γ0 baseR0)).mp (floorLarge.le.trans floorD)
    linarith only [h]
  let initial := ⌊(baseRate : ℝ) * (D : ℝ)⌋₊
  let zero : Fin k := ⟨0, k0⟩
  let cap := nontargetDeficit_le H target initial
  let H' := completed (zero := zero) cap H
  let G' := G.disjointCopies (words k initial) words_nodup mem_words
  let host' : LabelledConflictHost G' H' C := host.completedWithLabels (zero := zero) cap
  let tests' := cartesian tests (words k initial)
  have uniform' : H'.indexed.IsUniform k := H'.indexed_isUniform (completed_uniform cap H uniform)
  have counts' : ∀ i, (host'.indexed.labels i).length ≤ b :=
    fun i => host.completedWithLabels_label_bound cap labelCount (H'.itemAtIndex i)
  have degree' : ∀ x, G'.degree x ≤ D := by
    intro x
    exact (Graph.disjointCopies_degree G (words k initial) words_nodup mem_words x).le.trans (degree x.1)
  have codeg' : ∀ {x y}, x ≠ y → (G'.codegree x y : ℝ) ≤ μ * (D : ℝ) := by
    intro x y ne
    have original : ∀ {x y}, x ≠ y → G.codegree x y ≤ ⌊μ * (D : ℝ)⌋₊ :=
      fun h => Nat.le_floor (codeg h)
    have h := Graph.disjointCopies_codegree_le G (words k initial) words_nodup mem_words @original ne
    have lift : (G'.codegree x y : ℝ) ≤ (⌊μ * (D : ℝ)⌋₊ : ℝ) := by exact_mod_cast h
    exact lift.trans (Nat.floor_le (mul_nonneg μp.le D0.le))
  have normalized (s : CopiedSlot S k initial) :
      (1 - γ / 100) * (baseRate : ℝ) * (D : ℝ) ≤ (H'.indexed.degree s : ℝ) ∧
      (H'.indexed.degree s : ℝ) ≤ (1 + γ / 100) * (baseRate : ℝ) * (D : ℝ) := by
    rw [H'.indexed_degree]
    exact normalized_degree_at_slot H zero target baseR0.le γ0.le D0.le margin targetDegree outsideDegree s
  have slotCodeg' : ∀ s t, s ≠ t → (H'.indexed.codegree s t : ℝ) ≤
      (codegreeFactor : ℝ) * (μ * (D : ℝ) + 1) := by
    intro x y ne
    rw [H'.indexed_codegree]
    have one : (1 : ℝ) ≤ (codegreeFactor : ℝ) := by exact_mod_cast Nat.succ_le_of_lt factor0
    have ample : 1 ≤ (codegreeFactor : ℝ) * (μ * (D : ℝ) + 1) :=
      one.trans (le_mul_of_one_le_right (by positivity) (by linarith [mul_nonneg μp.le D0.le]))
    exact completed_codegree_real_le H zero cap ample @hostCodeg ne
  have rows' : ∀ t ∈ tests', (copiedRow row t).length ≤ A * D := by
    intro test ht
    rw [copiedRow_length]
    exact rowSizes test.1 (mem_cartesian.mp ht).1
  have rowDistinct' : ∀ t ∈ tests', (copiedRow row t).Nodup := fun test ht =>
    copiedRow_nodup row test (distinct test.1 (mem_cartesian.mp ht).1)
  have times' : ∀ s, (testsAtSlot tests' (copiedRow row) s).length ≤ D ^ a := by
    intro s
    change (testsAtSlot (cartesian tests (words k initial)) (copiedRow row) s).length ≤ _
    rw [copied_test_multiplicity tests testsDistinct (words k initial) words_nodup mem_words row s]
    exact multiplicity s.1
  exact selection D cutoffD G' H'.indexed host'.indexed tests'
    (cartesian_nodup testsDistinct words_nodup) (copiedRow row) uniform' counts' degree' @codeg'
    normalized slotCodeg' rows' rowDistinct' times'

end
end WeakTotalColoring.CleanupSampling
