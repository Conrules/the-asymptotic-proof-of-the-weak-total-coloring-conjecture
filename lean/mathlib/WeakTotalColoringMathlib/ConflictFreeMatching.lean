import WeakTotalColoringMathlib.MatchingAfterCleanup
import WeakTotalColoringMathlib.NormalizeTargets

namespace WeakTotalColoring.CleanupSampling

noncomputable section
open scoped Classical
open DegreeCompletion ConflictCleanup Talagrand.NibbleConcentration

universe u v w z t

/-- The matching lemma with selectable degree-window and codegree constants.
The constants depend only on the numerical hypotheses. Every finite
host and every admissible family of target rows share the same cutoff. -/
theorem exists_conflictFree_matching_with_small_uncovered {baseRate : ℚ} {error : ℝ}
    (base0 : 0 < baseRate) (base1 : baseRate ≤ 1) (error0 : 0 < error)
    (k b A a codegreeFactor : Nat) (k0 : 0 < k) (b0 : 0 < b) (factor0 : 0 < codegreeFactor) :
    ∃ (γ μ : ℝ) (D₀ : Nat), 0 < γ ∧ γ ≤ 1 ∧ 0 < μ ∧ 0 < D₀ ∧
      ∀ D ≥ D₀, ∀ {V : Type w} {S : Type u} {I : Type v} {C : Type z}
        (G : Graph V) (H : MultiHypergraph S I) (host : LabelledConflictHost G H C)
        {Test : Type t} (tests : List Test), tests.Nodup → ∀ (row : Test → List S) (target : S → Bool),
      H.IsUniform k →
      (∀ i, (host.labels i).length ≤ b) →
      (∀ x, G.degree x ≤ D) →
      (∀ {x y}, x ≠ y → (G.codegree x y : ℝ) ≤ μ*(D : ℝ)) →
      (∀ s, target s = true →
        (1-γ/100)*(baseRate : ℝ)*(D : ℝ) ≤ (H.degree s : ℝ) ∧
        (H.degree s : ℝ) ≤ (1+γ/100)*(baseRate : ℝ)*(D : ℝ)) →
      (∀ s, target s = false → (H.degree s : ℝ) ≤ (baseRate : ℝ)*(D : ℝ)) →
      (∀ {s t}, s ≠ t → (H.codegree s t : ℝ) ≤ (codegreeFactor : ℝ)*(μ*(D : ℝ)+1)) →
      (∀ i j, host.conflict.adjacent i j = true → ∀ s,
        H.contains i s = true → H.contains j s = false) →
      (∀ t ∈ tests, (row t).length ≤ A*D) → (∀ t ∈ tests, (row t).Nodup) →
      (∀ t ∈ tests, ∀ s ∈ row t, target s = true) →
      (∀ s, (testsAtSlot tests row s).length ≤ D^a) →
      ∃ chosen : List I, H.IsMatching chosen ∧
        chosen.Pairwise (fun i j => host.conflict.adjacent i j = false) ∧
        ∀ t ∈ tests, (H.uncoveredIn chosen (row t) : ℝ) ≤ error*(D : ℝ) := by
  let w := initialConflictFactor baseRate b
  have w0 : 0 < w := by unfold w initialConflictFactor; positivity
  have wR0 : 0 < (w : ℝ) := by exact_mod_cast w0
  let Ccap : ℝ := 2*(k : ℝ)+(w : ℝ)
  have C0 : 0 < Ccap := by dsimp [Ccap]; positivity
  let loss := error/(2*((A : ℝ)+1))
  let δ := error/(4*((k : ℝ)+1))
  have loss0 : 0 < loss := by dsimp [loss]; positivity
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨γ, γ0, γ1, dMin, _, plans⟩ := exists_round_plan k 2 k0 w w0 C0 loss0
  have γR0 : 0 < (γ : ℝ) := by exact_mod_cast γ0
  obtain ⟨d, w', μ, B, dBig, d0, _, wEq, μ0, B0, cleanup⟩ :=
    exists_cleanup_with_copied_targets.{u,v,w,z,t} base0 base1 γR0 γ1 δ0 k b A a codegreeFactor dMin k0 b0 factor0
  let zero : Fin k := ⟨0, k0⟩
  let cap := k*⌊(1+(γ : ℝ)/2)*(d : ℝ)⌋₊ + ⌊(w : ℝ)*(d : ℝ)⌋₊
  have capU : (cap : ℝ) ≤ Ccap*(d : ℝ) := filled_static_neighbor_cap k d γR0.le γ1 wR0.le
  obtain ⟨plan⟩ := plans d dBig cap capU
  obtain ⟨R, _, select⟩ := eventually_matching_after_cleanup.{u,t} zero d0 γR0.le γ1 wR0.le loss0 A a plan
  refine ⟨(γ : ℝ), μ, max B R, γR0, γ1, μ0, B0.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D large V S I C G H host Test tests testsDistinct row target uniform labels Gdegree Gcodegree
    targetDegree outsideDegree hostCodegree disjoint sizes distinct allTargets times
  have DB : B ≤ D := (Nat.le_max_left _ _).trans large
  have DR : R ≤ D := (Nat.le_max_right _ _).trans large
  let initial := ⌊(baseRate : ℝ)*(D : ℝ)⌋₊
  let firstCap := nontargetDeficit_le H target initial
  let F := completed (zero := zero) firstCap H
  let tests' := cartesian tests (words k initial)
  obtain ⟨sample, conflictEq, degreeEq, cLimit, mixedEq, low⟩ :=
    cleanup D DB G H host tests testsDistinct row target uniform labels Gdegree @Gcodegree
      targetDegree outsideDegree @hostCodegree sizes distinct times
  have cLimit' : sample.conflictLimit = ⌊(w : ℝ)*(d : ℝ)⌋₊ := cLimit.trans (by rw [wEq])
  have uniform' : F.indexed.IsUniform k := F.indexed_isUniform (completed_uniform firstCap H uniform)
  have noMeet (i j) (near : sample.conflict.adjacent i j = true) (s)
      (hit : F.indexed.contains i s = true) : F.indexed.contains j s = false := by
    rw [conflictEq] at near
    exact completed_conflicts_disjoint H firstCap host.conflict
      (fun {i j} link => disjoint i j link) near s hit
  have sizes' (t) (ht : t ∈ tests') : (copiedRow row t).length ≤ A*D := by
    rw [copiedRow_length]
    exact sizes t.1 (mem_cartesian.mp ht).1
  have distinct' (t) (ht : t ∈ tests') : (copiedRow row t).Nodup :=
    copiedRow_nodup row t (distinct t.1 (mem_cartesian.mp ht).1)
  have times' (s : CopiedSlot S k initial) : (testsAtSlot tests' (copiedRow row) s).length ≤ D^a := by
    change (testsAtSlot (cartesian tests (words k initial)) (copiedRow row) s).length ≤ _
    rw [copied_test_multiplicity tests testsDistinct (words k initial) words_nodup mem_words row s]
    exact times s.1
  obtain ⟨selected, matching, compatible, coverage⟩ := select D DR F.indexed sample tests'
    (cartesian_nodup testsDistinct words_nodup) (copiedRow row) uniform' noMeet degreeEq cLimit' mixedEq
    sizes' distinct' times'
  rw [conflictEq] at compatible
  let copy : Word k initial := fun _ => zero
  obtain ⟨chosen, finalMatching, finalCompatible, projected⟩ :=
    project_target_indexed_matching (H := H) (d := initial) zero target host.conflict copy selected matching compatible
  refine ⟨chosen, finalMatching, finalCompatible, ?_⟩
  intro test ht
  have listed : (test, copy) ∈ tests' := mem_cartesian.mpr ⟨ht, mem_words copy⟩
  rw [projected (row test) (allTargets test ht)]
  have hCoverage := coverage (test, copy) listed
  have hLow := low (test, copy) listed
  have lowReal : (lowSlotCount F.indexed (copiedRow row (test, copy)) ⌈(1-(γ : ℝ)/2)*(d : ℝ)⌉₊
      sample.kept : ℝ) ≤ (⌊2*δ*(D : ℝ)⌋₊ : ℝ)*((k : ℝ)+1) := by
    have h : (lowSlotCount F.indexed (copiedRow row (test, copy)) ⌈(1-(γ : ℝ)/2)*(d : ℝ)⌉₊
        sample.kept : ℝ) ≤
        (⌊2*δ*(D : ℝ)⌋₊ : ℝ) + (⌊2*δ*(D : ℝ)⌋₊ : ℝ)*(k : ℝ) := by exact_mod_cast hLow
    linarith only [h]
  have capLow : (⌊2*δ*(D : ℝ)⌋₊ : ℝ)*((k : ℝ)+1) ≤ (error/2)*(D : ℝ) := by
    calc
      _ ≤ (2*δ*(D : ℝ))*((k : ℝ)+1) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = _ := by
        dsimp [δ]
        field_simp
        ring
  have hRate : (loss*(A : ℝ)+loss)*(D : ℝ) = (error/2)*(D : ℝ) := by
    dsimp [loss]
    field_simp
  have h := (show (F.indexed.uncoveredIn selected (copiedRow row (test, copy)) : ℝ) ≤ _ from hCoverage)
  change (F.indexed.uncoveredIn selected (copiedRow row (test, copy)) : ℝ) ≤ error*(D : ℝ)
  linarith only [h, lowReal.trans capLow, hRate]

end
end WeakTotalColoring.CleanupSampling
