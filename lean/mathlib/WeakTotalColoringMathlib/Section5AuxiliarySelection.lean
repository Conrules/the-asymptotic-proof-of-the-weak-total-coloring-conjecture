import WeakTotalColoring.LocalTestAvoidance
import WeakTotalColoringMathlib.Section5Cut
import WeakTotalColoringMathlib.Section5CutScales
import WeakTotalColoringMathlib.VirtualAuxiliaryCut
import WeakTotalColoringMathlib.VirtualAuxiliaryLaw

namespace WeakTotalColoring.ColorCut

open FiniteProbability VirtualAuxiliary
open scoped Classical

noncomputable section

universe u

variable {n D M : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (tag : Fin n → Tag)
variable (timePositive : 0 < M)

private abbrev MixedTest (n D : Nat) (Tag : Type u) :=
  CutTest n D Tag ⊕ (Fin n × Fin (D + 1))

private def mixedTests (G : Graph (Fin n)) (D : Nat) (tag : Fin n → Tag) : List (MixedTest n D Tag) :=
  (section5Tests G D tag).map Sum.inl ++ (G.vertices.flatMap (fun v => (List.finRange (D + 1)).map (v, ·))).map Sum.inr

private def mixedTestsAt (G : Graph (Fin n)) (D : Nat) (tag : Fin n → Tag) (v : Fin n) :
    List (MixedTest n D Tag) :=
  (testsAt G D tag v).map Sum.inl ++ (List.finRange (D + 1)).map (fun c => Sum.inr (v,c))

private def mixedRoot : MixedTest n D Tag → Fin n
  | .inl t => t.1
  | .inr t => t.1

private theorem mixedTests_nodup : (mixedTests G D tag).Nodup := by
  have a : ((section5Tests G D tag).map (Sum.inl : CutTest n D Tag → MixedTest n D Tag)).Nodup :=
    List.pairwise_map.mpr ((section5Tests_nodup (G := G) (D := D) tag).imp
      (fun ne eq => ne (Sum.inl.inj eq)))
  have b : ((G.vertices.flatMap (fun v => (List.finRange (D + 1)).map (v, ·))).map
      (Sum.inr : Fin n × Fin (D + 1) → MixedTest n D Tag)).Nodup :=
    List.pairwise_map.mpr ((CoordinateKempeMixing.flatMap_pairs_nodup G.vertices
      (List.finRange (D + 1)) G.vertices_nodup (List.nodup_finRange _)).imp
      (fun ne eq => ne (Sum.inr.inj eq)))
  unfold mixedTests
  apply List.nodup_append.mpr
  refine ⟨a, b, ?_⟩
  intro t ht q hq eq
  obtain ⟨t', _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
  cases eq

private theorem mixedTest_lookup {t : MixedTest n D Tag} (mem : t ∈ mixedTests G D tag) :
    t ∈ mixedTestsAt G D tag (mixedRoot t) := by
  cases t with
  | inl s =>
    have h : s ∈ section5Tests G D tag := by simpa [mixedTests] using mem
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s, mem_testsAt_of_mem_section5Tests tag h, rfl⟩)
  | inr q =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q.2, by simp, rfl⟩)

/-- Degree bound for the combined cut counts and auxiliary-probability tests. -/
def mixedCutDepDegree (D : Nat) : Nat :=
  (D + 1) ^ 6 * (1 + (D + 1) * (D + 2) + (D + 1))

private theorem mixedTestsAt_length (regular : G.Regular D) (v : Fin n) :
    (mixedTestsAt G D tag v).length ≤ 1 + (D + 1) * (D + 2) + (D + 1) := by
  rw [mixedTestsAt, List.length_append, List.length_map, List.length_map, List.length_finRange]
  exact Nat.add_le_add_right (testsAt_length regular tag v) _

private theorem radius_with_head {x u : Fin n} (near : (graphRelations G).Within 2 x u)
    {y : Fin n} (next : u = y ∨ G.Adj u y) : (graphRelations G).Within 3 x y := by
  exact (graphRelations G).within_join near (show (graphRelations G).Within 1 u y from ⟨y,next,rfl⟩)

private theorem auxiliaryCut_scope {Ω : Type u} (P : RealFiniteProbability Ω)
    (mark approve : Ω → Fin n → Prop) (earlier : Ω → Fin n → Fin n → Prop)
    (x : Fin n) (c : Fin (D + 1)) {a b : Fin n → Bool}
    (same : ∀ y, (graphRelations G).Within 3 x y → a y = b y) :
    auxCutMass old c P mark approve earlier x a = auxCutMass old c P mark approve earlier x b := by
  have point (u : Fin n) (hu : (graphRelations G).Within 2 x u) :
      Eligible old a u c ↔ Eligible old b u c := by
    have sameRoot := same u (radius_with_head hu (.inl rfl))
    constructor
    · rintro ⟨y, cell, diff⟩
      exact ⟨y, cell, by rw [← sameRoot, ← same y (radius_with_head hu (.inr cell.choose))]; exact diff⟩
    · rintro ⟨y, cell, diff⟩
      exact ⟨y, cell, by rw [sameRoot, same y (radius_with_head hu (.inr cell.choose))]; exact diff⟩
  unfold auxCutMass
  apply congrArg P.mass
  funext sample
  apply propext
  apply noRetainedNeighbor_congr
  · intro u edge
    exact point u ((graphRelations G).within_two ((graphRelations G).neighbor_refl _) (.inr edge))
  · intro u y one two
    exact point y ((graphRelations G).within_two (.inr one) (.inr two))

private def conditionalAuxLaw (degree : 2 ≤ D) : RealFiniteProbability (Sample n M) :=
  VirtualAuxiliary.auxLaw n (2 / (D : ℝ)) (by positivity) (by
    have d : (2 : ℝ) ≤ D := by exact_mod_cast degree
    exact div_le_one_of_le₀ d (by positivity)) timePositive

/-- The cut-conditional auxiliary probability in the finite grid model. -/
def auxiliaryComparison (degree : 2 ≤ D) (x : Fin n) (c : Fin (D + 1)) (bits : Fin n → Bool) : ℝ :=
  auxCutMass old c (conditionalAuxLaw (n := n) timePositive degree) VirtualAuxiliary.mark approve before x bits

private def combinedBad (degree : 2 ≤ D) (cutTolerance : ℚ) (auxTolerance : ℝ)
    (test : MixedTest n D Tag) (bits : Fin n → Bool) : Bool :=
  match test with
  | .inl t => cutBad old regular tag cutTolerance t bits
  | .inr (x,c) =>
    let f := auxiliaryComparison old timePositive degree x c
    @decide (auxTolerance ≤ |f bits - (RandomCut.law n).toReal.expectation f|) (Classical.propDecidable _)

private theorem combinedBad_local (degree : 2 ≤ D) (cutTolerance : ℚ) (auxTolerance : ℝ)
    (test : MixedTest n D Tag) :
    FiniteProbability.DependsOn (combinedBad old regular tag timePositive degree cutTolerance auxTolerance test)
      (fun y => (graphRelations G).Within 3 (mixedRoot test) y) := by
  cases test with
  | inl t =>
    intro a b same
    apply cutBad_local old regular tag cutTolerance t
    intro y close
    exact same y (radius_with_head close (.inl rfl))
  | inr t =>
    intro a b same
    have eq : auxiliaryComparison old timePositive degree t.1 t.2 a =
        auxiliaryComparison old timePositive degree t.1 t.2 b :=
      auxiliaryCut_scope old _ _ _ _ t.1 t.2 same
    cases t
    simp only [combinedBad, eq]

private theorem combinedBad_mass (degree : 2 ≤ D) (K : Nat) (positiveK : 0 < K)
    (missingBound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    {cutTolerance : ℚ} {auxTolerance : ℝ} {p : ℚ}
    (positiveCut : 0 < cutTolerance) (positiveAux : 0 < auxTolerance)
    (tailCut : 2 * Real.exp (-(cutTolerance : ℝ) ^ 2 / (4 * (D : ℝ) * (K : ℝ) ^ 2)) ≤ (p : ℝ))
    (tailAux : 2 * Real.exp (-(auxTolerance ^ 2 * (D : ℝ) / 40)) ≤ (p : ℝ))
    (test : MixedTest n D Tag) :
    (RandomCut.law n).mass (combinedBad old regular tag timePositive degree cutTolerance auxTolerance test) ≤ p := by
  cases test with
  | inl t =>
    have realBound := (cutBad_mass_le old regular tag K positiveK (by omega) missingBound positiveCut t).trans tailCut
    exact (Rat.cast_le (K := ℝ)).mp realBound
  | inr t =>
    rcases t with ⟨x,c⟩
    let P := conditionalAuxLaw (n := n) timePositive degree
    have single (i : Fin n) : P.mass (fun s => mark s i) = 2 / (D : ℝ) :=
      auxLaw_mark_single _ _ timePositive i
    have pair (i j : Fin n) (ne : i ≠ j) : P.mass (fun s => mark s i ∧ mark s j) = (2 / (D : ℝ)) ^ 2 :=
      auxLaw_mark_pair _ _ timePositive ne
    let f := auxiliaryComparison old timePositive degree x c
    have bound : (RandomCut.law n).toReal.mass
        (fun bits => auxTolerance ≤ |f bits - (RandomCut.law n).toReal.expectation f|) ≤ (p : ℝ) :=
      (auxCutMass_tail old c P _ _ _ regular (by omega) single pair x positiveAux).trans tailAux
    rw [real_mass_as_rat] at bound
    exact (Rat.cast_le (K := ℝ)).mp bound

set_option maxHeartbeats 1000000 in
private theorem exists_mixed_cut_avoiding (degree : 2 ≤ D) (cutTolerance : ℚ) (auxTolerance : ℝ) {p : ℚ}
    (small : 4 * p * ((mixedCutDepDegree D : ℚ) + 1) ≤ 1)
    (massBound : ∀ t : MixedTest n D Tag,
      (RandomCut.law n).mass (combinedBad old regular tag timePositive degree cutTolerance auxTolerance t) ≤ p) :
    ∃ bits : Fin n → Bool, ∀ t ∈ mixedTests G D tag,
      combinedBad old regular tag timePositive degree cutTolerance auxTolerance t bits = false := by
  let tests := mixedTests G D tag
  let roots := fun t : MixedTest n D Tag => if t ∈ tests then [mixedRoot t] else []
  have lookup (t : MixedTest n D Tag) (x : Fin n) (loc : x ∈ roots t) : t ∈ mixedTestsAt G D tag x := by
    by_cases ht : t ∈ tests
    · simp only [roots, if_pos ht, List.mem_singleton] at loc
      rw [loc]
      exact mixedTest_lookup tag ht
    · simp [roots, ht] at loc
  have size (t : MixedTest n D Tag) (ht : t ∈ tests) : (roots t).length ≤ 1 := by simp [roots, ht]
  have d (x : Fin n) : (closedCutNeighbors G x).length ≤ D + 1 := by
    rw [closedCutNeighbors, List.length_cons, show (cutNeighbors G x).length = D from regular x]
  let bad := combinedBad old regular tag timePositive degree cutTolerance auxTolerance
  have inp (t : MixedTest n D Tag) (ht : t ∈ tests) :
      FiniteProbability.DependsOn (bad t) (fun y => ∃ x ∈ roots t, (graphRelations G).Within 3 x y) := by
    intro a b same
    apply combinedBad_local old regular tag timePositive degree cutTolerance auxTolerance t
    intro y reach
    exact same y ⟨mixedRoot t, by simp [roots, ht], reach⟩
  have bound (t : MixedTest n D Tag) (_ : t ∈ tests) : (RandomCut.law n).mass (bad t) ≤ p :=
    massBound t
  exact Nibble.exists_avoiding_neighborhood_tests (fun _ : Fin n => RandomCut.fairBit)
    (graphRelations G) (closedCutNeighbors G) (mem_closedCutNeighbors G)
    tests (mixedTests_nodup tag) roots (mixedTestsAt G D tag) lookup 3 (D + 1) 1
    (1 + (D + 1) * (D + 2) + (D + 1)) p d size (mixedTestsAt_length (tag := tag) regular) bad inp bound
    (by simpa [mixedCutDepDegree] using small)

/-- The initial cut counts and the approximations to all the cut averages
can be imposed by the same local-lemma application. -/
theorem exists_section5_cut_with_auxiliary (degree : 2 ≤ D) (K : Nat) (positiveK : 0 < K)
    (missingBound : ∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ K)
    {cutTolerance : ℚ} {auxTolerance : ℝ} {p : ℚ}
    (positiveCut : 0 < cutTolerance) (positiveAux : 0 < auxTolerance)
    (small : 4 * p * ((mixedCutDepDegree D : ℚ) + 1) ≤ 1)
    (tailCut : 2 * Real.exp (-(cutTolerance : ℝ) ^ 2 / (4 * (D : ℝ) * (K : ℝ) ^ 2)) ≤ (p : ℝ))
    (tailAux : 2 * Real.exp (-(auxTolerance ^ 2 * (D : ℝ) / 40)) ≤ (p : ℝ)) :
    ∃ bits : Fin n → Bool,
      Section5CutGood old regular tag K cutTolerance bits ∧
      ∀ x c, let f := auxiliaryComparison old timePositive degree x c
        |f bits - (RandomCut.law n).toReal.expectation f| < auxTolerance := by
  obtain ⟨bits, good⟩ := exists_mixed_cut_avoiding old regular tag timePositive degree cutTolerance auxTolerance small
    (combinedBad_mass old regular tag timePositive degree K positiveK missingBound positiveCut positiveAux tailCut tailAux)
  refine ⟨bits, section5CutGood_of_avoiding old regular tag K missingBound positiveCut bits
    (fun t ht => good (.inl t) (List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩))), ?_⟩
  intro x c
  have member : (.inr (x,c)) ∈ mixedTests G D tag := List.mem_append_right _
    (List.mem_map.mpr ⟨(x,c), List.mem_flatMap.mpr ⟨x, G.mem_vertices x,
      List.mem_map.mpr ⟨c, by simp, rfl⟩⟩, rfl⟩)
  let f := auxiliaryComparison old timePositive degree x c
  have event := good (.inr (x,c)) member
  change @decide (auxTolerance ≤ |f bits - (RandomCut.law n).toReal.expectation f|)
    (Classical.propDecidable _) = false at event
  exact lt_of_not_ge (of_decide_eq_false event)


/-- The auxiliary comparison tolerance has order (D^{-1/4}). -/
def auxiliaryTolerance (D : Nat) : ℝ := 4 * (cutError D : ℝ) / (D : ℝ)

private theorem mixedDegree_le {D : Nat} (large : 2 ≤ D) :
    (mixedCutDepDegree D : ℝ) + 1 ≤ 512 * (D : ℝ) ^ 8 := by
  have d2 : (2 : ℝ) ≤ D := by exact_mod_cast large
  have a : (D : ℝ) + 1 ≤ 2 * D := by linarith
  have b : (D : ℝ) + 2 ≤ 2 * D := by linarith
  have ap := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ) + 1) a 6
  have product := mul_le_mul a b (by positivity : 0 ≤ (D : ℝ) + 2) (by positivity)
  have dSq : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ D by positivity) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have inside : 1 + ((D : ℝ) + 1) * ((D : ℝ) + 2) + ((D : ℝ) + 1) ≤ 7 * (D : ℝ) ^ 2 :=
    by nlinarith [show (1 : ℝ) ≤ D by linarith]
  have main := mul_le_mul ap inside (by positivity) (by positivity)
  have one : 1 ≤ (D : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  unfold mixedCutDepDegree
  push_cast
  nlinarith

private theorem mixedParameterSmall {D : Nat} (large : 128 ≤ D) :
    (4 : ℚ) * (2 / (D : ℚ) ^ 10) * ((mixedCutDepDegree D : ℚ) + 1) ≤ 1 := by
  have d : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  calc
    _ ≤ 4 * (2 / (D : ℝ) ^ 10) * (512 * (D : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left (mixedDegree_le (show 2 ≤ D by omega)) (by positivity)
    _ = (4096 : ℝ) / (D : ℝ) ^ 2 := by field_simp [d.ne']; ring
    _ ≤ _ := by
      have lower : (128 : ℝ) ≤ D := by exact_mod_cast large
      apply (div_le_iff₀ (by positivity)).mpr
      have square := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 128) lower 2
      nlinarith

/-- A uniform degree cutoff for the combined cut tests and every
conditional auxiliary comparison. -/
theorem eventually_section5_cut_with_auxiliary (C : Nat) (positiveC : 0 < C) :
    ∃ cutoff : Nat, 128 ≤ cutoff ∧ ∀ D ≥ cutoff,
      (cutError D + (cutMissingCap C D : ℚ) / 2) ^ 4 ≤ 256 * (D : ℚ) ^ 3 ∧
      ∀ {n M : Nat} {G : Graph (Fin n)} {Tag : Type u} [DecidableEq Tag]
        (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (tag : Fin n → Tag)
        (timePositive : 0 < M) (degree : 2 ≤ D),
        (∀ v c, (cutMissingSites old regular (cutNeighbors G v) c).length ≤ cutMissingCap C D) →
        ∃ bits : Fin n → Bool,
          Section5CutGood old regular tag (cutMissingCap C D) (cutError D) bits ∧
          ∀ x c, let f := auxiliaryComparison old timePositive degree x c
            |f bits - (RandomCut.law n).toReal.expectation f| < auxiliaryTolerance D := by
  obtain ⟨cutoff, _, scales⟩ := eventually_section5_cut_parameters C positiveC
  refine ⟨max 128 cutoff, Nat.le_max_left _ _, ?_⟩
  intro D large
  have dlarge := (Nat.le_max_left 128 cutoff).trans large
  have dc : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨fourth, zpos, kpos, rawTail⟩ := scales D ((Nat.le_max_right _ _).trans large)
  refine ⟨fourth, ?_⟩
  intro n M G Tag inst old regular tag m degree missing
  have dz : 0 < (cutError D : ℝ) := by exact_mod_cast zpos
  apply exists_section5_cut_with_auxiliary old regular tag m degree (cutMissingCap C D) kpos missing zpos
    (by unfold auxiliaryTolerance; positivity) (mixedParameterSmall dlarge)
  · push_cast
    exact rawTail
  · push_cast
    apply le_trans _ rawTail
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    have k1 : (1 : ℝ) ≤ (cutMissingCap C D : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt kpos
    have kp : (1 : ℝ) ≤ (cutMissingCap C D : ℝ) ^ 2 := one_le_pow₀ k1
    calc
      _ ≤ (cutError D : ℝ) ^ 2 / (4 * (D : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left kp dc.le])
      _ ≤ (2 / 5 : ℝ) * (cutError D : ℝ) ^ 2 / (D : ℝ) := by
        have h : (cutError D : ℝ) ^ 2 / 4 ≤ (2 / 5 : ℝ) * (cutError D : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (cutError D : ℝ)]
        simpa only [div_div] using div_le_div_of_nonneg_right h dc.le
      _ = _ := by unfold auxiliaryTolerance; field_simp [dc.ne']; ring

end

end WeakTotalColoring.ColorCut

