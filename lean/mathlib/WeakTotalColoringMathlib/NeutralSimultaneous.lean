import WeakTotalColoringMathlib.NeutralBlockTests
import WeakTotalColoringMathlib.LocalFinsetAvoidance

namespace WeakTotalColoring.NeutralSelection

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B]
variable {G : Graph V} (old : EdgeColoring G C)
variable (missing : V → C) (block : V → B) (eligible : Finset V)
variable (data : B → BlockData V C)

/-- Simultaneously choose all neutral assignments. The accepted
outcome has the residual head slack used by the rainbow step. -/
theorem exists_neutral_with_head_slack (D R H K : Nat) (p : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1) (badRate : Rat)
    (degree : ∀ x, G.degree x ≤ D)
    (rowCap : ∀ b, (data b).rows.card ≤ R) (headCap : ∀ b, (data b).heads.card ≤ H)
    (crowd : ∀ y, (competitors G missing block eligible y).card ≤ 2*K)
    (within : ∀ b x, x ∈ (data b).rows → block x = b)
    (absent : ∀ x, old.IsMissing x (missing x))
    (available : ∀ b x, x ∈ (data b).rows → x ∈ eligible → missing x ∈ (data b).colors)
    (bounded : ∀ b c, c ∈ (data b).colors → ((data b).rows.filter (fun x => missing x = c)).card ≤ K)
    (smallActivation : ((K:ℝ)+1)*(p:ℝ) ≤ 1) (smallColor : (K:ℝ)*(p:ℝ) ≤ 0.08)
    (positive : ∀ b, 0 < rowMean G missing block eligible (data b).rows p p0 p1)
    (smallTail : ∀ b, let z := 0.01*rowMean G missing block eligible (data b).rows p p0 p1
      let swing : ℝ := ((2*(2*K+1) : Nat) : ℝ)
      2*Real.exp (-(z^2)/(2*((R*(2*K+1) : Nat)*swing^2+1+swing*z))) ≤ (badRate:ℝ))
    (smallDependency : 4*badRate*((((R*(2*K+1))*((D+1)*(H+1)) : Nat) : Rat)+1) ≤ 1) :
    ∃ bits : Bits V, ∀ b,
      let draws := keptRows G missing block eligible (data b).rows bits
      let left := (data b).rows.card-draws.card
      let mean := rowMean G missing block eligible (data b).rows p p0 p1
      |(draws.card : ℝ)-mean| < 0.01*mean ∧
      ∀ z ∈ (data b).heads,
        let head := headMatching G old (data b).rows (data b).colors z (data b).allowed
        (head.survivors (kept G missing block eligible) (selectedColor G missing block eligible (data b).rows)
          bits : ℝ) ≤ (left:ℝ)-0.9*mean := by
  let P := law (V := V) p p0 p1
  let f := statistic old missing block eligible data
  let mean := fun (b : B) => rowMean G missing block eligible (data b).rows p p0 p1
  let margin (b : B) : ℝ := 0.01*mean b
  let swing : ℝ := ((2*(2*K+1) : Nat) : ℝ)
  let bad (t : TestKey B V) (bits : Bits V) : Bool :=
    decide (margin t.1 ≤ |f t bits-P.toReal.expectation (f t)|)
  let scope := testScope (G := G) missing block eligible data
  have dep (t : TestKey B V) (_ : t ∈ testKeys data) :
      FiniteProbability.DependsOn (bad t) (fun i => i ∈ scope t) := by
    intro a b agree
    have eq := statistic_local old missing block eligible data t a b (fun y read =>
      agree (index V y) (Finset.mem_image_of_mem _ read))
    simp only [bad, f, eq]
  have badBound (t : TestKey B V) (_ : t ∈ testKeys data) : P.mass (bad t) ≤ badRate := by
    have swingPos : 0 < swing := by
      dsimp only [swing]
      exact_mod_cast (show 0 < 2*(2*K+1) by omega)
    have ratePos : 0 < margin t.1 := mul_pos (by norm_num) (positive t.1)
    have estimate := local_statistic_tail p p0 p1 (f t)
      (reads G missing block eligible (data t.1).rows) (R*(2*K+1))
      ((reads_card_le G missing block eligible (data t.1).rows K (fun y _ => crowd y)).trans
        (Nat.mul_le_mul_right _ (rowCap t.1)))
      (statistic_local old missing block eligible data t) swing swingPos
      (fun i a b same => statistic_oscillation old missing block eligible data t a b i K crowd same)
      (margin t.1) ratePos
    have cast : (P.mass (bad t) : ℝ) ≤ (badRate:ℝ) := by
      rw [← FiniteProbability.mass_toReal]
      simpa only [bad, decide_eq_true_eq] using estimate.trans (smallTail t.1)
    exact_mod_cast cast
  obtain ⟨bits, accepts⟩ := exists_avoiding_finset_scopes (trial p p0 p1) (testKeys data) scope
    (R*(2*K+1)) ((D+1)*(H+1))
    (fun t _ => testScope_card_le missing block eligible data t K R rowCap crowd)
    (fun i => testScope_columns_le missing block eligible data i D H degree headCap within)
    bad badRate dep badBound smallDependency
  have close (t : TestKey B V) (present : t ∈ testKeys data) :
      |f t bits-P.toReal.expectation (f t)| < margin t.1 :=
    lt_of_not_ge (of_decide_eq_false (accepts t present))
  refine ⟨bits, fun b => ⟨close (b,none) (tests_none_mem data b), ?_⟩⟩
  intro z hz
  let head := headMatching G old (data b).rows (data b).colors z (data b).allowed
  let survive := head.survivors (kept G missing block eligible) (selectedColor G missing block eligible (data b).rows)
  have keptCard : (keptRows G missing block eligible (data b).rows bits).card ≤ (data b).rows.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have fits : head.cells.card ≤ (data b).rows.card := by
    rw [← Finset.card_image_of_injOn head.rowInjective]
    apply Finset.card_le_card
    exact Finset.image_subset_iff.mpr fun e he => (Finset.mem_product.mp (head.inside he)).1
  have favorable : 0 ≤ (1-((K:ℝ)+1)*(p:ℝ))*(((data b).rows.card:ℝ)-head.cells.card) :=
    mul_nonneg (sub_nonneg.mpr smallActivation) (sub_nonneg.mpr (by exact_mod_cast fits))
  have expected := expected_head_slack G missing block eligible old (data b).rows (data b).colors z (data b).allowed b
    (data b).balanced (within b) absent (available b) K (bounded b) p p0 p1
  have headBound : P.toReal.expectation (fun bits => (survive bits : ℝ)) ≤
      ((data b).rows.card:ℝ)-(2-(K:ℝ)*(p:ℝ))*mean b := by
    change P.toReal.expectation (fun bits => (survive bits:ℝ)) ≤
      ((data b).rows.card:ℝ)-(2-(K:ℝ)*(p:ℝ))*mean b-
        (1-((K:ℝ)+1)*(p:ℝ))*(((data b).rows.card:ℝ)-head.cells.card) at expected
    exact expected.trans (sub_le_self _ favorable)
  exact head_slack_of_deviations (data b).rows.card _ _ _ _ _ (positive b).le smallColor headBound
    (close (b,none) (tests_none_mem data b)).le (close (b,some z) (tests_head_mem data b hz)).le keptCard

end
end WeakTotalColoring.NeutralSelection
