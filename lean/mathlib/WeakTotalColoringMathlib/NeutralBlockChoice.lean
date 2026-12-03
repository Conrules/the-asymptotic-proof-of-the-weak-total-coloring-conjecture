import WeakTotalColoringMathlib.NeutralSimultaneous
import WeakTotalColoringMathlib.NeutralActivation

namespace WeakTotalColoring.NeutralSelection

open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B]
variable {G : Graph V} (old : EdgeColoring G C)
variable (missing : V → C) (block : V → B) (eligible : Finset V)
variable (data : B → BlockData V C)

omit [DecidableEq C] [DecidableEq B] [Fintype B] in
private theorem neutral_mean_window (D K A : Nat) (rows : Finset V)
    (rowCap : rows.card ≤ 2*D) (enough : D ≤ 4*(rows ∩ eligible).card)
    (crowd : ∀ y, (competitors G missing block eligible y).card ≤ 2*K)
    (activation : ((K:ℝ)+1)*(activationProbability D A:ℝ) ≤ 1/100) :
    let p := activationProbability D A
    let range := activationProbability_range D A
    let mean := rowMean G missing block eligible rows p range.1.le range.2
    (D:ℝ)/(10*((logScale D : Nat):ℝ)^A) ≤ mean ∧ mean ≤ 2*(D:ℝ) := by
  let p := activationProbability D A
  have p0 : 0 ≤ p := (activationProbability_range D A).1.le
  have p1 : p ≤ 1 := (activationProbability_range D A).2
  have nonneg : (0:ℝ) ≤ (p:ℝ) := by exact_mod_cast p0
  have realOne : (p:ℝ) ≤ 1 := by exact_mod_cast p1
  have rowsEnough : (D:ℝ) ≤ 4*((rows ∩ eligible).card:ℝ) := by exact_mod_cast enough
  have rowsCap : (rows.card:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast rowCap
  have degreeNonneg : (0:ℝ) ≤ D := by positivity
  have fraction : (D:ℝ)/(10*((logScale D : Nat):ℝ)^A) = (D:ℝ)*(p:ℝ)/10 := by
    dsimp only [p]
    rw [activationProbability_real]
    have h : (0:ℝ) < ((logScale D : Nat):ℝ)^A := by positivity
    field_simp [h.ne']
  have factor : (1:ℝ)/2 ≤ 1-((2*K:Nat):ℝ)*(p:ℝ) := by
    change ((K:ℝ)+1)*(p:ℝ) ≤ 1/100 at activation
    push_cast
    nlinarith only [activation,nonneg]
  refine ⟨?_, ?_⟩
  · change (D:ℝ)/(10*((logScale D : Nat):ℝ)^A) ≤
      rowMean G missing block eligible rows p p0 p1
    rw [fraction]
    calc
      _ ≤ (((rows ∩ eligible).card:ℝ)*(p:ℝ))*(1/2) := by
        have multiplied := mul_le_mul_of_nonneg_right rowsEnough nonneg
        have positive := mul_nonneg degreeNonneg nonneg
        linarith only [multiplied,positive]
      _ ≤ ((rows ∩ eligible).card:ℝ)*(p:ℝ)*(1-((2*K:Nat):ℝ)*(p:ℝ)) :=
        mul_le_mul_of_nonneg_left factor (mul_nonneg (by positivity) nonneg)
      _ ≤ _ := rowMean_ge G missing block eligible rows K p p0 p1 (fun y _ => crowd y)
  · exact (rowMean_le G missing block eligible rows p p0 p1).trans
      ((mul_le_of_le_one_right (by positivity) realOne).trans rowsCap)

/-- The neutral row and head tests hold in all blocks at a single
inverse-polylogarithmic activation rate. -/
theorem eventually_neutral_block_choice_uniform (A C₀ : Nat) (long : 5 ≤ A) :
    ∃ D₀ : Nat, ∀ D ≥ D₀,
      ∀ {V : Type u} {C : Type v} {B : Type w}
        [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B]
        {G : Graph V} (old : EdgeColoring G C) (missing : V → C) (block : V → B) (eligible : Finset V)
        (data : B → BlockData V C), ∀ K ≤ C₀*(logScale D)^4,
      (∀ x, G.degree x ≤ D) →
      (∀ b, (data b).rows.card ≤ 2*D) →
      (∀ b, (data b).heads.card ≤ 2*D) →
      (∀ b, D ≤ 4*((data b).rows ∩ eligible).card) →
      (∀ y, (competitors G missing block eligible y).card ≤ 2*K) →
      (∀ b x, x ∈ (data b).rows → block x = b) →
      (∀ x, old.IsMissing x (missing x)) →
      (∀ b x, x ∈ (data b).rows → x ∈ eligible → missing x ∈ (data b).colors) →
      (∀ b c, c ∈ (data b).colors → ((data b).rows.filter (fun x => missing x = c)).card ≤ K) →
      ∃ bits : Bits V, ∀ b,
        let p := activationProbability D A
        let range := activationProbability_range D A
        let mean := rowMean G missing block eligible (data b).rows p range.1.le range.2
        let draws := keptRows G missing block eligible (data b).rows bits
        let left := (data b).rows.card-draws.card
        (D:ℝ)/(10*((logScale D : Nat):ℝ)^A) ≤ mean ∧
        |(draws.card:ℝ)-mean| < 0.01*mean ∧
        ∀ z ∈ (data b).heads,
          let head := headMatching G old (data b).rows (data b).colors z (data b).allowed
          (head.survivors (kept G missing block eligible) (selectedColor G missing block eligible (data b).rows)
            bits : ℝ) ≤ (left:ℝ)-0.9*mean := by
  obtain ⟨activationDegree,activationBound⟩ := eventually_neutral_activation A C₀ long
  obtain ⟨tailDegree,tailBound⟩ := eventually_neutral_tail A C₀
  refine ⟨max 100 (max activationDegree tailDegree), ?_⟩
  intro D large V C B _ _ _ _ _ G old missing block eligible data K count degree rowCap headCap enough crowd within absent available bounded
  have dHundred : 100 ≤ D := (le_max_left _ _).trans large
  have dPos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have middle : max activationDegree tailDegree ≤ D := (le_max_right _ _).trans large
  obtain ⟨small,fits⟩ := activationBound D ((le_max_left _ _).trans middle) K count
  let p := activationProbability D A
  have p0 : 0 ≤ p := (activationProbability_range D A).1.le
  have p1 : p ≤ 1 := (activationProbability_range D A).2
  have pNonneg : (0:ℝ) ≤ (p:ℝ) := by exact_mod_cast p0
  let mean (b : B) := rowMean G missing block eligible (data b).rows p p0 p1
  have window (b : B) : (D:ℝ)/(10*((logScale D : Nat):ℝ)^A) ≤ mean b ∧ mean b ≤ 2*(D:ℝ) :=
    neutral_mean_window missing block eligible D K A (data b).rows
      (rowCap b) (enough b) crowd small
  have positive (b : B) : 0 < mean b :=
    (div_pos dPos (by positivity)).trans_le (window b).1
  let rate := (1:Rat)/(D:Rat)^6
  have rateReal : (rate:ℝ) = 1/(D:ℝ)^6 := by
    dsimp only [rate]
    push_cast
    rfl
  have tails (b : B) :=
    tailBound D ((le_max_right _ _).trans middle) K (2*D) count le_rfl (mean b) (window b).1 (window b).2
  have smallOne : ((K:ℝ)+1)*(p:ℝ) ≤ 1 := small.trans (by norm_num)
  have smallColor : (K:ℝ)*(p:ℝ) ≤ 0.08 := by
    change ((K:ℝ)+1)*(p:ℝ) ≤ 1/100 at small
    nlinarith only [small,pNonneg]
  obtain ⟨bits,good⟩ := exists_neutral_with_head_slack old missing block eligible data D (2*D) (2*D) K
    p p0 p1 rate degree rowCap headCap crowd within absent available bounded smallOne smallColor positive
    (fun b => by rw [rateReal]; exact tails b)
    (neutral_dependency_small D K dHundred fits)
  exact ⟨bits,fun b => ⟨(window b).1,good b⟩⟩

theorem eventually_neutral_block_choice (A C₀ : Nat) (long : 5 ≤ A) :
    ∃ D₀ : Nat, ∀ D ≥ D₀, ∀ K ≤ C₀*(logScale D)^4,
      (∀ x, G.degree x ≤ D) →
      (∀ b, (data b).rows.card ≤ 2*D) →
      (∀ b, (data b).heads.card ≤ 2*D) →
      (∀ b, D ≤ 4*((data b).rows ∩ eligible).card) →
      (∀ y, (competitors G missing block eligible y).card ≤ 2*K) →
      (∀ b x, x ∈ (data b).rows → block x = b) →
      (∀ x, old.IsMissing x (missing x)) →
      (∀ b x, x ∈ (data b).rows → x ∈ eligible → missing x ∈ (data b).colors) →
      (∀ b c, c ∈ (data b).colors → ((data b).rows.filter (fun x => missing x = c)).card ≤ K) →
      ∃ bits : Bits V, ∀ b,
        let p := activationProbability D A
        let range := activationProbability_range D A
        let mean := rowMean G missing block eligible (data b).rows p range.1.le range.2
        let draws := keptRows G missing block eligible (data b).rows bits
        let left := (data b).rows.card-draws.card
        (D:ℝ)/(10*((logScale D : Nat):ℝ)^A) ≤ mean ∧
        |(draws.card:ℝ)-mean| < 0.01*mean ∧
        ∀ z ∈ (data b).heads,
          let head := headMatching G old (data b).rows (data b).colors z (data b).allowed
          (head.survivors (kept G missing block eligible) (selectedColor G missing block eligible (data b).rows)
            bits : ℝ) ≤ (left:ℝ)-0.9*mean := by
  obtain ⟨D₀, choice⟩ := eventually_neutral_block_choice_uniform.{u,v,w} A C₀ long
  exact ⟨D₀, fun D large => choice D large old missing block eligible data⟩

end
end WeakTotalColoring.NeutralSelection
