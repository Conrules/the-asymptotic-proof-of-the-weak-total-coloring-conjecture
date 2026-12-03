import WeakTotalColoringMathlib.NeutralExterior
import WeakTotalColoringMathlib.NeutralMatrixCoverage

namespace WeakTotalColoring.NeutralSelection

open GraphFinsets DenseAssignments CoordinateKempeMixing PointChoices Rainbow
open scoped Classical
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}

/-- The physical rows and matrices at the end of the moderate stage. -/
structure PreparedGeometry (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
    (earlier : Selection old) (blocks : B → Finset V) (owner : V → B)
    (data : B → BlockData V (Fin (D+1)))
    (K light rowLoss columnLoss exteriorLoss footprintLoss : Nat) : Prop where
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (blocks i) (blocks j)
  inside : ∀ b, (data b).rows ⊆ blocks b
  owned : ∀ b x, x ∈ (data b).rows → owner x = b
  fresh : ∀ b x, x ∈ (data b).rows → ¬ earlier.Domain x
  priorInside : ∀ b y, y ∈ blocks b → ∀ c ∈ (data b).colors, earlier.colors.color y ≠ some c
  rowsLower : ∀ b, D ≤ 3*(data b).rows.card
  rowsUpper : ∀ b, (data b).rows.card ≤ 2*D
  headsUpper : ∀ b, (data b).heads.card ≤ 2*D
  missingNeighbor : ∀ x, ((neighbors G x).filter (fun y => old.missingColor regular y =
    old.missingColor regular x)).card ≤ K
  missingBlock : ∀ b c, ((data b).rows.filter (fun x => old.missingColor regular x = c)).card ≤ K
  rowLoss_le : ∀ b x, x ∈ (data b).rows →
    ((data b).colors.filter (fun c => ¬ (data b).supported old x c)).card ≤ rowLoss
  columnLoss_le : ∀ b c, c ∈ (data b).colors →
    ((data b).rows.filter (fun x => ¬ (data b).supported old x c)).card ≤ columnLoss
  exteriorLoss_le : ∀ b x, x ∈ (data b).rows → (neighbors G x \ blocks b).card ≤ exteriorLoss
  light_margin : exteriorLoss < light
  missingFootprint_le : ∀ b c, lightMissingFootprint old regular (blocks b).toList light c ≤ footprintLoss

/-- Add the eligibility budget for removed colors, fixed vertices,
and prior exterior neighbors with the relevant missing colors. -/
structure Prepared (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D)
    (earlier : Selection old) (blocks : B → Finset V) (owner : V → B)
    (data : B → BlockData V (Fin (D+1))) (fixed : B → Finset V)
    (K light rowLoss columnLoss exteriorLoss footprintLoss : Nat) : Prop
    extends geometry : PreparedGeometry old regular earlier blocks owner data K light rowLoss columnLoss exteriorLoss footprintLoss where
  ineligible : ∀ b,
    4*((D+1-(data b).colors.card)*K +
      (fixed b).card + priorExteriorMissingScore (old.missingColor regular) earlier (blocks b)) ≤ (data b).rows.card

/-- A neutral assignment together with its actual post-deletion
matrices and the estimates needed for the next cut. -/
structure ResidualStage (earlier : Selection old) (blocks : B → Finset V)
    (data : B → BlockData V (Fin (D+1))) (A rowLoss columnLoss : Nat) where
  neutral : Selection old
  compatible : earlier.Compatibility neutral
  noHeads : ∀ x, neutral.head x = none
  after : B → BlockData V (Fin (D+1))
  rows : ∀ b, (after b).rows = (data b).rows.filter (fun x => ¬ neutral.Domain x)
  colors : ∀ b, (after b).colors = @Finset.filter (Fin (D+1))
    (fun c => ∀ x ∈ (data b).rows, neutral.colors.color x ≠ some c)
    (fun _ => Classical.propDecidable _) (data b).colors
  heads : ∀ b, (after b).heads = (data b).heads
  allowed : ∀ b x c, (after b).allowed x c ↔ (data b).allowed x c ∧ allowedBy neutral x c
  insideClear : ∀ b y, y ∈ blocks b → ∀ c ∈ (after b).colors,
    (earlier.merge neutral compatible).colors.color y ≠ some c
  mean : B → ℝ
  meanLower : ∀ b, (D : ℝ)*(activationProbability D A : ℝ)/10 ≤ mean b
  sizeLower : ∀ b, D ≤ 4*(after b).rows.card
  rowLoss_le : ∀ b x, x ∈ (after b).rows →
    ((after b).colors.filter (fun c => ¬ (after b).supported old x c)).card ≤ rowLoss
  columnLoss_le : ∀ b c, c ∈ (after b).colors →
    ((after b).rows.filter (fun x => ¬ (after b).supported old x c)).card ≤ columnLoss
  headSlack : ∀ b z, (Matrix.headMultiplicity (after b).shape ((after b).matrix old) z : ℝ) ≤
    ((after b).rows.card : ℝ)-0.9*mean b

namespace ResidualStage
variable {earlier : Selection old} {blocks : B → Finset V}
variable {data : B → BlockData V (Fin (D+1))} {A r c : Nat} (stage : ResidualStage earlier blocks data A r c)

theorem merge_hasArc (x y : V) :
    (earlier.merge stage.neutral stage.compatible).HasArc x y ↔ earlier.HasArc x y := by
  rw [Selection.merge_hasArc stage.compatible]
  simp [Selection.HasArc, stage.noHeads]

theorem after_rows_subset (b : B) : (stage.after b).rows ⊆ (data b).rows := by
  rw [stage.rows]
  exact Finset.filter_subset _ _

theorem after_colors_subset (b : B) : (stage.after b).colors ⊆ (data b).colors := by
  rw [stage.colors]
  exact @Finset.filter_subset (Fin (D+1))
    (fun c => ∀ x ∈ (data b).rows, stage.neutral.colors.color x ≠ some c)
    (fun _ => Classical.propDecidable _) (data b).colors

end ResidualStage

private theorem activation_small_for_remaining {D A : Nat} (D2 : 2 ≤ D) (A5 : 5 ≤ A) :
    (activationProbability D A : ℝ) ≤ 1/10 := by
  have l2 : (2 : ℝ) ≤ (logScale D : ℝ) := by
    have log : 1 ≤ Nat.log2 D := (Nat.le_log2 (by omega : D ≠ 0)).mpr D2
    exact_mod_cast Nat.succ_le_succ log
  have l1 : 1 ≤ (logScale D : ℝ) := by linarith only [l2]
  have base := pow_le_pow_left₀ (by norm_num) l2 5
  have monotone := pow_le_pow_right₀ l1 A5
  have ten : (10 : ℝ) ≤ (logScale D : ℝ)^A := (by norm_num : (10 : ℝ) ≤ 2^5).trans (base.trans monotone)
  rw [activationProbability_real]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) ten

private theorem filter_bound_congr {X : Type u} {s : Finset X} {p q : X → Prop} {k : Nat}
    {d₁ : DecidablePred p} {d₂ : DecidablePred q} (same : ∀ x, p x ↔ q x)
    (bound : (@Finset.filter X q d₂ s).card ≤ k) : (@Finset.filter X p d₁ s).card ≤ k := by
  have eq : @Finset.filter X p d₁ s = @Finset.filter X q d₂ s := by
    ext x
    exact (@Finset.mem_filter X p d₁ s x).trans
      ((and_congr_right (fun _ => same x)).trans (@Finset.mem_filter X q d₂ s x).symm)
  rw [eq]
  exact bound

/-- All blocks make one compatible neutral selection. The threshold
depends on the activation exponent and the logarithmic crowd bound. -/
theorem eventually_residual_stage (A C₀ : Nat) (long : 5 ≤ A) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ {V : Type u} {B : Type w}
      [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype B]
      {G : Graph V} (old : EdgeColoring G (Fin (D+1))) (regular : G.Regular D) (earlier : Selection old)
      (blocks : B → Finset V) (owner : V → B) (data : B → BlockData V (Fin (D+1))) (fixed : B → Finset V)
      (K light rowLoss columnLoss exteriorLoss footprintLoss : Nat),
      K ≤ C₀*(logScale D)^4 →
      Prepared old regular earlier blocks owner data fixed K light rowLoss columnLoss exteriorLoss footprintLoss →
      Nonempty (ResidualStage earlier blocks data A (rowLoss+exteriorLoss) (columnLoss+footprintLoss)) := by
  obtain ⟨cutoff, choose⟩ := eventually_neutral_block_choice_uniform.{u,0,w} A C₀ long
  refine ⟨max cutoff 2, (by decide : 0 < 2).trans_le (Nat.le_max_right _ _), ?_⟩
  intro D large V B _ _ _ _ G old regular earlier blocks owner data fixed K light rowLoss columnLoss
    exteriorLoss footprintLoss Kbound prep
  let missing := old.missingColor regular
  let eligible := eligibleRows missing owner data fixed earlier
  have absent : ∀ x, old.IsMissing x (missing x) := old.missingColor_isMissing regular
  have ownRow (x : V) (hx : x ∈ eligible) : x ∈ (data (owner x)).rows :=
    ((mem_eligibleRows missing owner data fixed earlier).mp hx).1
  have ownBlock (x : V) (hx : x ∈ eligible) : x ∈ blocks (owner x) := prep.inside _ (ownRow x hx)
  have available (b : B) (x : V) (hr : x ∈ (data b).rows) (he : x ∈ eligible) :
      missing x ∈ (data b).colors := eligibleRows_available missing owner data fixed earlier b x (prep.owned b) hr he
  have blockBound (b : B) (c : Fin (D+1)) (test : DecidablePred (fun x => missing x = c)) :
      (@Finset.filter V _ test (data b).rows).card ≤ K :=
    filter_bound_congr (fun _ => Iff.rfl) (prep.missingBlock b c)
  have neighborBound (x : V) (test : DecidablePred (fun y => missing y = missing x)) :
      (@Finset.filter V _ test (neighbors G x)).card ≤ K :=
    filter_bound_congr (fun _ => Iff.rfl) (prep.missingNeighbor x)
  have enough (b : B) : D ≤ 4*((data b).rows ∩ eligible).card := by
    have elig := eligibleRows_card_loss_of_card missing owner data fixed earlier (blocks b) b K
      (prep.inside b) (prep.owned b) (prep.priorInside b) (fun c => blockBound b c _)
    rw [Fintype.card_fin] at elig
    change (data b).rows.card ≤ ((data b).rows ∩ eligible).card + (D+1-(data b).colors.card)*K +
      (fixed b).card + priorExteriorMissingScore missing earlier (blocks b) at elig
    have loss := prep.ineligible b
    change 4*((D+1-(data b).colors.card)*K + (fixed b).card +
      priorExteriorMissingScore missing earlier (blocks b)) ≤ (data b).rows.card at loss
    have room := prep.rowsLower b
    omega
  have crowd := eligibleRows_competitors_le missing owner data fixed earlier K
    (fun x => neighborBound x _) (fun b c => blockBound b c _)
  obtain ⟨bits, tests⟩ := choose D ((Nat.le_max_left _ _).trans large) old missing owner eligible data K Kbound
    (fun x => (regular x).le) prep.rowsUpper prep.headsUpper enough crowd prep.owned absent available
    (fun b c _ => blockBound b c _)
  let neutral := pointSelection old missing owner eligible absent bits
  have compatibility : earlier.Compatibility neutral :=
    pointSelection_compatible old missing owner eligible earlier absent bits
      (fun x he => prep.fresh _ x (ownRow x he))
      (fun _ he => ((mem_eligibleRows missing owner data fixed earlier).mp he).2.2.2)
  let after (b : B) := residualBlock G missing owner eligible (data b) bits b (prep.owned b) (available b)
    (allowedBy neutral)
  have leftRows (b : B) (x : V) :
      x ∈ (after b).rows ↔ x ∈ (data b).rows ∧ ¬ neutral.Domain x := by
    change x ∈ (data b).rows \ keptRows G missing owner eligible (data b).rows bits ↔ _
    rw [Finset.mem_sdiff, pointSelection_domain old missing owner eligible absent bits]
    simp only [keptRows, Finset.mem_filter]
    tauto
  have leftColumns (b : B) (c : Fin (D+1)) :
      c ∈ (after b).colors ↔ c ∈ (data b).colors ∧
        ∀ x ∈ (data b).rows, neutral.colors.color x ≠ some c := by
    change c ∈ (data b).colors \ keptColors G missing owner eligible (data b).rows bits ↔ _
    rw [Finset.mem_sdiff, mem_keptColors]
    have label (x : V) : neutral.colors.color x = some c ↔
        kept G missing owner eligible x bits = true ∧ missing x = c :=
      pointSelection_color_iff old missing owner eligible absent bits x c
    simp only [keptRows, Finset.mem_filter]
    push Not
    constructor
    · rintro ⟨listed, left⟩
      refine ⟨listed, fun x row atColor => ?_⟩
      obtain ⟨kept, same⟩ := (label x).mp atColor
      exact left x ⟨row,kept⟩ same
    · rintro ⟨listed, left⟩
      exact ⟨listed, fun x ⟨row,kept⟩ same => left x row ((label x).mpr ⟨kept,same⟩)⟩
  have neutralInside (b : B) (y : V) (hy : y ∈ blocks b) (c : Fin (D+1)) (hc : c ∈ (after b).colors) :
      neutral.colors.color y ≠ some c := by
    intro label
    have chosen := (pointSelection_color_iff old missing owner eligible absent bits y c).mp label
    have avail := ((kept_eq_true G missing owner eligible).mp chosen.1).1
    have belongs : owner y = b := by
      by_contra different
      exact Finset.disjoint_left.mp (prep.disjoint different) (ownBlock y avail) hy
    exact (leftColumns b c).mp hc |>.2 y (belongs ▸ ownRow y avail) label
  have mergedClear (b : B) (y : V) (hy : y ∈ blocks b) (c : Fin (D+1)) (hc : c ∈ (after b).colors) :
      (earlier.merge neutral compatibility).colors.color y ≠ some c := by
    have oldClear := prep.priorInside b y hy c ((leftColumns b c).mp hc).1
    have newClear := neutralInside b y hy c hc
    change (earlier.colors.color y).or (neutral.colors.color y) ≠ some c
    cases e : earlier.colors.color y with
    | none => simpa only [Option.none_or] using newClear
    | some label =>
      exact fun h => oldClear (e.trans h)
  let p := activationProbability D A
  let range := activationProbability_range D A
  let mean (b : B) := rowMean G missing owner eligible (data b).rows p range.1.le range.2
  have pSmall : (p : ℝ) ≤ 1/10 := activation_small_for_remaining ((Nat.le_max_right _ _).trans large) long
  have sparseMean (b : B) : mean b ≤ ((data b).rows.card : ℝ)/10 := calc
    _ ≤ ((data b).rows.card : ℝ)*(p : ℝ) := rowMean_le G missing owner eligible (data b).rows p range.1.le range.2
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left pSmall (Nat.cast_nonneg (α := ℝ) (data b).rows.card)
      linarith only [h]
  have leftCount (b : B) : ((after b).rows.card : ℝ) +
      ((keptRows G missing owner eligible (data b).rows bits).card : ℝ) = ((data b).rows.card : ℝ) := by
    have part := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (data b).rows :
      keptRows G missing owner eligible (data b).rows bits ⊆ (data b).rows)
    exact_mod_cast part
  have enoughRows (b : B) : ((data b).rows.card : ℝ)*(3/4) ≤ ((after b).rows.card : ℝ) := by
    have rowsPos : (0 : ℝ) ≤ ((data b).rows.card : ℝ) := Nat.cast_nonneg _
    have count := (abs_lt.mp (tests b).2.1).2
    change ((keptRows G missing owner eligible (data b).rows bits).card : ℝ) - mean b < 0.01*mean b at count
    linarith only [leftCount b, sparseMean b, count, rowsPos]
  have remainingLight (x : V) (hx : x ∈ eligible) :
      (neighbors G x \ blocks (owner x)).card < light :=
    (prep.exteriorLoss_le _ x (ownRow x hx)).trans_lt prep.light_margin
  refine ⟨{
    neutral := neutral
    compatible := compatibility
    noHeads := fun _ => rfl
    after := after
    rows := fun b => Finset.ext fun x => (leftRows b x).trans
      (@Finset.mem_filter V (fun x => ¬ neutral.Domain x) _ (data b).rows x).symm
    colors := fun b => Finset.ext fun c => (leftColumns b c).trans
      (@Finset.mem_filter (Fin (D+1))
        (fun c => ∀ x ∈ (data b).rows, neutral.colors.color x ≠ some c)
        (fun _ => Classical.propDecidable _) (data b).colors c).symm
    heads := fun _ => rfl
    allowed := fun _ _ _ => Iff.rfl
    insideClear := mergedClear
    mean := mean
    meanLower := fun b => ?_
    sizeLower := fun b => ?_
    rowLoss_le := fun b x hx => ?_
    columnLoss_le := fun b c hc => ?_
    headSlack := fun b z => ?_ }⟩
  · have lower := (tests b).1
    rw [activationProbability_real]
    convert lower using 1
    ring
  · have before : (D : ℝ) ≤ 3*((data b).rows.card : ℝ) := by exact_mod_cast prep.rowsLower b
    have now : (D : ℝ) ≤ 4*((after b).rows.card : ℝ) := by linarith only [before, enoughRows b]
    exact_mod_cast now
  · have loss := neutral_forbidden_row_le neutral (blocks b) (after b).colors x (neutralInside b)
    have bound := residual_row_coverage old missing owner eligible (data b) bits b (prep.owned b) (available b)
      (allowedBy neutral) ⟨x,hx⟩ (prep.rowLoss_le b x ((leftRows b x).mp hx).1)
      (loss.trans (prep.exteriorLoss_le b x ((leftRows b x).mp hx).1))
    change (after b).shape.colors.length ≤ Matrix.rowDegree (after b).shape ((after b).matrix old) ⟨x,hx⟩ + _ at bound
    rw [← (after b).matrix_row_loss old ⟨x,hx⟩] at bound
    exact Nat.le_of_add_le_add_left bound
  · have footprint := neutral_exterior_footprint_le old regular owner eligible bits (blocks b) light c
      (light_for_exterior_blocks blocks owner eligible light prep.disjoint ownBlock remainingLight b)
    have loss := neutral_forbidden_column_le neutral (blocks b) (after b).rows c
      (fun x hx => prep.inside b ((leftRows b x).mp hx).1) (fun y hy => neutralInside b y hy c hc)
    have bound := residual_column_coverage old missing owner eligible (data b) bits b (prep.owned b) (available b)
      (allowedBy neutral) ⟨c,hc⟩ (prep.columnLoss_le b c ((leftColumns b c).mp hc).1)
      (loss.trans (footprint.trans (prep.missingFootprint_le b c)))
    change (after b).shape.rows.length ≤ Matrix.columnDegree (after b).shape ((after b).matrix old) ⟨c,hc⟩ + _ at bound
    rw [← (after b).matrix_column_loss old ⟨c,hc⟩] at bound
    exact Nat.le_of_add_le_add_left bound
  · have nonneg : 0 ≤ ((after b).rows.card : ℝ)-0.9*mean b := by
      have rowsPos : (0 : ℝ) ≤ ((data b).rows.card : ℝ) := Nat.cast_nonneg _
      linarith only [enoughRows b, sparseMean b, rowsPos]
    apply residual_matrix_head_slack old missing owner eligible (data b) bits b (prep.owned b) (available b)
      (allowedBy neutral) (mean b) nonneg _ z
    intro y hy
    have check := (tests b).2.2 y hy
    have ct := remainingRows_card G missing owner eligible (data b) bits
    change (after b).rows.card = _ at ct
    rwa [ct]

end
end WeakTotalColoring.NeutralSelection
