import WeakTotalColoringMathlib.DenseCompletion
import WeakTotalColoringMathlib.DenseCutInput
import WeakTotalColoringMathlib.RainbowBlockCatalogue
import WeakTotalColoringMathlib.RainbowPrunedFamily
import WeakTotalColoringMathlib.EntropySpreadScales
import WeakTotalColoringMathlib.DyadicDegreeScale

namespace WeakTotalColoring.DenseAssignments

open PointChoices NeutralSelection Rainbow Rainbow.BlockReplay Rainbow.CutSampling Rainbow.PaletteSampling GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u w
variable {V : Type u} {B : Type w} [DecidableEq V] {G : Graph V}
variable {D : Nat}

/-- All matrices and fixed choices at the start of the final dense
stage. The degree and footprint bounds concern those actual choices. -/
structure ResidualBlocks (old : EdgeColoring G (Fin (D+1))) (B : Type w) (A J W L M : Nat) where
  points : B → Finset V
  owner : V → B
  data : B → BlockData V (Fin (D+1))
  fixed : B → V → Option Bool
  mean : B → ℝ
  loss : B → Nat
  earlier : Selection old
  sparseBit : V → Bool
  apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (points b) (points d)
  owner_eq : ∀ b x, x ∈ points b → owner x = b
  rowsInside : ∀ b, (data b).rows ⊆ points b
  headsInside : ∀ b, (data b).heads ⊆ points b
  covered : ∀ x, earlier.Domain x ∨ ∃ b, x ∈ (data b).rows
  newRows : ∀ b x, x ∈ (data b).rows → ¬earlier.Domain x
  clearHeads : ∀ b z, z ∈ (data b).heads → ∀ x, ¬earlier.HasArc x z
  neighborColors : ∀ b r c z, ((data b).matrix old).Cell r c z →
    ∀ x, G.Adj x r.val → earlier.colors.color x ≠ some c.val
  sparseCrossing : ∀ x z, earlier.HasArc x z → (∀ b, x ∉ points b) → sparseBit x ≠ sparseBit z
  densePins : ∀ x z, earlier.HasArc x z → ∀ b, x ∈ points b →
    z ∈ points b ∧ ∃ a c, fixed b x = some a ∧ fixed b z = some c ∧ a ≠ c
  rowCount : ∀ b, D ≤ 4*(data b).rows.card
  colorCount : ∀ b, (data b).colors.card ≤ D+1
  headCount : ∀ b, (data b).heads.card ≤ 2*D
  meanLower : ∀ b, (D:ℝ)*(activationProbability D A:ℝ)/10 ≤ mean b
  rowLoss : ∀ b (x : (data b).Row), ((data b).colors.filter (fun c => ¬ (data b).supported old x c)).card ≤ loss b
  columnLoss : ∀ b (c : (data b).Column), ((data b).rows.filter (fun x => ¬ (data b).supported old x c)).card ≤ loss b
  headSlack : ∀ b z, (Matrix.headMultiplicity (data b).shape ((data b).matrix old) z:ℝ) ≤
    ((data b).rows.card:ℝ)-0.9*mean b
  lossSmall : ∀ b, (loss b:ℝ) ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000
  pinSmall : ∀ b, (G.vertices.countP (fun x => (fixed b x).isSome):ℝ) ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000
  exteriorSmall : ((max W L:Nat):ℝ) ≤ (matchingTolerance D A J:ℝ)*(D:ℝ)/1000
  exteriorRows : ∀ b x, x ∈ (data b).rows → (neighbors G x \ points b).card ≤ W
  boundary : ∀ b, (∑ x ∈ G.vertices.toFinset, exteriorWeight G (points b) x) ≤ M

/-- Complete the graph from the post-neutral matrices. The matching
families and the final entropy step are both supplied by proved
finite results. -/
theorem eventually_totalColorable_of_residual_blocks (A J : Nat)
    (Apos : 1 ≤ A) (deep : 2 ≤ J) (errors : degreeErrorExponent A ≤ A*J) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {V : Type u} {B : Type w} [DecidableEq V] [Fintype V] [Fintype B]
      {G : Graph V} (old : EdgeColoring G (Fin (D+1))) {W L M Q R replayDepth : Nat},
      ResidualBlocks old B A J W L M →
      (∀ x, G.degree x ≤ D) →
      100*Q ≤ D → Q ≤ familyCount A D →
      0 < W → 1 ≤ R → 8*R < Q →
      2*W ≤ L/(W.log2+1) → 12*M ≤ R*(L/(W.log2+1)) →
      replayDepth*(2*W) ≤ L/(W.log2+1) → (D+1)*D*(D+1) ≤ 2^(replayDepth+1) →
      TotalColorable G (D+3) := by
  obtain ⟨cutDegree,cutStage⟩ := BlockData.eventually_cut_input.{u,0} A J 1 Apos deep
  obtain ⟨matchingDegree,matchingPos,matchingStage⟩ := eventually_pruned_assignment_supply.{u,0} A J errors
  refine ⟨max cutDegree matchingDegree,matchingPos.trans_le (le_max_right _ _),?_⟩
  intro D large V B _ _ _ G old W L M Q R replayDepth sys degree fits families W0 R0 budget margin supply low records
  by_cases nonempty : Nonempty B
  · letI := nonempty
    have chooseCut (b : B) := cutStage D ((le_max_left _ _).trans large) old (sys.data b)
      (sys.fixed b) (sys.loss b) W L Q (sys.mean b) (sys.rowCount b) (sys.colorCount b) (sys.headCount b)
      (sys.meanLower b) (sys.rowLoss b) (sys.columnLoss b) (sys.headSlack b) (sys.lossSmall b) (sys.pinSmall b)
      sys.exteriorSmall fits
    let bit (b : B) := (chooseCut b).choose
    have preserves (b : B) (x : V) (v : Bool) : sys.fixed b x = some v → bit b x = v :=
      (chooseCut b).choose_spec.1 x v
    let cut : ∀ b, CutInput old (sys.data b) (bit b) 1 Q W L :=
      fun b => (chooseCut b).choose_spec.2.choose
    have supplies (b : B) : PrunedAssignmentSupply (old := old) (sys.data b) (bit b) Q W L := by
      have c := (chooseCut b).choose_spec.2.choose_spec
      exact matchingStage D ((le_max_right _ _).trans large) (cut b) c.1 c.2.1 c.2.2.1 c.2.2.2 families
    have owners (b : B) (x : V) (hx : x ∈ (sys.data b).rows) : sys.owner x = b :=
      sys.owner_eq b x (sys.rowsInside b hx)
    have localSlots (b : B) :
        (∑ key : (B×Fin (D+1)) × EntropyReplay.DyadicBin W,
          (EntropyReplay.freshMarks Prod.fst
            (EntropyReplay.marksInBin (marks G sys.points (fun d => (sys.data d).rows))
              (markWeight G sys.points (fun d => (sys.data d).rows))) b key).card) ≤ (D+1)*D*(D+1) := by
      have cardinal := blockCatalogue_local_bound (C := Fin (D+1)) G sys.points (fun d => (sys.data d).rows)
        W D b degree sys.apart
      have size : (sys.data b).rows.card ≤ D+1 := by
        rw [← (sys.data b).balanced]
        exact sys.colorCount b
      exact (by simpa only [Fintype.card_fin] using cardinal : _ ≤ ((sys.data b).rows.card*D*(D+1))).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size))
    obtain ⟨residual,compatible,domain,arcs⟩ :=
      exists_compatible_rainbow_selection_of_supply sys.data bit sys.points sys.owner supplies
        (fun b => (cut b).rows_nonempty) W0 R0 budget margin supply low records owners
        sys.rowsInside sys.headsInside sys.apart sys.exteriorRows sys.boundary localSlots
        sys.earlier sys.newRows sys.clearHeads sys.neighborColors
    apply totalColorable_of_completed_dense_blocks sys.points sys.owner bit sys.data sys.rowsInside sys.headsInside
      sys.owner_eq sys.earlier residual compatible domain arcs sys.covered sys.sparseBit sys.sparseCrossing
    intro x z arc b inside
    obtain ⟨inBlock,a,c,first,second,cross⟩ := sys.densePins x z arc b inside
    refine ⟨inBlock,?_⟩
    rw [preserves b x a first,preserves b z c second]
    exact cross
  · have all (x : V) : sys.earlier.Domain x := (sys.covered x).elim id (fun ⟨b,_⟩ => False.elim (nonempty ⟨b⟩))
    exact sys.earlier.colorable_of_cover_and_cut all sys.sparseBit
      (fun x z h => sys.sparseCrossing x z h (fun b => False.elim (nonempty ⟨b⟩)))

/-- Polynomial footprint and boundary bounds on the common dyadic
scale give the needed replay budget for the final block choice. -/
theorem eventually_totalColorable_of_scaled_residual_blocks (A J scale w m ell q Cw Cm : Nat)
    (Apos : 1 ≤ A) (deep : 2 ≤ J) (errors : degreeErrorExponent A ≤ A*J)
    (scoreGap : w+3 ≤ ell) (recordGap : m+3 ≤ ell+q) (qPos : 1 ≤ q) (qSmall : q < scale) :
    ∃ cutoff : Nat, 0 < cutoff ∧ ∀ D ≥ cutoff,
      ∀ {V : Type u} {B : Type w} [DecidableEq V] [Fintype V] [Fintype B]
      {G : Graph V} (old : EdgeColoring G (Fin (D+1))) {W L M : Nat},
      ResidualBlocks old B A J W L M →
      (∀ x, G.degree x ≤ D) →
      0 < W → W ≤ Cw*(dyadicDegreeRoot D scale)^w →
      M ≤ Cm*(dyadicDegreeRoot D scale)^m → (dyadicDegreeRoot D scale)^ell ≤ L →
      TotalColorable G (D+3) := by
  let catalogueConstant : Nat := (2^scale)^3
  obtain ⟨degree,degreePos,finish⟩ := eventually_totalColorable_of_residual_blocks.{u,w} A J Apos deep errors
  obtain ⟨r₀,entropy⟩ := EntropyReplay.eventually_entropy_spread_parameters w m ell q (3*scale)
    Cw Cm catalogueConstant scoreGap recordGap qPos
  have scalePos : 0 < scale := by omega
  obtain ⟨rootDegree,_,roots⟩ := eventually_dyadicDegreeRoot_ge scale (max 100 r₀) scalePos
  obtain ⟨familyDegree,_,many⟩ := eventually_familyCount_ge_dyadicPower A scale q 1 qSmall
  refine ⟨max degree (max rootDegree familyDegree),degreePos.trans_le (le_max_left _ _),?_⟩
  intro D large V B _ _ _ G old W L M sys degreeBound W0 Wcap MCap Lfloor
  have later : max rootDegree familyDegree ≤ D := (le_max_right _ _).trans large
  let r := dyadicDegreeRoot D scale
  have root : max 100 r₀ ≤ r := roots D ((le_max_left _ _).trans later)
  have rootPos : 0 < r := dyadicDegreeRoot_pos D scale
  let Q := r^q
  have Dpos := degreePos.trans_le ((le_max_left _ _).trans large)
  have sizes := dyadicDegreeRoot_power_bounds Dpos scalePos
  have fits : 100*Q ≤ D :=
    (scaled_dyadic_power_le rootPos ((le_max_left _ _).trans root) qSmall).trans sizes.1
  have available : Q ≤ familyCount A D := by
    have bound := many D ((le_max_right _ _).trans later)
    simpa only [one_mul] using bound
  let slots := (D+1)*D*(D+1)
  have scaleUpper : D+1 ≤ 2^scale*r^scale := sizes.2
  have localCap : slots ≤ catalogueConstant*r^(3*scale) := by
    calc
      _ ≤ (2^scale*r^scale)*(2^scale*r^scale)*(2^scale*r^scale) := Nat.mul_le_mul
        (Nat.mul_le_mul scaleUpper ((Nat.le_succ _).trans scaleUpper)) scaleUpper
      _ = _ := by
        dsimp [catalogueConstant]
        rw [Nat.mul_comm 3 scale,pow_mul]
        ring
  obtain ⟨R,depth,R0,budget,margin,supply,low,records⟩ :=
    entropy r ((le_max_right _ _).trans root) W L M slots Q W0 Wcap MCap Lfloor localCap le_rfl
  exact finish D ((le_max_left _ _).trans large) old sys degreeBound fits available W0 R0 budget
    margin supply low records

end
end WeakTotalColoring.DenseAssignments
