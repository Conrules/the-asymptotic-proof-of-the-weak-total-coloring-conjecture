import WeakTotalColoringMathlib.Theorem18SparsePrefixGeometry

namespace WeakTotalColoring

open FiniteProbability PointChoices VirtualColoring NarrowCells SparseStartup OptionTable GraphFinsets ColorCut DenseAssignments
open scoped Classical BigOperators
noncomputable section

variable {n D scale : Nat} {G : Graph (Fin n)}
    (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1)))
    (regular : G.Regular D) (prepared : NarrowPartition partition old regular) (bits : Fin n → Bool) (J : Nat)

abbrev NarrowPartition.layout : NarrowCells.Layout partition.Index (Fin n) (Fin (D+1)) :=
  narrowFor (old := old) partition.blocks prepared.pairs (denseNarrowWidth D scale)
    (fun ⦃_ _⦄ different => partition.blocks_disjoint different)

@[simp] theorem NarrowPartition.layout_block (b : partition.Index) :
    (prepared.layout partition old regular).block b = partition.blocks b := rfl

def prefixMissingCap (D : Nat) : Nat := cutMissingCap 12000016 D

def prefixNarrowDegreeCap (D scale : Nat) : Nat :=
  denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400) +
    (dyadicDegreeRoot D scale)^(scale-200)

def prefixNarrowOptionCap (D scale : Nat) : Nat :=
  4*denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400)*denseNarrowWidth D scale

def prefixNarrowColorCap (D scale : Nat) : Nat :=
  4*denseBoundaryConstant scale*(dyadicDegreeRoot D scale)^(scale-400)

def prefixEarlyScoreBudget (D scale : Nat) : Nat := (dyadicDegreeRoot D scale)^(scale-3)

def prefixLight (b : partition.Index) (x : Fin n) : Prop :=
  exteriorWeight G (partition.blocks b) x ≤ denseHeavyThreshold D scale

local notation "R" => denseSparseRestrictions partition old J
local notation "L" => prepared.layout partition old regular
local notation "missing" => old.missingColor regular
local notation "absent" => old.missingColor_isMissing regular
local notation "d" => (D/4 : Nat)
local notation "K" => prefixNarrowDegreeCap D scale
local notation "Kmiss" => prefixMissingCap D
local notation "Amax" => prefixNarrowOptionCap D scale
local notation "Cmax" => prefixNarrowColorCap D scale

/-- Inputs to one joint sparse, narrow, and footprint experiment.
The probability conditions refer to the exact startup events. -/
structure SparsePrefixStartupPlan (M P slackPower : Nat) where
  owner : Fin n → Option partition.Index
  quota : Fin n → Nat
  margin : Fin n → Nat
  slack : ℚ
  blockCap : Nat
  augmentedDegreeCap : Nat
  mass : ℚ
  trials : (x : Fin n) → FiniteProbability (StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x)
  ownerSparse : ∀ x ∈ partition.sparse, owner x = none
  quotaLower : ∀ x ∈ partition.sparse, D ≤ 10*quota x
  slackLower : 1/(dyadicDegreeRoot D scale : ℚ)^slackPower ≤ slack
  slackUpper : slack ≤ 1
  augmentedDegree : ∀ x, ((R).augmented G).degree x ≤ augmentedDegreeCap
  blockSize : ∀ b, ((L).block b).card ≤ blockCap
  scoreMargin : ∀ x ∈ partition.sparse,
    16*Real.exp 1*(2/(d:ℝ))*(Cmax:ℝ)*((∑ b, (L).degreeInto (G := G) b x : ℕ):ℝ) +
      8*((Layout.scoreWitnessSize (Amax*(4*D)):ℝ)+1) ≤ (margin x : ℝ)
  rawLossTail : ∀ b, 0 < (L).need b → ∀ kind,
    (independentTrials trials).mass
      (fun ω => rawLossBad old bits L partition.sparse missing kind b (fun x => (ω x).1)) ≤ mass
  initialTail : ∀ t : InitialTest n D,
    (independentTrials trials).mass (initialBad old R missing bits absent owner quota margin slack t) ≤ mass
  footprintTail : ∀ b score, (independentTrials trials).mass (fun ω =>
      footprintBad old bits partition.sparse ((L).block b) (prefixLight partition b) missing score
        (prefixEarlyScoreBudget D scale : ℝ) (fun x => (ω x).1)) ≤ mass
  localBudget : 4*mass*((max (blockCap*D) ((augmentedDegreeCap+1)^5)*
    (3*D+((augmentedDegreeCap+1)^5)*(D+3)+D*(D+3)) : ℕ) + 1 : ℚ) ≤ 1

variable {M P slackPower : Nat}
    (plan : SparsePrefixStartupPlan partition old regular prepared bits J M P slackPower)

abbrev SparsePrefixStartupPlan.Prepared :=
  SparseStartup.PreparedStartup old R missing bits absent plan.owner plan.quota plan.slack L
    (M := M) (P := P) d K Kmiss Amax Cmax

theorem SparsePrefixStartupPlan.exists_prepared (D0 : 0 < D) :
    ∃ startup : plan.Prepared partition old regular prepared bits J,
      ∀ b score, sparseSelectionScore (startupSelection old R missing bits startup.ω absent)
        ((L).block b) (prefixLight partition b) missing score ≤ prefixEarlyScoreBudget D scale := by
  have pos (x : Fin n) (hx : x ∈ partition.sparse) : 0 < plan.quota x := by
    have := plan.quotaLower x hx
    omega
  obtain ⟨startup,scores⟩ := exists_startup_with_footprints old R missing bits absent plan.owner plan.quota
    plan.slack L plan.trials plan.ownerSparse plan.margin (fun _ => denseNarrowWidth D scale) d K Kmiss Amax Cmax
    plan.blockCap plan.augmentedDegreeCap plan.mass prepared.geometry plan.augmentedDegree plan.blockSize pos
    plan.scoreMargin (prefixLight partition) (fun _ _ => (prefixEarlyScoreBudget D scale : ℝ)) plan.rawLossTail
    plan.initialTail plan.footprintTail plan.localBudget
  exact ⟨startup,fun b score => by exact_mod_cast (scores b score).le⟩

end

end WeakTotalColoring
