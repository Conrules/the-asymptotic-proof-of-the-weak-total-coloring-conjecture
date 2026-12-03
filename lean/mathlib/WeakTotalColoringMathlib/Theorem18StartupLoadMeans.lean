import WeakTotalColoringMathlib.Theorem18StartupLoadProof
import WeakTotalColoringMathlib.SparseStartupMeans
import WeakTotalColoringMathlib.SparseStartupDiscard

namespace WeakTotalColoring

open DenseAssignments SparseStartup GraphFinsets VirtualColoring FiniteProbability NarrowCells
open scoped Classical BigOperators
noncomputable section

variable {n D scale M P : Nat} {G : Graph (Fin n)}
variable (partition : DenseDecomposition G D scale 400) (old : EdgeColoring G (Fin (D+1)))
variable (regular : G.Regular D) (J : Nat) (bits : Fin n → Bool)
variable (live : ∀ x, 0<(crossingHeads G bits x).length) (mPos : 0<M) (pPos : 0<P)

def PrefixLoadJointBounds : Prop :=
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let Q := (independentTrials (prefixStartupTrials partition old regular J bits live mPos pPos
    (prefixExtraTrials D scale))).toReal
  let F := prefixFailureLimit
  let p (x : Fin n) := prefixAuxiliaryOccupancy (D := D) G x
  let τ : ℝ := prefixNeutralTarget D scale
  let η := prefixJointError D scale
  ∀ x ∈ partition.sparse, ∀ c y, old.HeadCell x c y →
    (Q.mass (fun ω => sourceFailed old bits x ω ∧ colorQuiet old bits x c ω)≤F*p x+η/2) ∧
    (Q.mass (fun ω => sourceFailed old bits x ω ∧ headEmpty old bits y ω)≤F^2+η/2) ∧
    (R.heavyBlocks x=∅ →
      τ*p x-η/2≤Q.mass (fun ω => neutralUsed old R missing bits x ω ∧ colorQuiet old bits x c ω) ∧
      τ*F-η/2≤Q.mass (fun ω => neutralUsed old R missing bits x ω ∧ headEmpty old bits y ω))

theorem prefix_extraTrial_mass (x : Fin n) (c : Fin (D+1)) :
    (((independentTrials (prefixStartupTrials partition old regular J bits live mPos pPos
      (prefixExtraTrials D scale))).toReal).mass (fun ω => (ω x).2.2 c=true))=(prefixExtraRate D scale:ℝ) := by
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let target := prefixNeutralTarget D scale
  let target0 : 0≤target := by unfold target prefixNeutralTarget; positivity
  let p := thinningProbability old R missing bits live mPos pPos target
  let p0 := thinningProbability_nonneg old R missing bits live mPos pPos target0
  let p1 := thinningProbability_le_one old R missing bits live mPos pPos target
  let A := narrowTrials bits live mPos p p0 p1
  let C (i : Fin n) := (uniformFin P pPos).product (prefixExtraTrials D scale i)
  let Q := independentTrials (fun i => (A i).product (C i))
  change Q.toReal.mass _ = _
  have coin := mass_coordinate (fun i => (A i).product (C i)) x (fun w => w.2.2 c)
  rw [mass_product] at coin
  change Q.mass (fun ω => (ω x).2.2 c)=(A x).expectation (fun _ => (C x).mass (fun w => w.2 c)) at coin
  have coinRight : (C x).mass (fun w => w.2 c) = prefixExtraRate D scale := by
    unfold C
    rw [mass_product]
    exact (expectation_const _ _).trans (extraOptionTrials_mass _ _ _ x c)
  rw [expectation_const,coinRight] at coin
  have real := congrArg (fun q : Rat => (q:ℝ)) coin
  rw [mass_toReal]
  exact real

set_option maxRecDepth 1600 in
set_option maxHeartbeats 750000 in
theorem prefix_load_charge_means (geo : PrefixStartupGeometry partition old J) (Dpos : 0<D)
    (palette : ∀ x, 1/((crossingHeads G bits x).length:ℝ)≤4/(D:ℝ))
    (joint : PrefixLoadJointBounds partition old regular J bits live mPos pPos) :
    PrefixLoadChargeMeans partition old regular J bits live mPos pPos := by
  let R := denseSparseRestrictions partition old J
  let missing := old.missingColor regular
  let extra := prefixExtraTrials (n := n) D scale
  let trials := prefixStartupTrials partition old regular J bits live mPos pPos extra
  let Q := (independentTrials trials).toReal
  let F := prefixFailureLimit
  let p (x : Fin n) := prefixAuxiliaryOccupancy (D := D) G x
  let τ : ℝ := prefixNeutralTarget D scale
  let e := prefixDropBudget D scale
  let η := prefixJointError D scale
  let q : ℝ := prefixExtraRate D scale
  change ∀ x ∈ partition.sparse, ∀ c y, old.HeadCell x c y → _
  intro x sparse c y cell
  obtain ⟨jointHN,jointHE,neutral⟩ := joint x sparse c y cell
  change if R.heavyBlocks x=∅ then _ else _
  by_cases nonheavy : R.heavyBlocks x=∅
  · rw [if_pos nonheavy]
    obtain ⟨nq,ne⟩ := neutral nonheavy
    exact nonheavy_charge_mean_bounds old R missing bits Q x y c nonheavy F (p x) τ η η jointHN nq jointHE ne
  · rw [if_neg nonheavy]
    have available (c : Fin (D+1)) :
        (trials x).toReal.mass (fun draw => drawnColor old bits x draw.1.1=c)≤4/(D:ℝ) :=
      (startupTrials_rawColor_mass_le old R missing bits live mPos pPos extra (prefixNeutralTarget D scale)
        (by unfold prefixNeutralTarget; positivity) x c).trans (palette x)
    have discarded := discardedVirtual_mass_le old R bits trials x sparse available
    have rate0 : 0≤η := rootRate_nonneg _ _
    have d0 : (0:ℝ)<D := Nat.cast_pos.mpr Dpos
    have card := mul_le_mul_of_nonneg_right (geo.forbiddenAndAdded x) (show 0≤4/(D:ℝ) by positivity)
    have simplify : ((D:ℝ)*e/4)*(4/(D:ℝ))=e := by field_simp
    have discard : Q.mass (fun ω => DiscardedVirtual old R bits ω x)≤e := by
      exact discarded.trans (card.trans_eq simplify)
    have coin : Q.mass (fun ω => (ω x).2.2 c=true)≤q :=
      (prefix_extraTrial_mass partition old regular J bits live mPos pPos x c).le
    have HN := jointHN.trans (add_le_add le_rfl (show η/2≤η by linarith only [rate0]))
    have HE := jointHE.trans (add_le_add le_rfl (show η/2≤η by linarith only [rate0]))
    exact heavy_charge_mean_bounds old R missing bits Q x y c nonheavy F (p x) e q η η HN HE discard coin

end
end WeakTotalColoring
