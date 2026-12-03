import WeakTotalColoringMathlib.DenseModerationRules
import WeakTotalColoringMathlib.DyadicDegreeScale
import WeakTotalColoringMathlib.SparseStartup
import Mathlib.Tactic.Ring

namespace WeakTotalColoring.SparseStartup

open DenseAssignments GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} [Fintype B] {n D : Nat} {G : Graph (Fin n)}

def blockRestrictions (old : EdgeColoring G (Fin (D+1))) (blocks : B → Finset (Fin n))
    (sparse : Finset (Fin n)) (lightCap initialLoss : Nat) : Restrictions B n D where
  sparse := sparse
  heavyBlocks x := DenseAssignments.heavyBlocks G blocks x lightCap
  blockBans b := initiallyModerate old (blocks b) initialLoss

theorem blockRestrictions_isHeavy (old : EdgeColoring G (Fin (D+1))) (blocks : B → Finset (Fin n))
    (sparse : Finset (Fin n)) (lightCap initialLoss : Nat) (x : Fin n) (b : B) :
    b ∈ (blockRestrictions old blocks sparse lightCap initialLoss).heavyBlocks x ↔
      lightCap < exteriorWeight G (blocks b) x := by
  simp [blockRestrictions, DenseAssignments.heavyBlocks]

theorem blockRestrictions_bounds (old : EdgeColoring G (Fin (D+1))) (blocks : B → Finset (Fin n))
    (sparse : Finset (Fin n)) {lightCap initialLoss blockCount siteCount labelCount : Nat}
    (apart : ∀ ⦃b d : B⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (regular : G.Regular D) (incident : D ≤ blockCount*(lightCap+1))
    (siteBound : ∀ b, (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤ siteCount*(lightCap+1))
    (labelBound : ∀ b, (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤ labelCount*(initialLoss+1)) :
    let R := blockRestrictions old blocks sparse lightCap initialLoss
    (∀ x, (R.heavyBlocks x).card ≤ blockCount) ∧
    (∀ x, (R.artificialNeighbors (G := G) x).card ≤ blockCount*siteCount) ∧
    (∀ x, (R.forbidden x).card ≤ blockCount*labelCount) ∧
    (∀ x, (R.sourceGraph G).degree x ≤ D+blockCount*siteCount) ∧
    (∀ x, (R.heavyBlocks x).card = 0 →
      (R.artificialNeighbors (G := G) x).card = 0 ∧ (R.forbidden x).card = 0) := by
  let R := blockRestrictions old blocks sparse lightCap initialLoss
  have incidentBound (x : Fin n) : (R.heavyBlocks x).card ≤ blockCount := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos lightCap)
    exact (heavyBlocks_card_mul_le G blocks x lightCap apart).trans ((regular x).le.trans incident)
  have sites (b : B) : (R.sparse.filter (fun y => b ∈ R.heavyBlocks y)).card ≤ siteCount := by
    have included : R.sparse.filter (fun y => b ∈ R.heavyBlocks y) ⊆
        heavyVertices G (blocks b) lightCap := by
      intro y hy
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (G.mem_vertices y),
          (blockRestrictions_isHeavy old blocks sparse lightCap initialLoss y b).mp (Finset.mem_filter.mp hy).2⟩
    apply (Finset.card_le_card included).trans
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos lightCap)
    exact (heavyVertices_card_mul_le G (blocks b) lightCap).trans (siteBound b)
  have labels (b : B) : (R.blockBans b).card ≤ labelCount := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos initialLoss)
    exact (initiallyModerate_card_mul_le old (blocks b) initialLoss).trans (labelBound b)
  have added (x : Fin n) := R.artificialNeighbors_card_le (G := G) x siteCount (fun b _ => sites b)
  have forbidden (x : Fin n) := R.forbidden_card_le x labelCount (fun b _ => labels b)
  refine ⟨incidentBound, fun x => (added x).trans (Nat.mul_le_mul_right _ (incidentBound x)),
    fun x => (forbidden x).trans (Nat.mul_le_mul_right _ (incidentBound x)), ?_, ?_⟩
  · intro x
    calc
      _ ≤ (R.augmented G).degree x := R.sourceGraph_degree_le x
      _ ≤ G.degree x + (R.artificialNeighbors (G := G) x).card := R.augmented_degree_le x
      _ ≤ _ := by rw [regular x]; exact Nat.add_le_add_left ((added x).trans (Nat.mul_le_mul_right _ (incidentBound x))) _
  · intro x empty
    change (R.heavyBlocks x).card = 0 at empty
    have added' := added x
    have forbidden' := forbidden x
    simp [empty] at added' forbidden'
    exact ⟨Finset.card_eq_zero.mpr added', Finset.card_eq_zero.mpr forbidden'⟩

/-- The concrete source graph and bans obey the heavy attachment bounds
at the same integer scales used by the complement construction. -/
theorem eventually_blockRestrictions_bounds (scale A z C k : Nat)
    (Apos : 0 < A) (zpos : 0 < z) (zsmall : z ≤ A) (scales : 4*A ≤ scale) :
    ∃ D₀ : Nat, 0 < D₀ ∧ ∀ D ≥ D₀,
      ∀ {n : Nat} {G : Graph (Fin n)} {B : Type u} [Fintype B]
      (old : EdgeColoring G (Fin (D+1))) (blocks : B → Finset (Fin n)) (sparse : Finset (Fin n)),
      let r := dyadicDegreeRoot D scale
      let lightCap := r^(scale-z)
      let initialLoss := D/(D.log2+1)^k
      let R := blockRestrictions old blocks sparse lightCap initialLoss
      G.Regular D →
      (∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)) →
      (∀ b, (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤ C*r^(2*scale-4*A)) →
      (∀ x, (R.heavyBlocks x).card ≤ 2^scale*r^z) ∧
      (∀ b, (heavyVertices G (blocks b) lightCap).card ≤ C*r^(scale-4*A+z)) ∧
      (∀ b, (R.blockBans b).card ≤ C*r^(scale-4*A+1)) ∧
      (∀ x, (R.artificialNeighbors (G := G) x).card ≤ (2^scale*C)*r^(scale-4*A+2*z)) ∧
      (∀ x, (R.forbidden x).card ≤ (2^scale*C)*r^(scale-4*A+z+1)) ∧
      (∀ x, (R.sourceGraph G).degree x ≤ 2*D) ∧
      (∀ x, (R.heavyBlocks x).card = 0 →
        (R.artificialNeighbors (G := G) x).card = 0 ∧ (R.forbidden x).card = 0) := by
  have scalePos : 0 < scale := by omega
  obtain ⟨startLog,lp,logBound⟩ := eventually_log2_power_le_dyadicDegreeRoot scale 1 k scalePos
  obtain ⟨startRoot,_,rootBound⟩ := eventually_dyadicDegreeRoot_ge scale (2^scale*C) scalePos
  refine ⟨max startLog startRoot, lp.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D large n G B _ old blocks sparse
  dsimp only
  let r := dyadicDegreeRoot D scale
  let lightCap := r^(scale-z)
  let initialLoss := D/(D.log2+1)^k
  let R := blockRestrictions old blocks sparse lightCap initialLoss
  intro regular apart boundary
  have dpos := lp.trans_le ((Nat.le_max_left _ _).trans large)
  have rpos := dyadicDegreeRoot_pos D scale
  have ⟨rlo,rhi⟩ := dyadicDegreeRoot_power_bounds dpos scalePos
  have logLe : (D.log2+1)^k ≤ r := by
    simpa only [one_mul] using logBound D ((Nat.le_max_left _ _).trans large)
  have den : 0 < (D.log2+1)^k := by positivity
  have lossLo : r^(scale-1) ≤ initialLoss := by
    apply (Nat.le_div_iff_mul_le den).mpr
    refine (Nat.mul_le_mul_left _ logLe).trans ?_
    simpa only [← pow_succ, show scale-1+1=scale by omega] using rlo
  have sites (b : B) : (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤
      (C*r^(scale-4*A+z))*(lightCap+1) := by
    refine (boundary b).trans ?_
    rw [show 2*scale-4*A = (scale-4*A+z)+(scale-z) by omega, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ lightCap)
  have labels (b : B) : (∑ x ∈ blocks b, (neighbors G x \ blocks b).card) ≤
      (C*r^(scale-4*A+1))*(initialLoss+1) := by
    refine (boundary b).trans ?_
    rw [show 2*scale-4*A = (scale-4*A+1)+(scale-1) by omega, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (lossLo.trans (Nat.le_succ initialLoss))
  have blocksBound : D ≤ (2^scale*r^z)*(lightCap+1) := by
    refine rhi.le.trans ?_
    change 2^scale*r^scale ≤ _
    have split : r^scale = r^z*lightCap := by
      dsimp only [lightCap]
      rw [← pow_add, show z+(scale-z)=scale by omega]
    rw [split, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ lightCap)
  obtain ⟨blocksCap, artificialCap, forbiddenCap, degreeCap, empty⟩ :=
    blockRestrictions_bounds old blocks sparse apart regular blocksBound sites labels
  have sameSites : (2^scale*r^z)*(C*r^(scale-4*A+z)) = (2^scale*C)*r^(scale-4*A+2*z) := by
    rw [show scale-4*A+2*z=z+(scale-4*A+z) by omega, pow_add]
    ring
  have sameLabels : (2^scale*r^z)*(C*r^(scale-4*A+1)) = (2^scale*C)*r^(scale-4*A+z+1) := by
    rw [show scale-4*A+z+1=z+(scale-4*A+1) by omega, pow_add]
    ring
  rw [sameSites] at artificialCap degreeCap
  rw [sameLabels] at forbiddenCap
  refine ⟨blocksCap, ?_, ?_, artificialCap, forbiddenCap, ?_, empty⟩
  · intro b
    exact Nat.le_of_mul_le_mul_right ((heavyVertices_card_mul_le G (blocks b) lightCap).trans (sites b))
      (Nat.succ_pos lightCap)
  · intro b
    exact Nat.le_of_mul_le_mul_right ((initiallyModerate_card_mul_le old (blocks b) initialLoss).trans (labels b))
      (Nat.succ_pos initialLoss)
  · intro x
    have cap : (2^scale*C)*r^(scale-4*A+2*z) ≤ D :=
      (scaled_dyadic_power_le rpos (rootBound D ((Nat.le_max_right _ _).trans large)) (by omega)).trans rlo
    exact (degreeCap x).trans (by omega)

end
end WeakTotalColoring.SparseStartup
