import WeakTotalColoringMathlib.WeightedStarMeans
import WeakTotalColoringMathlib.CandidateErrorBounds

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical BigOperators
open StarCandidateSlots StarTrialLayout CandidateGeometry MainOperationExperiment FiniteProbability

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}

namespace StarTrialLayout

variable {m : ℕ} (index : V ≃ Fin m) (op : StarOperation old missing)

theorem role_testsUsed_le : PermissionMask.testsUsed (roleMask index op) ≤ op.size + 1 := by
  let R := insert (index op.center) (Finset.univ.image (fun j => index (op.leaf j)))
  have hSub : PermissionMask.reads (roleMask index op) ⊆ R := by
    intro c h
    have hr : role m (index (index.symm c)) ∈ PermissionMask.reads (mainMask index op) := by
      simpa [PermissionMask.reads] using h
    rcases mainMask_role_support index op (index.symm c) hr with hc | hl
    · apply Finset.mem_insert.mpr
      exact Or.inl (by rw [← hc, Equiv.apply_symm_apply])
    · obtain ⟨j, hj⟩ := (mem_leaves op _).mp hl
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
        by rw [hj, Equiv.apply_symm_apply]⟩))
  rw [← PermissionMask.reads_card_eq_testsUsed]
  exact ((Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)

theorem mark_testsUsed_le (oneTerminal : ∀ i j, op.next i = none → op.next j = none → i = j) :
    PermissionMask.testsUsed (markMask index op) ≤ 2 := by
  let A := (Finset.univ : Finset (Fin op.size)).filter (fun j => ¬ op.isTarget j)
  let M := insert (index op.center) (A.image (fun j => index (op.leaf j)))
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    exact oneTerminal i j (auxiliary_is_terminal op i (Finset.mem_filter.mp hi).2)
      (auxiliary_is_terminal op j (Finset.mem_filter.mp hj).2)
  have hSub : PermissionMask.reads (markMask index op) ⊆ M := by
    intro c h
    have hRead : mark m (index (index.symm c)) ∈ PermissionMask.reads (mainMask index op) := by
      simpa [PermissionMask.reads] using h
    rcases mainMask_mark_support index op (index.symm c) hRead with hc | ⟨j, hj, hAux⟩
    · exact Finset.mem_insert.mpr (Or.inl (by rw [← hc, Equiv.apply_symm_apply]))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAux⟩, by rw [hj, Equiv.apply_symm_apply]⟩))
  rw [← PermissionMask.reads_card_eq_testsUsed]
  exact ((Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hA) 1)

theorem orientation_testsUsed_le : PermissionMask.testsUsed (orientationMask index op) ≤ op.size := by
  let A := Finset.univ.image (fun j => edgePair (index op.center) (index (op.leaf j)))
  have hSub : PermissionMask.reads (orientationMask index op) ⊆ A := by
    intro c h
    have hRead : edge m c ∈ PermissionMask.reads (mainMask index op) := by
      simpa [PermissionMask.reads] using h
    obtain ⟨j, hj⟩ := mainMask_edge_support index op c hRead
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  rw [← PermissionMask.reads_card_eq_testsUsed]
  exact ((Finset.card_le_card hSub).trans Finset.card_image_le).trans (by simp)

theorem markMask_value {j : Fin m} {b : Bool} (h : markMask index op j = some b) :
    b = false := by
  unfold markMask at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

end StarTrialLayout

namespace StarRoleTrials

variable (trials : StarRoleTrials V)

/-- The actual main permission probability is the product of its three
independent coordinate-group tests. -/
theorem mainPermission_mass_factor (op : StarOperation old missing) :
    let m := G.vertices.length
    let index := G.vertexIndex
    let law := trials.ambient G
    ((independentTrials law).mass (PermissionMask.event (mainMask index op)) : ℝ) =
      ((independentTrials (fun i => law (role m i))).mass (PermissionMask.event (roleMask index op)) : ℝ) *
      (((independentTrials (fun i => law (mark m i))).mass (PermissionMask.event (markMask index op)) : ℝ) *
      ((independentTrials (fun i => law (edge m i))).mass (PermissionMask.event (orientationMask index op)) : ℝ)) := by
  dsimp only
  simp only [permissionMask_mass_toReal_eq_product]
  let m := G.vertices.length
  let f (i : Fin (m + (m + m * m))) :=
    (((trials.ambient G i).mass (PermissionMask.test (mainMask G.vertexIndex op i))) : ℝ)
  change (∏ i, f i) = _
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl (fun i _ => by
      change (((trials.ambient G (role _ i)).mass (PermissionMask.test (mainMask G.vertexIndex op (role _ i)))) : ℝ) = _
      rw [mainMask_role])
  · rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl (fun i _ => by
        change (((trials.ambient G (mark _ i)).mass (PermissionMask.test (mainMask G.vertexIndex op (mark _ i)))) : ℝ) = _
        rw [mainMask_mark])
    · exact Finset.prod_congr rfl (fun i _ => by
        change (((trials.ambient G (edge _ i)).mass (PermissionMask.test (mainMask G.vertexIndex op (edge _ i)))) : ℝ) = _
        rw [mainMask_edge])

theorem mainPermission_mass_ge (op : StarOperation old missing) (hSize : op.size ≤ 2000)
    (oneTerminal : ∀ i j, op.next i = none → op.next j = none → i = j) :
    ((8 : ℝ) / 1000 / 4) ^ 2001 ≤ ((independentTrials (trials.ambient G)).mass
      (PermissionMask.event (mainMask G.vertexIndex op)) : ℝ) := by
  let m := G.vertices.length
  let index := G.vertexIndex
  let law := trials.ambient G
  let R := roleMask index op
  let M := markMask index op
  let E := orientationMask index op
  have hR := PermissionMask.mass_ge_capped (fun i => law (role m i)) R (cap := 2001) (8 / 1000)
    (by norm_num) (by norm_num) ((role_testsUsed_le index op).trans (Nat.succ_le_succ hSize))
    (fun i b _ => by
      change (8 : Rat) / 1000 ≤ (trials.ambient G (role m i)).mass (PermissionMask.test (some b))
      rw [← index.apply_symm_apply i, trials.ambient_role_mass]
      exact trials.roleRate_lower _ b)
  have hM := PermissionMask.mass_ge_capped (fun i => law (mark m i)) M (cap := 2) (999 / 1000)
    (by norm_num) (by norm_num) (mark_testsUsed_le index op oneTerminal)
    (fun i b h => by
      change (999 : Rat) / 1000 ≤ (trials.ambient G (mark m i)).mass (PermissionMask.test (some b))
      rw [markMask_value index op h, ← index.apply_symm_apply i, trials.ambient_mark_mass]
      norm_num [markProbability])
  have hE := PermissionMask.mass_ge_capped (fun i => law (edge m i)) E (cap := 2000) (1 / 2)
    (by norm_num) (by norm_num) ((orientation_testsUsed_le index op).trans hSize)
    (fun i b _ => by
      change (1 : Rat) / 2 ≤ (trials.ambient G (edge m i)).mass (PermissionMask.test (some b))
      unfold ambient
      rw [draws_edge, PermissionMask.mass_test_fairBit])
  have hMR := Rat.cast_le (K := ℝ).mpr hM
  have hER := Rat.cast_le (K := ℝ).mpr hE
  have hRR := Rat.cast_le (K := ℝ).mpr hR
  push_cast at hMR hER hRR
  rw [trials.mainPermission_mass_factor]
  let pR := ((independentTrials (fun i => law (role m i))).mass (PermissionMask.event R) : ℝ)
  let pM := ((independentTrials (fun i => law (mark m i))).mass (PermissionMask.event M) : ℝ)
  let pE := ((independentTrials (fun i => law (edge m i))).mass (PermissionMask.event E) : ℝ)
  have hR₀ : 0 ≤ pR := Rat.cast_nonneg.mpr ((independentTrials _).mass_nonneg _)
  have hM₀ : 0 ≤ pM := Rat.cast_nonneg.mpr ((independentTrials _).mass_nonneg _)
  change _ ≤ pR * (pM * pE)
  have hScalar : ((8 : ℝ) / 1000 / 4) ^ 2001 ≤ (8 / 1000 : ℝ) ^ 2001 *
      ((999 / 1000 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2000) := by
    rw [div_eq_mul_inv, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (2001 : ℕ) = 2000 + 1 by decide, pow_succ]
    rw [mul_comm]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) 2000)
      (by positivity) (by norm_num)
  refine hScalar.trans (mul_le_mul hRR ?_ (by positivity) hR₀)
  exact mul_le_mul hMR hER (by positivity) hM₀

end StarRoleTrials

namespace WeightedStars

variable {n : ℕ} (family : WeightedStars old missing n)

def paperTheta : Rat := 1 / (8 * 2000 * (positionCap : Rat))

def paperLambda : Rat := ((10 : Rat) ^ 7000)⁻¹

theorem paperTheta_nonneg : 0 ≤ paperTheta := by norm_num [paperTheta, positionCap]

theorem paperLambda_pos : 0 < paperLambda := by unfold paperLambda; positivity

theorem paper_proposal_le_one (hWeight : ∀ i, family.weight i ≤ 2) (i : Fin n) :
    paperTheta * family.weight i ≤ 1 := by
  exact (mul_le_mul_of_nonneg_left (hWeight i) paperTheta_nonneg).trans (by norm_num [paperTheta, positionCap])

def paperExperiment (trials : StarRoleTrials V) (hWeight : ∀ i, family.weight i ≤ 2) :=
  family.experiment (trials.ambient G) paperTheta paperTheta_nonneg (family.paper_proposal_le_one hWeight)

theorem paper_isolation_ge (trials : StarRoleTrials V) (hWeight : ∀ i, family.weight i ≤ 2)
    (hLabelWeight : ∀ b, (family.paperExperiment trials hWeight).labelWeight b ≤ 2) (i : Fin n) :
    (3 : Rat) / 4 ≤ (family.paperExperiment trials hWeight).isolationMass i := by
  let D := family.paperExperiment trials hWeight
  exact D.isolation_three_quarters (b := 2000) i hLabelWeight
    (((family.operations i).targetLabels_length_le).trans (family.size_le i))
    (by norm_num) (by change (2000 : Rat) * (paperTheta * 2) ≤ 1 / 4; norm_num [paperTheta, positionCap])

theorem paperLambda_cast : (paperLambda : ℝ) = decimalSmall 7000 := by
  unfold paperLambda decimalSmall
  push_cast
  rfl

theorem paperError_le_shared_margin : paperError ≤ ((8 : ℝ) / 1000 / 2) * (paperLambda : ℝ) := by
  rw [paperError_eq, paperLambda_cast]
  have hSmall := (decimalSmall_antitone (show 1 ≤ 100000000 by decide))
  have hNum : decimalSmall 100000000 ≤ (1 : ℝ) / 10 := by simpa [decimalSmall] using hSmall
  have h := mul_le_mul_of_nonneg_left hNum (decimalSmall_pos 7000).le
  have hdiv := (div_le_div_of_nonneg_right h (show 0 ≤ (100 : ℝ) by norm_num))
  nlinarith only [hdiv, (decimalSmall_pos 7000).le]

theorem paper_calibration (trials : StarRoleTrials V) (hWeight : ∀ i, family.weight i ≤ 2)
    (hLabelWeight : ∀ b, (family.paperExperiment trials hWeight).labelWeight b ≤ 2) (i : Fin n) :
    paperLambda < (family.paperExperiment trials hWeight).denominator i := by
  let E := family.paperExperiment trials hWeight
  have hΘ : decimalSmall 12 ≤ (paperTheta : ℝ) := by
    norm_num [paperTheta, positionCap, decimalSmall]
  have hIso : decimalSmall 1 ≤ (E.isolationMass i : ℝ) := by
    have h : ((3 / 4 : Rat) : ℝ) ≤ (E.isolationMass i : ℝ) :=
      Rat.cast_le.mpr (family.paper_isolation_ge trials hWeight hLabelWeight i)
    refine le_trans ?_ h
    norm_num [decimalSmall]
  have hPerm : decimalSmall (3 * 2001) ≤ (E.permissionMass i : ℝ) := by
    have hBase : decimalSmall 3 ≤ (8 : ℝ) / 1000 / 4 := by norm_num [decimalSmall]
    have hpow := pow_le_pow_left₀ (decimalSmall_pos 3).le hBase 2001
    have hProduct : decimalSmall (3 * 2001) = decimalSmall 3 ^ 2001 := by
      unfold decimalSmall
      rw [pow_mul, inv_pow]
    rw [hProduct]
    exact hpow.trans (trials.mainPermission_mass_ge (family.operations i) (family.size_le i) (family.oneTerminal i))
  have hSmall : decimalSmall (12 + 1 + 3 * 2001) ≤ (E.denominator i : ℝ) := by
    have hΘ₀ : 0 ≤ (paperTheta : ℝ) := Rat.cast_nonneg.mpr paperTheta_nonneg
    have hP₀ : 0 ≤ decimalSmall (3 * 2001) := (decimalSmall_pos _).le
    have hA := mul_le_mul hΘ hIso (decimalSmall_pos _).le hΘ₀
    have hB := mul_le_mul hA hPerm hP₀ (mul_nonneg hΘ₀ ((decimalSmall_pos 1).le.trans hIso))
    have hMul : decimalSmall (12 + 1 + 3 * 2001) =
        decimalSmall 12 * decimalSmall 1 * decimalSmall (3 * 2001) := by
      rw [decimalSmall_add, decimalSmall_add]
    rw [hMul]
    change _ ≤ ((paperTheta * E.isolationMass i * E.permissionMass i : Rat) : ℝ)
    push_cast
    exact hB
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [paperLambda_cast]
  apply lt_of_lt_of_le _ hSmall
  unfold decimalSmall
  apply inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
  exact pow_lt_pow_right₀ (by norm_num) (by decide : 12 + 1 + 3 * 2001 < 7000)

end WeightedStars
end
end WeakTotalColoring
