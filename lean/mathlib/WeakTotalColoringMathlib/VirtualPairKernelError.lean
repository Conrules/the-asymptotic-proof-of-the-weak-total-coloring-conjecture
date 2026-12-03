import WeakTotalColoringMathlib.VirtualPairBlockers

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "trial" => rowTrials bits nonempty timePositive

theorem survivalKernel_eq_mass_product {x : Fin n} (a : RawDraw G bits M x) :
    survivalKernel old bits a =
      ∏ w ∈ Finset.univ.erase x, (1-(trial w).toReal.mass (blocksDraw old bits x w a)) := by
  unfold survivalKernel
  apply Finset.prod_congr rfl
  intro w hw
  rw [blocker_mass_eq old bits nonempty timePositive (Finset.mem_erase.mp hw).1]

/-- For distinct nominated colors and heads, the conditional joint
retention law differs from the product of the two separate survival
kernels by at most the row-overlap and the two omitted-factor errors. -/
theorem pairSurvivalKernel_error {x y : Fin n} (different : x ≠ y)
    (a : RawDraw G bits M x) (b : RawDraw G bits M y)
    (differentColor : drawnColor old bits x a ≠ drawnColor old bits y b)
    (differentHead : drawnHead bits x a ≠ drawnHead bits y b)
    (degree : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    |pairSurvivalKernel old bits nonempty timePositive a b - survivalKernel old bits a * survivalKernel old bits b| ≤
      6*ρ+8*(D:ℝ)*ρ^2 := by
  let sites := (Finset.univ.erase x).erase y
  let pa (w : Fin n) := (trial w).toReal.mass (blocksDraw old bits x w a)
  let pb (w : Fin n) := (trial w).toReal.mass (blocksDraw old bits y w b)
  let repeated (w : Fin n) := (trial w).toReal.mass (fun z => blocksDraw old bits x w a z ∧ blocksDraw old bits y w b z)
  let f (w : Fin n) := 1-(trial w).toReal.mass (fun z => blocksDraw old bits x w a z ∨ blocksDraw old bits y w b z)
  let g (w : Fin n) := (1-pa w)*(1-pb w)
  have ia (w : Fin n) : 0 ≤ pa w ∧ pa w ≤ 1 := mass_interval _ _
  have ib (w : Fin n) : 0 ≤ pb w ∧ pb w ≤ 1 := mass_interval _ _
  have fBounds (w : Fin n) : 0 ≤ f w ∧ f w ≤ 1 := by
    have h := mass_interval (trial w).toReal (fun z => blocksDraw old bits x w a z ∨ blocksDraw old bits y w b z)
    exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have gBounds (w : Fin n) : 0 ≤ g w ∧ g w ≤ 1 := by
    have ha := sub_nonneg.mpr (ia w).2
    have hb := sub_nonneg.mpr (ib w).2
    exact ⟨mul_nonneg ha hb,by simpa using mul_le_mul (sub_le_self 1 (ia w).1) (sub_le_self 1 (ib w).1) hb zero_le_one⟩
  have siteA {w} (hw : w ∈ sites) : pa w ≤ 2*ρ :=
    blocker_probability_le old bits nonempty timePositive (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 a (marginal w)
  have siteB {w} (hw : w ∈ sites) : pb w ≤ 2*ρ :=
    blocker_probability_le old bits nonempty timePositive (Finset.mem_erase.mp hw).1 b (marginal w)
  have overlap : (∑ w ∈ sites, repeated w) ≤ 2*ρ :=
    blocker_intersection_sum_le old bits nonempty timePositive a b differentColor differentHead sites ρ0 marginal
  let active := sites ∩ blockerScope bits a
  have activeCard : (active.card : ℝ) ≤ 2*(D:ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (blockerScope_card_le bits a degree)
  have productBound : (∑ w ∈ sites, pa w*pb w) ≤ 8*(D:ℝ)*ρ^2 := by
    have eq : (∑ w ∈ active, pa w*pb w) = ∑ w ∈ sites, pa w*pb w := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro w hw outside
      have no : ¬ w ∈ blockerScope bits a := fun h => outside (Finset.mem_inter.mpr ⟨hw,h⟩)
      have eq : blocksDraw old bits x w a = (fun _ => False) :=
        funext fun z => propext ⟨fun clash => no (blocker_mem_scope old bits a z clash),False.elim⟩
      simp only [pa,eq,real_mass_false,zero_mul]
    rw [← eq]
    calc
      _ ≤ ∑ _w ∈ active, (2*ρ)*(2*ρ) := Finset.sum_le_sum (fun w hw =>
        mul_le_mul (siteA (Finset.mem_inter.mp hw).1) (siteB (Finset.mem_inter.mp hw).1) (ib w).1 (by positivity))
      _ = (active.card : ℝ)*((2*ρ)*(2*ρ)) := by simp
      _ ≤ (2*(D:ℝ))*((2*ρ)*(2*ρ)) := mul_le_mul_of_nonneg_right activeCard (by positivity)
      _ = _ := by ring
  have jointError : |(∏ w ∈ sites, f w) - (∏ w ∈ sites, g w)| ≤ 2*ρ+8*(D:ℝ)*ρ^2 := by
    apply (prob_prod_abs_diff_le sites f g (fun w _ => fBounds w) (fun w _ => gBounds w)).trans
    calc
      _ ≤ ∑ w ∈ sites, (repeated w+pa w*pb w) := Finset.sum_le_sum (fun w _ => no_union_prob_abs_diff_le _ _ _)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add overlap productBound
  let A := ∏ w ∈ sites, (1-pa w)
  let B := ∏ w ∈ sites, (1-pb w)
  have fA : survivalKernel old bits a = (1-pa y)*A := by
    rw [survivalKernel_eq_mass_product old bits nonempty timePositive]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨different.symm,Finset.mem_univ y⟩)).symm
  have fB : survivalKernel old bits b = (1-pb x)*B := by
    rw [survivalKernel_eq_mass_product old bits nonempty timePositive]
    unfold B sites
    rw [show ((Finset.univ : Finset (Fin n)).erase x).erase y = (Finset.univ.erase y).erase x by
      ext w; simp [Finset.mem_erase,and_comm]]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨different,Finset.mem_univ x⟩)).symm
  have A0 : 0 ≤ A := Finset.prod_nonneg (fun w _ => sub_nonneg.mpr (ia w).2)
  have B0 : 0 ≤ B := Finset.prod_nonneg (fun w _ => sub_nonneg.mpr (ib w).2)
  have A1 : A ≤ 1 := Finset.prod_le_one (fun w _ => sub_nonneg.mpr (ia w).2) (fun w _ => sub_le_self 1 (ia w).1)
  have B1 : B ≤ 1 := Finset.prod_le_one (fun w _ => sub_nonneg.mpr (ib w).2) (fun w _ => sub_le_self 1 (ib w).1)
  have productFactor : (1-pa y)*(1-pb x) ≤ 1 := by
    simpa using mul_le_mul (sub_le_self 1 (ia y).1) (sub_le_self 1 (ib x).1) (sub_nonneg.mpr (ib x).2) zero_le_one
  have residual0 : 0 ≤ 1-(1-pa y)*(1-pb x) := sub_nonneg.mpr productFactor
  have residual : 1-(1-pa y)*(1-pb x) ≤ 4*ρ := by
    have p0 := mul_nonneg (ia y).1 (ib x).1
    nlinarith only [p0,blocker_probability_le old bits nonempty timePositive different.symm a (marginal y),
      blocker_probability_le old bits nonempty timePositive different b (marginal x)]
  have omittedError : |A*B-survivalKernel old bits a*survivalKernel old bits b| ≤ 4*ρ := by
    rw [fA,fB,show A*B-(1-pa y)*A*((1-pb x)*B) = A*B*(1-(1-pa y)*(1-pb x)) by ring]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg A0 B0) residual0)]
    have AB1 : A*B ≤ 1 := by simpa only [mul_one] using (mul_le_mul A1 B1 B0 zero_le_one)
    simpa only [one_mul] using mul_le_mul AB1 residual residual0 zero_le_one
  have pairValue : pairSurvivalKernel old bits nonempty timePositive a b = ∏ w ∈ sites, f w := rfl
  have productValue : (∏ w ∈ sites, g w) = A*B := Finset.prod_mul_distrib
  rw [← pairValue,productValue] at jointError
  exact (abs_sub_le _ (A*B) _).trans (by linarith only [jointError,omittedError])

end
end WeakTotalColoring.VirtualColoring
