import WeakTotalColoringMathlib.VirtualNominationCoupling
import WeakTotalColoringMathlib.FiniteResamplingReal

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
  {x : Fin n} (a : RawDraw G bits M x)
  (positive : ∀ w, 0 < (rowTrials bits nonempty timePositive w).mass (nominationTest old bits a w))

local notation "trial" => rowTrials bits nonempty timePositive
local notation "paired" => nominationCouplingTrials old bits nonempty timePositive a positive
local notation "test" => nominationTest old bits a

theorem nominationTest_false_iff_blocked {w : Fin n} (ne : w ≠ x) (z : RawDraw G bits M w) :
    test w z = false ↔ blocksDraw old bits x w a z := by
  by_cases h : blocksDraw old bits x w a z <;> simp [nominationTest,ne,h]

theorem nominationTest_root_true (z : RawDraw G bits M x) :
    test x z = true ↔ z = a := by simp [nominationTest]

theorem nominationCouplingTrials_first_mass (w : Fin n) (hit : RawDraw G bits M w → Prop) :
    (paired w).toReal.mass (fun z => hit z.1) = (trial w).toReal.mass hit :=
  resample_first_real_mass _ _ _ _

variable {ρ : ℝ} (small : 2*ρ ≤ 1/2)
  (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)

include small marginal

theorem nominationConditioned_mass_le {w : Fin n} (ne : w ≠ x) (hit : RawDraw G bits M w → Prop) :
    ((trial w).condition (test w) (positive w)).toReal.mass hit ≤ 2*(trial w).toReal.mass hit := by
  have admitted : ((trial w).mass (test w) : ℝ) =
      1-(trial w).toReal.mass (blocksDraw old bits x w a) := by
    have event : (fun z => test w z = true) = fun z => ¬ blocksDraw old bits x w a z := by
      funext z
      have h := nominationTest_false_iff_blocked old bits a ne z
      cases ht : test w z <;> simp_all
    rw [← mass_toReal,event,real_mass_compl]
  have lower : 1/2 ≤ ((trial w).mass (test w) : ℝ) := by
    rw [admitted]
    linarith only [small,blocker_probability_le old bits nonempty timePositive ne a (marginal w)]
  have pos : 0 < ((trial w).mass (test w) : ℝ) := by exact_mod_cast positive w
  refine (condition_real_mass_le _ _ _ _).trans ((div_le_iff₀ pos).mpr ?_)
  have hm := (mass_interval (trial w).toReal hit).1
  nlinarith only [mul_nonneg hm (sub_nonneg.mpr lower)]

theorem nominationCouplingTrials_second_mass_le {w : Fin n} (ne : w ≠ x) (hit : RawDraw G bits M w → Prop) :
    (paired w).toReal.mass (fun z => hit z.2) ≤ 2*(trial w).toReal.mass hit := by
  rw [nominationCouplingTrials,resample_second_real_mass]
  exact nominationConditioned_mass_le old bits nonempty timePositive a positive small marginal ne hit

theorem nominationCouplingTrials_insert_le {w : Fin n} (ne : w ≠ x) (hit : RawDraw G bits M w → Prop) :
    (paired w).toReal.mass (fun z => ¬ hit z.1 ∧ hit z.2) ≤
      (trial w).toReal.mass (blocksDraw old bits x w a) * (2*(trial w).toReal.mass hit) := by
  have reject : (fun z => test w z = false) = blocksDraw old bits x w a := by
    funext z
    exact propext (nominationTest_false_iff_blocked old bits a ne z)
  refine (resample_insertion_real_le _ _ _ _).trans ?_
  rw [reject]
  exact mul_le_mul_of_nonneg_left
    (nominationConditioned_mass_le old bits nonempty timePositive a positive small marginal ne hit)
      (mass_interval (trial w).toReal _).1

theorem nominationCouplingTrials_disagreement_le {w : Fin n} (ne : w ≠ x) (hit : RawDraw G bits M w → Prop) :
    (paired w).toReal.mass (fun z => ¬ (hit z.1 ↔ hit z.2)) ≤
      (trial w).toReal.mass (fun z => hit z ∧ blocksDraw old bits x w a z) +
        (trial w).toReal.mass (blocksDraw old bits x w a) * (2*(trial w).toReal.mass hit) := by
  have reject : (fun z => test w z = false) = blocksDraw old bits x w a := by
    funext z
    exact propext (nominationTest_false_iff_blocked old bits a ne z)
  refine (resample_disagreement_real_le _ _ _ _).trans ?_
  have meet : (fun z => hit z ∧ test w z = false) =
      fun z => hit z ∧ blocksDraw old bits x w a z := by
    funext z
    exact propext (and_congr Iff.rfl (nominationTest_false_iff_blocked old bits a ne z))
  rw [reject,meet]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (nominationConditioned_mass_le old bits nonempty timePositive a positive small marginal ne hit)
      (mass_interval (trial w).toReal _).1) _

omit small marginal in
theorem nominationCouplingTrials_root_disagreement_le {y : Fin n} (b : RawDraw G bits M y)
    (differentColor : drawnColor old bits x a ≠ drawnColor old bits y b)
    (differentHead : drawnHead bits x a ≠ drawnHead bits y b) :
    (paired x).toReal.mass (fun z => ¬ (blocksDraw old bits y x b z.1 ↔ blocksDraw old bits y x b z.2)) ≤
      (trial x).toReal.mass (blocksDraw old bits y x b) := by
  rw [← nominationCouplingTrials_first_mass old bits nonempty timePositive a positive x (blocksDraw old bits y x b)]
  apply RealFiniteProbability.mass_mono_of_almostSure
  rw [FiniteProbability.almostSure_toReal]
  refine (resample_almostSure (trial x) (test x) (positive x)).mono ?_
  intro z valid bad
  have fixed := (nominationTest_root_true old bits a z.2).mp valid.1
  have absent : ¬ blocksDraw old bits y x b z.2 := by
    intro h
    rw [fixed] at h
    exact h.1.elim (fun p => differentColor p.2) differentHead
  exact Classical.byContradiction (fun notFirst => bad ⟨fun h => (notFirst h).elim,fun h => (absent h).elim⟩)

/-- Summed over competing rows, conditioning a nomination with distinct
color and head only rarely changes whether another nomination is blocked. -/
theorem nominationCoupling_blocker_disagreement_sum {y : Fin n}
    (b : RawDraw G bits M y) (differentColor : drawnColor old bits x a ≠ drawnColor old bits y b)
    (differentHead : drawnHead bits x a ≠ drawnHead bits y b)
    (degrees : ∀ w, G.degree w ≤ D) (ρ0 : 0 ≤ ρ) :
    (∑ w ∈ Finset.univ.erase y, (paired w).toReal.mass
      (fun z => ¬ (blocksDraw old bits y w b z.1 ↔ blocksDraw old bits y w b z.2))) ≤
      4*ρ + 16*(D:ℝ)*ρ^2 := by
  let sites : Finset (Fin n) := (Finset.univ.erase y).erase x
  let cross (w : Fin n) := (trial w).toReal.mass (fun z => blocksDraw old bits y w b z ∧ blocksDraw old bits x w a z)
  let increment (w : Fin n) := (trial w).toReal.mass (blocksDraw old bits x w a) *
    (2*(trial w).toReal.mass (blocksDraw old bits y w b))
  let err (w : Fin n) := (paired w).toReal.mass
    (fun z => ¬ (blocksDraw old bits y w b z.1 ↔ blocksDraw old bits y w b z.2))
  have changeSites : (∑ w ∈ Finset.univ.erase y, err w) ≤ 2*ρ + ∑ w ∈ sites, err w := by
    by_cases hx : x ∈ Finset.univ.erase y
    · rw [← Finset.add_sum_erase _ _ hx]
      exact add_le_add_left
        ((nominationCouplingTrials_root_disagreement_le old bits nonempty timePositive a positive b differentColor differentHead).trans
          (blocker_probability_le old bits nonempty timePositive (Finset.mem_erase.mp hx).1 b (marginal x))) _
    · dsimp only [sites]
      rw [Finset.erase_eq_of_notMem hx]
      linarith only [ρ0]
  have crossBound : (∑ w ∈ sites, cross w) ≤ 2*ρ := by
    have h := blocker_intersection_sum_le old bits nonempty timePositive a b differentColor differentHead sites ρ0 marginal
    simpa only [cross,and_comm] using h
  let relevant := sites ∩ blockerScope bits a
  have reduce : (∑ w ∈ relevant, increment w) = ∑ w ∈ sites, increment w := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro w hw hn
    have outside : w ∉ blockerScope bits a := fun h => hn (Finset.mem_inter.mpr ⟨hw,h⟩)
    have event : blocksDraw old bits x w a = fun _ => False := by
      funext z
      exact propext ⟨fun h => outside (blocker_mem_scope old bits a z h),False.elim⟩
    dsimp only [increment]
    rw [event,real_mass_false,zero_mul]
  have incrBound : (∑ w ∈ sites, increment w) ≤ 16*(D:ℝ)*ρ^2 := by
    rw [← reduce]
    calc
      _ ≤ ∑ _ ∈ relevant, 8*ρ^2 := by
        refine Finset.sum_le_sum (fun w hw => ?_)
        have site := (Finset.mem_inter.mp hw).1
        have notX := (Finset.mem_erase.mp site).1
        have notY := (Finset.mem_erase.mp (Finset.mem_erase.mp site).2).1
        have ha := blocker_probability_le old bits nonempty timePositive notX a (marginal w)
        have hb := blocker_probability_le old bits nonempty timePositive notY b (marginal w)
        calc
          increment w ≤ (2*ρ)*(2*(2*ρ)) := mul_le_mul ha (mul_le_mul_of_nonneg_left hb (by norm_num))
            (mul_nonneg (by norm_num) (mass_interval (trial w).toReal _).1) (by positivity)
          _ = _ := by ring
      _ = (relevant.card : ℝ)*(8*ρ^2) := by simp
      _ ≤ (2*(D:ℝ))*(8*ρ^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right : relevant ⊆ blockerScope bits a)).trans
          (blockerScope_card_le bits a degrees)
      _ = _ := by ring
  have regularSites : (∑ w ∈ sites, err w) ≤ (∑ w ∈ sites, cross w) + ∑ w ∈ sites, increment w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun w hw =>
      nominationCouplingTrials_disagreement_le old bits nonempty timePositive a positive small marginal
        (Finset.mem_erase.mp hw).1 _)
  change (∑ w ∈ Finset.univ.erase y, err w) ≤ _
  linarith only [changeSites,regularSites,crossBound,incrBound]

end
end WeakTotalColoring.VirtualColoring
