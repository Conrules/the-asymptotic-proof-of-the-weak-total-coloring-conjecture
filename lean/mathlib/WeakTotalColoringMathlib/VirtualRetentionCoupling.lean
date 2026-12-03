import WeakTotalColoringMathlib.VirtualQuietCoupling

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
local notation "Q" => FiniteProbability.toReal (nominationCoupling old bits nonempty timePositive a positive)

private abbrev PairSample (G : Graph (Fin n)) (bits : Fin n → Bool) (M : ℕ) :=
  (w : Fin n) → CoupledDraw G bits M w

local notation "RawPair" => PairSample G bits M

/-- Starting from the unconditioned law, resampling to force a live
nomination only rarely changes retention of another source. -/
theorem nominationCoupling_retention_disagreement_le {w : Fin n} (different : w ≠ x)
    (degrees : ∀ z, G.degree z ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ z, 1/((crossingHeads G bits z).length : ℝ) ≤ ρ) :
    (Q).mass (fun ω => ¬ (retainedAt old bits (fun t => (ω t).2) w ↔ retainedAt old bits (fun t => (ω t).1) w)) ≤
      6*ρ+16*(D:ℝ)*ρ^2 := by
  let fair (b : RawDraw G bits M w) :=
    drawnColor old bits w b ≠ drawnColor old bits x a ∧ drawnHead bits w b ≠ drawnHead bits x a
  let good := Finset.univ.filter fair
  let clash (z : RawDraw G bits M w) :=
    drawnColor old bits w z = drawnColor old bits x a ∨ drawnHead bits w z = drawnHead bits x a
  let flips (b : RawDraw G bits M w) (t : Fin n) (z : CoupledDraw G bits M t) :=
    ¬ (blocksDraw old bits w t b z.1 ↔ blocksDraw old bits w t b z.2)
  let collision (ω : RawPair) := clash (ω w).1
  let retChange (ω : RawPair) :=
    ∃ b ∈ good, ∃ t ∈ Finset.univ.erase w, (ω w).1 = b ∧ flips b t (ω t)
  have seen : (Q).mass (fun ω => ¬ (retainedAt old bits (fun t => (ω t).2) w ↔
        retainedAt old bits (fun t => (ω t).1) w)) ≤ (Q).mass (fun ω => collision ω ∨ retChange ω) := by
    apply RealFiniteProbability.mass_mono_of_almostSure
    refine (nominationCoupling_almostSure old bits nonempty timePositive a positive).mono ?_
    intro ω valid diff
    apply Classical.byContradiction
    intro h
    have sep : fair (ω w).1 := not_or.mp (fun hc => h (Or.inl hc))
    have notBlock : ¬ blocksDraw old bits x w a (ω w).1 :=
      fun hb => hb.1.elim (fun q => sep.1 q.2) sep.2
    have copied : (ω w).2 = (ω w).1 := by
      apply (valid w).2
      cases test : nominationTest old bits a w (ω w).1
      · exact (notBlock ((nominationTest_false_iff_blocked old bits a different (ω w).1).mp test)).elim
      · rfl
    apply diff
    rw [retainedAt_iff_no_blockDraw,retainedAt_iff_no_blockDraw]
    apply forall_congr'
    intro t
    rw [copied]
    by_cases ht : t = w
    · subst t
      rw [copied]
    · apply not_congr
      apply Classical.byContradiction
      intro reverse
      exact h (Or.inr ⟨(ω w).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep⟩,
        t,Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩,rfl,fun eq => reverse eq.symm⟩)
  have collisionBound : (Q).mass collision ≤ 2*ρ := by
    rw [nominationCoupling,independentTrials_real_mass_coordinate paired w (fun z => clash z.1),
      nominationCouplingTrials_first_mass old bits nonempty timePositive a positive w clash]
    refine ((trial w).toReal.mass_or_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((rowTrial_color_mass_le old bits nonempty timePositive w _).trans (marginal w))
      ((rowTrial_head_mass_le bits nonempty timePositive w _).trans (marginal w))
  let bound := 4*ρ+16*(D:ℝ)*ρ^2
  have hBound : 0 ≤ bound := by dsimp [bound]; positivity
  have blockerBound : (Q).mass retChange ≤ bound := by
    refine ((Q).mass_exists_finset_le good _).trans ?_
    calc
      _ ≤ ∑ b ∈ good, nominationWeight bits nonempty timePositive b * bound := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        have sep := (Finset.mem_filter.mp hb).2
        refine ((Q).mass_exists_finset_le (Finset.univ.erase w) _).trans ?_
        calc
          _ = ∑ t ∈ Finset.univ.erase w, nominationWeight bits nonempty timePositive b *
              (paired t).toReal.mass (flips b t) := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [nominationCoupling, mass_two_trial_coordinates paired (Finset.mem_erase.mp ht).1.symm
              (fun z => z.1 = b) (flips b t),
              nominationCouplingTrials_first_mass old bits nonempty timePositive a positive w (fun z => z = b)]
            rfl
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (nominationCoupling_blocker_disagreement_sum old bits nonempty timePositive a positive
                small marginal b sep.1.symm sep.2.symm degrees ρ0)
                  (mass_interval (trial w).toReal _).1
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have weightBound : (∑ b ∈ good, nominationWeight bits nonempty timePositive b) ≤ 1 := by
          rw [← sum_nominationWeight bits nonempty timePositive w]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (mass_interval (trial w).toReal _).1)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right weightBound hBound
  have union := (Q).mass_or_le collision retChange
  dsimp only [bound] at blockerBound
  linarith only [seen,union,collisionBound,blockerBound]

/-- Failure of a site together with a different-color neighborhood
test is also stable under the conditioning coupling. -/
theorem nominationCoupling_failureQuiet_disagreement_le {w : Fin n} (different : w ≠ x)
    (c : Fin (D+1)) (color : drawnColor old bits x a ≠ c)
    (degrees : ∀ z, G.degree z ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ z, 1/((crossingHeads G bits z).length : ℝ) ≤ ρ) :
    let event := fun raw => ¬ retainedAt old bits raw w ∧ neighborColorQuiet old bits w c raw
    (Q).mass (fun ω => ¬ (event (fun t => (ω t).2) ↔ event (fun t => (ω t).1))) ≤
      (6*ρ+16*(D:ℝ)*ρ^2) + (4*ρ+4*(D:ℝ)*ρ^2+(D:ℝ)*ρ*(4*ρ+16*(D:ℝ)*ρ^2)) := by
  let ret (ω : RawPair) := ¬ (retainedAt old bits (fun t => (ω t).2) w ↔
    retainedAt old bits (fun t => (ω t).1) w)
  let quiet (ω : RawPair) := ¬ (neighborColorQuiet old bits w c (fun t => (ω t).2) ↔
    neighborColorQuiet old bits w c (fun t => (ω t).1))
  refine (((Q).mass_mono_of_event_imp (second := fun ω => ret ω ∨ quiet ω) (fun ω h => ?_)).trans
    ((Q).mass_or_le ret quiet)).trans (add_le_add
      (nominationCoupling_retention_disagreement_le old bits nonempty timePositive a positive different degrees ρ0 small marginal)
      (nominationCoupling_colorQuiet_disagreement_le old bits a c nonempty timePositive positive small marginal w degrees ρ0 color))
  dsimp only [ret,quiet]
  tauto

end
end WeakTotalColoring.VirtualColoring
