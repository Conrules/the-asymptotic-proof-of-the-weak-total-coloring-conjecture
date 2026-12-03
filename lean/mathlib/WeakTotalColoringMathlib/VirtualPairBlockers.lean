import WeakTotalColoringMathlib.VirtualRetentionPair
import WeakTotalColoringMathlib.FiniteProbabilityProducts
import WeakTotalColoringMathlib.GraphFinsets
import Mathlib.Data.List.Nodup

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability FiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "trial" => rowTrials bits nonempty timePositive

theorem rowTrial_head_mass_le (x y : Fin n) :
    (trial x).toReal.mass (fun draw => drawnHead bits x draw = y) ≤ 1/((crossingHeads G bits x).length:ℝ) := by
  let event (i : Fin (crossingHeads G bits x).length) := (crossingHeads G bits x).get i = y
  have eventUnique (i j) (first : event i) (second : event j) : i = j :=
    (crossingHeads_nodup bits x).get_inj_iff.mp (first.trans second.symm)
  have eq : (trial x).toReal.mass (fun draw => drawnHead bits x draw = y) =
      (uniformFin _ (nonempty x)).toReal.mass event := by
    simpa only [rowTrials,drawnHead,event,and_true,real_mass_true,mul_one] using real_mass_product_and
      (uniformFin _ (nonempty x)) (uniformFin _ timePositive) event (fun _ => True)
  rw [eq,uniformFin_mass_unique _ _ _ eventUnique]
  split
  · exact le_rfl
  · simp

def blockerScope {x : Fin n} (draw : RawDraw G bits M x) : Finset (Fin n) :=
  neighbors G x ∪ neighbors G (drawnHead bits x draw)

theorem blocker_mem_scope {x w : Fin n} (a : RawDraw G bits M x) (z : RawDraw G bits M w)
    (clash : blocksDraw old bits x w a z) : w ∈ blockerScope bits a := by
  rcases clash.1 with ⟨edge,_⟩ | eq
  · exact Finset.mem_union_left _ ((mem_neighbors G x w).mpr edge)
  · have h : G.Adj w (drawnHead bits x a) := eq ▸ (drawnCell old bits w z).1
    exact Finset.mem_union_right _ ((mem_neighbors G _ w).mpr (G.adj_symm h))

theorem blockerScope_card_le {x : Fin n} (a : RawDraw G bits M x) (degrees : ∀ x, G.degree x ≤ D) :
    (blockerScope bits a).card ≤ 2*D := by
  unfold blockerScope
  refine (Finset.card_union_le _ _).trans ?_
  rw [neighbors_card,neighbors_card,Nat.two_mul]
  exact Nat.add_le_add (degrees x) (degrees _)

theorem blocker_probability_le {x w : Fin n} (ne : w ≠ x) (a : RawDraw G bits M x) {ρ : ℝ}
    (probability : 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    (trial w).toReal.mass (blocksDraw old bits x w a) ≤ 2*ρ := by
  rw [blocker_mass_eq old bits nonempty timePositive ne]
  have qNonneg : 0 ≤ ((requestCount old bits w a : ℝ) / ((crossingHeads G bits w).length : ℝ)) := by positivity
  have divisorPos : 0 < (M:ℝ) := by exact_mod_cast timePositive
  have timeBound : (earlierCount x w a.2 : ℝ) / M ≤ 1 :=
    (div_le_one divisorPos).mpr (by exact_mod_cast earlierCount_le (x := x) (w := w) a.2)
  have colors : ((requestCount old bits w a : ℝ) / ((crossingHeads G bits w).length : ℝ)) ≤
      2*(1/((crossingHeads G bits w).length:ℝ)) := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast requestCount_le_two old bits w a) (by positivity)
  exact (mul_le_of_le_one_right qNonneg timeBound).trans
    (colors.trans (mul_le_mul_of_nonneg_left probability (by norm_num)))

/-- If the two nominations have different colors and heads, a row that
blocks both must use one of the two cross color-head pairs. Each such pair
can be proposed at only one old-edge source. -/
theorem blocker_intersection_sum_le {x y : Fin n} (a : RawDraw G bits M x) (b : RawDraw G bits M y)
    (differentColor : drawnColor old bits x a ≠ drawnColor old bits y b)
    (differentHead : drawnHead bits x a ≠ drawnHead bits y b)
    (sites : Finset (Fin n)) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (probability : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    (∑ w ∈ sites, (trial w).toReal.mass
      (fun z => blocksDraw old bits x w a z ∧ blocksDraw old bits y w b z)) ≤ 2*ρ := by
  let cross (c : Fin (D+1)) (h : Fin n) (w : Fin n) (z : RawDraw G bits M w) :=
    drawnColor old bits w z = c ∧ drawnHead bits w z = h
  have single (c : Fin (D+1)) (h : Fin n) : (∑ w ∈ sites, (trial w).toReal.mass (cross c h w)) ≤ ρ := by
    let active := sites.filter (fun w => ∃ z, cross c h w z)
    have few : active.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨s,colS,headS⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨t,colT,headT⟩ := (Finset.mem_filter.mp hj).2
      have first : old.HeadCell i c h := by simpa only [colS,headS] using drawnCell old bits i s
      have second : old.HeadCell j c h := by simpa only [colT,headT] using drawnCell old bits j t
      exact old.headCell_unique_row first second
    have summed : (∑ w ∈ active, (trial w).toReal.mass (cross c h w)) =
        ∑ w ∈ sites, (trial w).toReal.mass (cross c h w) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw outside
      have event : cross c h w = (fun _ => False) := by
        funext z
        exact propext ⟨fun hit => outside (Finset.mem_filter.mpr ⟨hw,z,hit⟩),False.elim⟩
      rw [event,real_mass_false]
    rw [← summed]
    calc
      _ ≤ ∑ _ ∈ active, ρ := Finset.sum_le_sum (fun w _ =>
        (((trial w).toReal.mass_mono_of_event_imp (fun _ hit => hit.2)).trans
          ((rowTrial_head_mass_le bits nonempty timePositive w h).trans (probability w))))
      _ = (active.card : ℝ)*ρ := by simp
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast few : (active.card:ℝ)≤1) ρ0
  have covered (w : Fin n) (z : RawDraw G bits M w)
      (hit : blocksDraw old bits x w a z ∧ blocksDraw old bits y w b z) :
      cross (drawnColor old bits x a) (drawnHead bits y b) w z ∨
        cross (drawnColor old bits y b) (drawnHead bits x a) w z := by
    rcases hit.1.1 with ⟨_,colorA⟩ | headA <;> rcases hit.2.1 with ⟨_,colorB⟩ | headB
    · exact (differentColor (colorA.symm.trans colorB)).elim
    · exact .inl ⟨colorA,headB⟩
    · exact .inr ⟨colorB,headA⟩
    · exact (differentHead (headA.symm.trans headB)).elim
  calc
    _ ≤ ∑ w ∈ sites, ((trial w).toReal.mass (cross (drawnColor old bits x a) (drawnHead bits y b) w) +
        (trial w).toReal.mass (cross (drawnColor old bits y b) (drawnHead bits x a) w)) := Finset.sum_le_sum (fun w _ =>
          ((trial w).toReal.mass_mono_of_event_imp (covered w)).trans ((trial w).toReal.mass_or_le _ _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,two_mul]
      exact add_le_add (single _ _) (single _ _)

end
end WeakTotalColoring.VirtualColoring
