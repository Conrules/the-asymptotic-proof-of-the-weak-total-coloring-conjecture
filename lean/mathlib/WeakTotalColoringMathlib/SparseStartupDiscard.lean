import WeakTotalColoringMathlib.SparseStartupLoadBounds
import WeakTotalColoringMathlib.FiniteProbabilityProducts

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

namespace RealFiniteProbability

theorem sum_mass_fibers {Ω C : Type*} [Fintype C] (Q : RealFiniteProbability Ω) (f : Ω → C) :
    (∑ c, Q.mass (fun ω => f ω = c)) = 1 := by
  unfold RealFiniteProbability.mass
  rw [← expectation_finset_sum]
  have eq : (fun ω => ∑ c, if f ω = c then (1:ℝ) else 0) = (fun _ => 1) := by
    funext ω
    simp [Finset.sum_ite_eq]
  rw [eq,expectation_const]

end RealFiniteProbability

namespace SparseStartup
open VirtualColoring NarrowCells RealFiniteProbability

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)

variable (trials : (x : Fin n) → FiniteProbability (StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x))

local notation "law" => FiniteProbability.toReal (FiniteProbability.independentTrials trials)
local notation "rawColor" => (fun x r => drawnColor old bits x (Prod.fst (Prod.fst r)))

private theorem color_coordinate_mass (x : Fin n) (c : Fin (D+1)) :
    (law).mass (fun ω => rawColor x (ω x) = c) = (trials x).toReal.mass (fun draw => rawColor x draw = c) := by
  rw [real_mass_as_rat,real_mass_as_rat (trials x)]
  exact congrArg (fun q : Rat => (q:ℝ)) (mass_coordinate trials x
    (fun draw => @decide (rawColor x draw = c) (Classical.propDecidable _)))

/-- Equal raw colors at two distinct sources cost at most the upper
marginal mass of one specified raw color. -/
theorem rawColor_collision_mass_le {ρ : ℝ} {x y : Fin n} (distinct : x ≠ y)
    (point : ∀ c, (trials x).toReal.mass (fun draw => rawColor x draw = c) ≤ ρ) :
    (law).mass (fun ω => rawColor x (ω x) = rawColor y (ω y)) ≤ ρ := by
  let event (c : Fin (D+1)) (ω : (v : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) v) :=
    rawColor x (ω x) = c ∧ rawColor y (ω y) = c
  have coin (c : Fin (D+1)) :
      (law).mass (event c) ≤ ρ * (trials y).toReal.mass (fun draw => rawColor y draw = c) := by
    calc
      _ = (trials x).toReal.mass (fun draw => rawColor x draw = c) *
          (trials y).toReal.mass (fun draw => rawColor y draw = c) := mass_two_trial_coordinates trials distinct _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (point c)
        ((trials y).toReal.expectation_nonneg _ (by intro z _ _; split <;> norm_num))
  calc
    _ ≤ (law).mass (fun ω => ∃ c ∈ (Finset.univ : Finset (Fin (D+1))), event c ω) := by
      apply (law).mass_mono_of_event_imp
      exact fun ω h => ⟨rawColor y (ω y), Finset.mem_univ _,h,rfl⟩
    _ ≤ ∑ c, (law).mass (event c) := (law).mass_exists_finset_le _ event
    _ ≤ ∑ c, ρ * (trials y).toReal.mass (fun draw => rawColor y draw = c) := Finset.sum_le_sum (fun c _ => coin c)
    _ = _ := by rw [← Finset.mul_sum,sum_mass_fibers,mul_one]

/-- The discard probability at a sparse site is at most the marginal
color bound times the number of its forbidden colors and artificial
neighbors. Retention can only reduce this probability. -/
theorem discardedVirtual_mass_le {ρ : ℝ} (x : Fin n) (sparse : x ∈ R.sparse)
    (point : ∀ c, (trials x).toReal.mass (fun draw => rawColor x draw = c) ≤ ρ) :
    (law).mass (fun ω => DiscardedVirtual old R bits ω x) ≤
      (((R.forbidden x).card : ℝ) + ((R.artificialNeighbors (G := G) x).card : ℝ)) * ρ := by
  let banned (ω : (v : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) v) :=
    ∃ c ∈ R.forbidden x, rawColor x (ω x) = c
  let competes (ω : (v : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) v) :=
    ∃ y ∈ R.artificialNeighbors (G := G) x, rawColor x (ω x) = rawColor y (ω y)
  have bannedBound : (law).mass banned ≤ ((R.forbidden x).card : ℝ)*ρ := by
    apply ((law).mass_exists_finset_le (R.forbidden x) (fun c ω => rawColor x (ω x) = c)).trans
    calc
      _ ≤ ∑ _c ∈ R.forbidden x, ρ := Finset.sum_le_sum (fun c _ => (color_coordinate_mass old bits trials x c).trans_le (point c))
      _ = _ := by simp
  have conflictBound : (law).mass competes ≤ ((R.artificialNeighbors (G := G) x).card : ℝ)*ρ := by
    apply ((law).mass_exists_finset_le (R.artificialNeighbors (G := G) x)
      (fun y ω => rawColor x (ω x) = rawColor y (ω y))).trans
    calc
      _ ≤ ∑ _y ∈ R.artificialNeighbors (G := G) x, ρ := Finset.sum_le_sum (fun y hy =>
        rawColor_collision_mass_le old bits trials (Finset.mem_filter.mp hy).2.2.2.1 point)
      _ = _ := by simp
  have contained :
      (law).mass (fun ω => DiscardedVirtual old R bits ω x) ≤ (law).mass (fun ω => banned ω ∨ competes ω) := by
    apply (law).mass_mono_of_event_imp
    intro ω discarded
    by_contra no
    apply discarded.2
    refine ⟨sparse,fun forbidden => no (.inl ⟨_,forbidden,rfl⟩),?_⟩
    intro y art equal
    exact no (.inr ⟨y,Finset.mem_filter.mpr ⟨art.2.1,art⟩,equal⟩)
  exact contained.trans (((law).mass_or_le banned competes).trans (by
    rw [add_mul]
    exact add_le_add bannedBound conflictBound))

variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M) (priorityPositive : 0 < P)
    (extra : (x : Fin n) → FiniteProbability (Fin (D+1) → Bool)) (target : Rat) (nonnegative : 0 ≤ target)

/-- The exact joint startup law meets the point-mass assumption used by
the discard estimate. -/
theorem startupTrials_rawColor_mass_le (x : Fin n) (c : Fin (D+1)) :
    (startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative x).toReal.mass
      (fun draw => rawColor x draw = c) ≤ 1/((crossingHeads G bits x).length:ℝ) := by
  let p := thinningProbability old R missing bits nonempty timePositive priorityPositive target
  let p0 := thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive nonnegative
  let p1 := thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target
  let first := narrowTrials bits nonempty timePositive p p0 p1 x
  let second := (uniformFin P priorityPositive).product (extra x)
  have projection : (first.product second).toReal.mass (fun draw => drawnColor old bits x draw.1.1 = c) =
      first.toReal.mass (fun draw => drawnColor old bits x draw.1 = c) := by
    simpa only [and_true,real_mass_true,mul_one] using
      real_mass_product_and first second (fun draw => drawnColor old bits x draw.1 = c) (fun _ => True)
  change (first.product second).toReal.mass _ ≤ _
  rw [projection]
  exact narrowTrials_mass_color_le old bits nonempty timePositive p p0 p1 x c

end SparseStartup
end
end WeakTotalColoring
