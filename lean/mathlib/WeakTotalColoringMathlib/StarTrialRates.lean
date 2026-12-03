import WeakTotalColoringMathlib.StarReserveMasks

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical
open FiniteProbability StarTrialLayout

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}

namespace PermissionMask

theorem mass_test_bernoulli (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b : Bool) :
    (bernoulli p nonneg leOne).mass (test (some b)) = if b then p else 1 - p := by
  cases b
  · change (bernoulli p nonneg leOne).mass (fun a => !a) = _
    exact ((bernoulli p nonneg leOne).mass_not id).trans (by rw [mass_bernoulli_true]; rfl)
  · change (bernoulli p nonneg leOne).mass id = _
    exact mass_bernoulli_true _ _ _

theorem mass_test_fairBit (b : Bool) : RandomCut.fairBit.mass (test (some b)) = 1 / 2 := by
  rw [RandomCut.fairBit, mass_test_bernoulli]
  cases b <;> norm_num

end PermissionMask

/-- The §11 role probabilities obtained from the weighted internal-target
occupancies. The mark probability is fixed to one thousandth. -/
structure StarRoleTrials (V : Type u) where
  roleProbability : V → Rat
  role_lower : ∀ x, (8 : Rat) / 1000 ≤ roleProbability x
  role_upper : ∀ x, roleProbability x ≤ (99 : Rat) / 100

namespace StarRoleTrials

def markProbability : Rat := 1 / 1000

variable (trials : StarRoleTrials V)

theorem role_nonneg (x : V) : 0 ≤ trials.roleProbability x :=
  (by norm_num : (0 : Rat) ≤ 8 / 1000).trans (trials.role_lower x)

theorem role_le_one (x : V) : trials.roleProbability x ≤ 1 :=
  (trials.role_upper x).trans (by norm_num)

def roleRate (x : V) (b : Bool) : Rat :=
  if b then trials.roleProbability x else 1 - trials.roleProbability x

theorem roleRate_lower (x : V) (b : Bool) : (8 : Rat) / 1000 ≤ trials.roleRate x b := by
  cases b
  · change (8 : Rat) / 1000 ≤ 1 - trials.roleProbability x
    linarith only [trials.role_upper x]
  · exact trials.role_lower x

def ambient (G : Graph V) : Fin (size G.vertices.length) → FiniteProbability Bool :=
  draws (trials.roleProbability ∘ G.vertexIndex.symm)
    (fun i => trials.role_nonneg _) (fun i => trials.role_le_one _) markProbability
    (by norm_num [markProbability]) (by norm_num [markProbability])

theorem ambient_role_mass (G : Graph V) (x : V) (b : Bool) :
    (trials.ambient G (role G.vertices.length (G.vertexIndex x))).mass (PermissionMask.test (some b)) =
      trials.roleRate x b := by
  unfold ambient
  rw [draws_role, PermissionMask.mass_test_bernoulli]
  simp [roleRate]

theorem ambient_mark_mass (G : Graph V) (x : V) (b : Bool) :
    (trials.ambient G (mark G.vertices.length (G.vertexIndex x))).mass (PermissionMask.test (some b)) =
      if b then markProbability else 1 - markProbability := by
  unfold ambient
  rw [draws_mark, PermissionMask.mass_test_bernoulli]

theorem ambient_orientation_mass (G : Graph V) (x y : V) (b : Bool) :
    (trials.ambient G (orientation (G.vertexIndex x) (G.vertexIndex y))).mass (PermissionMask.test (some b)) =
      1 / 2 := by
  unfold ambient orientation
  rw [draws_edge, PermissionMask.mass_test_fairBit]

/-- Each actual reserve option has the six independent successful
coordinates required for the manuscript's lower bound. -/
theorem reserve_legality_mass_ge {r : ℕ} (reserves : ReserveGeometry old missing r)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) (o : reserves.options.Choice) :
    (16 : ℝ) / 1000000000000 ≤
      ((independentTrials (trials.ambient G)).mass
        (PermissionMask.event (reserves.legalityMask G.vertexIndex o absent)) : ℝ) := by
  let m := G.vertices.length
  let site := reserves.legalitySites G.vertexIndex o absent
  let values := reserves.legalityValues G.vertexIndex o
  have hOutside (k : Fin (size m)) (outside : k ∉ Finset.univ.map site) :
      reserves.legalityMask G.vertexIndex o absent k = none := by
    apply (reserves.legalityMask_eq_none G.vertexIndex o absent).mpr
    intro j hj
    exact outside (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
  have hRate (j : Fin 6) :
      (if j.val < 2 then (8 : ℝ) / 1000 else if j.val < 4 then 1 / 1000 else 1 / 2) ≤
        (((trials.ambient G (site j)).mass (PermissionMask.test (some (values j)))) : ℝ) := by
    rcases ReserveGeometry.six_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · change (8 : ℝ) / 1000 ≤ ((trials.ambient G (role m (G.vertexIndex (reserves.center o.1 o.2)))).mass
          (PermissionMask.test (some true)) : ℝ)
      rw [trials.ambient_role_mass]
      have hc : ((8 / 1000 : Rat) : ℝ) ≤ (trials.roleRate (reserves.center o.1 o.2) true : ℝ) :=
        Rat.cast_le.mpr (trials.roleRate_lower (reserves.center o.1 o.2) true)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
    · change (8 : ℝ) / 1000 ≤ ((trials.ambient G (role m (G.vertexIndex (reserves.terminal o.1 o.2)))).mass
          (PermissionMask.test (some true)) : ℝ)
      rw [trials.ambient_role_mass]
      have hc : ((8 / 1000 : Rat) : ℝ) ≤ (trials.roleRate (reserves.terminal o.1 o.2) true : ℝ) :=
        Rat.cast_le.mpr (trials.roleRate_lower (reserves.terminal o.1 o.2) true)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
    · change (1 : ℝ) / 1000 ≤ ((trials.ambient G (mark m (G.vertexIndex (reserves.center o.1 o.2)))).mass
          (PermissionMask.test (some true)) : ℝ)
      rw [trials.ambient_mark_mass]
      norm_num [markProbability]
    · change (1 : ℝ) / 1000 ≤ ((trials.ambient G (mark m (G.vertexIndex (reserves.terminal o.1 o.2)))).mass
          (PermissionMask.test (some true)) : ℝ)
      rw [trials.ambient_mark_mass]
      norm_num [markProbability]
    · change (1 : ℝ) / 2 ≤ ((trials.ambient G
          (orientation (G.vertexIndex (reserves.center o.1 o.2)) (G.vertexIndex (reserves.target o.1)))).mass
          (PermissionMask.test (some (values 4))) : ℝ)
      rw [trials.ambient_orientation_mass]
      norm_num
    · change (1 : ℝ) / 2 ≤ ((trials.ambient G
          (orientation (G.vertexIndex (reserves.center o.1 o.2)) (G.vertexIndex (reserves.terminal o.1 o.2)))).mass
          (PermissionMask.test (some (values 5))) : ℝ)
      rw [trials.ambient_orientation_mass]
      norm_num
  have h := PermissionMask.six_trial_mass_ge (trials.ambient G) (reserves.legalityMask G.vertexIndex o absent)
    site values ((8 : ℝ) / 1000) (1 / 1000) (by norm_num) (by norm_num)
    (reserves.legalityMask_at G.vertexIndex o absent) hOutside hRate
  norm_num at h ⊢
  exact h

end StarRoleTrials
end
end WeakTotalColoring
