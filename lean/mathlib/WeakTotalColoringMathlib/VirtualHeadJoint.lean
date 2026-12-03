import WeakTotalColoringMathlib.VirtualRetainedByHead

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open RealFiniteProbability FiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "law" => proposalLaw bits nonempty timePositive
local notation "trial" => rowTrials bits nonempty timePositive
local notation "weight" => nominationWeight bits nonempty timePositive
local notation "live" => liveNomination old bits

theorem retainedAt_mass_split (x : Fin n) (event : ((v : Fin n) → RawDraw G bits M v) → Prop) :
    (law).mass (fun ω => event ω ∧ retainedAt old bits ω x) =
      ∑ a : RawDraw G bits M x, (law).mass (fun ω => event ω ∧ live a ω) := by
  have h := (law).mass_eq_sum_by_value (fun ω => ω x) Finset.univ
    (fun ω => event ω ∧ retainedAt old bits ω x) (fun _ _ => Finset.mem_univ _)
  simpa only [liveNomination,and_assoc,and_left_comm,and_comm] using h

private theorem nominations_with_overlap_weight_le {x y : Fin n} (b : RawDraw G bits M y) {ρ : ℝ}
    (marginal : 1/((crossingHeads G bits x).length:ℝ) ≤ ρ) :
    (∑ a : RawDraw G bits M x, if drawnColor old bits x a = drawnColor old bits y b ∨
      drawnHead bits x a = drawnHead bits y b then weight a else 0) ≤ 2*ρ := by
  let hit (a : RawDraw G bits M x) :=
    drawnColor old bits x a = drawnColor old bits y b ∨ drawnHead bits x a = drawnHead bits y b
  let tested := (Finset.univ : Finset (RawDraw G bits M x)).filter hit
  have eq : (∑ a : RawDraw G bits M x, if hit a then weight a else 0) =
      ∑ a ∈ tested, weight a := (Finset.sum_filter _ _).symm
  change (∑ a : RawDraw G bits M x, if hit a then weight a else 0) ≤ _
  rw [eq]
  have mass : (trial x).toReal.mass hit = ∑ a ∈ tested, weight a := by
    have h := (trial x).toReal.mass_eq_sum_by_value id tested hit
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)
    rw [h]
    apply Finset.sum_congr rfl
    intro a ha
    unfold nominationWeight
    apply congrArg (trial x).toReal.mass
    funext z
    exact propext ⟨And.left,fun eq => ⟨eq,eq.symm ▸ (Finset.mem_filter.mp ha).2⟩⟩
  rw [← mass]
  exact ((trial x).toReal.mass_or_le (fun a => drawnColor old bits x a = drawnColor old bits y b)
      (fun a => drawnHead bits x a = drawnHead bits y b)).trans (by
    rw [two_mul]
    exact add_le_add ((rowTrial_color_mass_le old bits nonempty timePositive x _).trans marginal)
      ((rowTrial_head_mass_le bits nonempty timePositive x _).trans marginal))

private theorem live_against_nomination_abs_error {x y : Fin n} (different : x ≠ y) (b : RawDraw G bits M y)
    (degree : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    |(law).mass (fun ω => retainedAt old bits ω x ∧ live b ω) -
      (law).mass (retainedAt old bits · x) * (law).mass (live b)| ≤
      weight b * (8*ρ+8*(D:ℝ)*ρ^2) := by
  let δ := 6*ρ+8*(D:ℝ)*ρ^2
  let bad (a : RawDraw G bits M x) :=
    drawnColor old bits x a = drawnColor old bits y b ∨ drawnHead bits x a = drawnHead bits y b
  have both : (law).mass (fun ω => retainedAt old bits ω x ∧ live b ω) =
      ∑ a : RawDraw G bits M x, (law).mass (fun ω => live a ω ∧ live b ω) := by
    simpa only [and_comm] using retainedAt_mass_split old bits nonempty timePositive x (live b)
  have left : (law).mass (retainedAt old bits · x) = ∑ a : RawDraw G bits M x, (law).mass (live a) := by
    simpa only [true_and] using retainedAt_mass_split old bits nonempty timePositive x (fun _ => True)
  rw [both,left,Finset.sum_mul,← Finset.sum_sub_distrib]
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have wb : 0 ≤ weight b := (mass_interval _ _).1
  have loss : (∑ a : RawDraw G bits M x, weight a*(if bad a then 1 else δ)) ≤ δ+2*ρ := by
    calc
      _ ≤ ∑ a : RawDraw G bits M x, (weight a*δ + if bad a then weight a else 0) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases hit : bad a
        · simp only [hit,if_true,mul_one]
          exact le_add_of_nonneg_left (mul_nonneg (mass_interval _ _).1 δ0)
        · simp [hit]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_nominationWeight,one_mul]
        exact add_le_add le_rfl (nominations_with_overlap_weight_le old bits nonempty timePositive b (marginal x))
  calc
    _ ≤ ∑ a : RawDraw G bits M x, |(law).mass (fun ω => live a ω ∧ live b ω) -
        (law).mass (live a)*(law).mass (live b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : RawDraw G bits M x, weight b*(weight a*(if bad a then 1 else δ)) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [mul_assoc,mul_left_comm,bad,δ] using
        liveNomination_pair_mass_error old bits nonempty timePositive different a b degree ρ0 marginal
    _ = weight b * (∑ a : RawDraw G bits M x, weight a*(if bad a then 1 else δ)) := (Finset.mul_sum ..).symm
    _ ≤ weight b*(δ+2*ρ) := mul_le_mul_of_nonneg_left loss wb
    _ = _ := by unfold δ; ring

private theorem live_against_head_source_abs_error {x u : Fin n} (different : x ≠ u) (y : Fin n)
    (degree : ∀ w, G.degree w ≤ D) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    |(law).mass (fun ω => retainedAt old bits ω x ∧ retainedToHead old bits u y ω) -
      (law).mass (retainedAt old bits · x) * (law).mass (retainedToHead old bits u y)| ≤ ρ*(8*ρ+8*(D:ℝ)*ρ^2) := by
  have right : (law).mass (retainedToHead old bits u y) =
      ∑ b ∈ headNominations (M := M) bits u y, (law).mass (live b) := by
    simpa only [true_and] using retainedToHead_mass_split old bits nonempty timePositive u y (fun _ => True)
  rw [right,retainedToHead_mass_split old bits nonempty timePositive u y,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ headNominations (M := M) bits u y, |(law).mass (fun ω => retainedAt old bits ω x ∧ live b ω) -
        (law).mass (retainedAt old bits · x) * (law).mass (live b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ headNominations (M := M) bits u y, weight b*(8*ρ+8*(D:ℝ)*ρ^2) := Finset.sum_le_sum
      (fun b _ => live_against_nomination_abs_error old bits nonempty timePositive different b degree ρ0 marginal)
    _ ≤ _ := by
      rw [← Finset.sum_mul,sum_headNominationWeight]
      exact mul_le_mul_of_nonneg_right ((rowTrial_head_mass_le bits nonempty timePositive u y).trans (marginal u)) (by positivity)

/-- Full head occupancy is approximately independent of retention of a
fixed site, including when that site might itself propose at the head. -/
theorem retainedAt_headUsed_joint_error (x y : Fin n) (degree : ∀ w, G.degree w ≤ D) {ρ : ℝ}
    (ρ0 : 0 ≤ ρ) (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    |(law).mass (fun ω => retainedAt old bits ω x ∧ headUsed old bits ω y) -
      (law).mass (retainedAt old bits · x) * (law).mass (fun ω => headUsed old bits ω y)| ≤
        ρ+(D:ℝ)*ρ*(8*ρ+8*(D:ℝ)*ρ^2) := by
  let δ := 8*ρ+8*(D:ℝ)*ρ^2
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  let H := neighbors G y
  have split : (law).mass (fun ω => headUsed old bits ω y) =
      ∑ u ∈ H, (law).mass (retainedToHead old bits u y) := by
    simpa only [true_and] using headUsed_mass_split old bits nonempty timePositive y (fun _ => True)
  have oneSite : |(law).mass (fun ω => retainedAt old bits ω x ∧ retainedToHead old bits x y ω) -
      (law).mass (retainedAt old bits · x)*(law).mass (retainedToHead old bits x y)| ≤ ρ := by
    have allowed : (law).mass (retainedToHead old bits x y) ≤ ρ := by
      refine ((law).mass_mono_of_event_imp (second := fun ω => drawnHead bits x (ω x) = y) (fun _ h => h.1)).trans ?_
      rw [proposalLaw_coordinate_mass bits nonempty timePositive x (fun a => drawnHead bits x a = y)]
      exact (rowTrial_head_mass_le bits nonempty timePositive x y).trans (marginal x)
    have overlaps : (law).mass (fun ω => retainedAt old bits ω x ∧ retainedToHead old bits x y ω) ≤ ρ :=
      ((law).mass_mono_of_event_imp (fun _ h => h.2)).trans allowed
    have product := mul_le_mul ((mass_interval (law) (retainedAt old bits · x)).2) allowed
      ((mass_interval (law) (retainedToHead old bits x y)).1) zero_le_one
    rw [one_mul] at product
    have j0 := (mass_interval (law) (fun ω => retainedAt old bits ω x ∧ retainedToHead old bits x y ω)).1
    have p0 := mul_nonneg ((mass_interval (law) (retainedAt old bits · x)).1) ((mass_interval (law) (retainedToHead old bits x y)).1)
    exact abs_le.mpr ⟨by linarith only [j0,product],by linarith only [p0,overlaps]⟩
  have perSource (u : Fin n) :
      |(law).mass (fun ω => retainedAt old bits ω x ∧ retainedToHead old bits u y ω) -
        (law).mass (retainedAt old bits · x)*(law).mass (retainedToHead old bits u y)| ≤
        ρ*δ+(if u = x then ρ else 0) := by
    by_cases same : u = x
    · subst u
      exact oneSite.trans (by simpa only [if_true] using
        (show ρ ≤ ρ*δ+ρ from le_add_of_nonneg_left (mul_nonneg ρ0 δ0)))
    · simpa only [δ,if_neg same,add_zero] using
        live_against_head_source_abs_error old bits nonempty timePositive (Ne.symm same) y degree ρ0 marginal
  have exceptional : (∑ u ∈ H, if u = x then ρ else 0) ≤ ρ := by
    rw [Finset.sum_ite_eq']
    split <;> simp [ρ0]
  have card : (H.card:ℝ) ≤ D := by exact_mod_cast (neighbors_card G y).trans_le (degree y)
  rw [split,headUsed_mass_split old bits nonempty timePositive y,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ H, |(law).mass (fun ω => retainedAt old bits ω x ∧ retainedToHead old bits u y ω) -
        (law).mass (retainedAt old bits · x)*(law).mass (retainedToHead old bits u y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ H, (ρ*δ+(if u = x then ρ else 0)) := Finset.sum_le_sum (fun u _ => perSource u)
    _ ≤ (D:ℝ)*(ρ*δ)+ρ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right card (mul_nonneg ρ0 δ0)) exceptional
    _ = _ := by unfold δ; ring

/-- Taking both complements gives the Section 5 comparison of failure
at a vertex and an empty virtual head. -/
theorem failure_empty_joint_error (x y : Fin n) (degree : ∀ w, G.degree w ≤ D) {ρ : ℝ}
    (ρ0 : 0 ≤ ρ) (marginal : ∀ w, 1/((crossingHeads G bits w).length:ℝ) ≤ ρ) :
    |(law).mass (fun ω => ¬ retainedAt old bits ω x ∧ ¬ headUsed old bits ω y) -
      (law).mass (fun ω => ¬ retainedAt old bits ω x)*(law).mass (fun ω => ¬ headUsed old bits ω y)| ≤
        ρ+(D:ℝ)*ρ*(8*ρ+8*(D:ℝ)*ρ^2) := by
  have compl (p : ((v : Fin n) → RawDraw G bits M v) → Prop) :
      (law).mass (fun ω => ¬ p ω) = 1-(law).mass p := by
    rw [proposalLaw_mass_eq_toReal,proposalLaw_mass_eq_toReal]
    exact real_mass_compl _ _
  have both :
      (fun ω : (v : Fin n) → RawDraw G bits M v => ¬ retainedAt old bits ω x ∧ ¬ headUsed old bits ω y) =
        fun ω => ¬ (retainedAt old bits ω x ∨ headUsed old bits ω y) := by
    funext ω
    exact propext not_or.symm
  rw [both,compl,compl,compl,mass_union_eq_add_sub_inter]
  let a := (law).mass (retainedAt old bits · x)
  let b := (law).mass (headUsed old bits · y)
  let ab := (law).mass (fun ω => retainedAt old bits ω x ∧ headUsed old bits ω y)
  change |1-(a+b-ab)-(1-a)*(1-b)| ≤ _
  rw [show 1-(a+b-ab)-(1-a)*(1-b) = ab-a*b by ring]
  exact retainedAt_headUsed_joint_error old bits nonempty timePositive x y degree ρ0 marginal

end
end WeakTotalColoring.VirtualColoring
