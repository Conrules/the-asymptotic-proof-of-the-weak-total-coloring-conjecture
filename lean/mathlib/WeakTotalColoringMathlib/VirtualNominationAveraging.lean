import WeakTotalColoringMathlib.VirtualRetentionCoupling

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
  (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "law" => proposalLaw bits nonempty timePositive
local notation "weight" => nominationWeight bits nonempty timePositive
local notation "live" => liveNomination old bits

private abbrev RawSample (G : Graph (Fin n)) (bits : Fin n → Bool) (M : ℕ) :=
  (w : Fin n) → RawDraw G bits M w

local notation "Sample" => RawSample G bits M

/-- Absolute covariance of two events under the virtual proposal law. -/
def jointError (event test : Sample → Prop) : ℝ :=
  |(law).mass (fun ω => event ω ∧ test ω)-(law).mass event*(law).mass test|

theorem jointError_le_mass (event test : Sample → Prop) :
    jointError bits nonempty timePositive event test ≤ (law).mass test := by
  unfold jointError
  have h := (law).mass_mono_of_event_imp (first := fun ω => event ω ∧ test ω) (fun _ h => h.2)
  have wt := mass_interval (law) test
  have prod := mul_le_mul_of_nonneg_right (mass_interval (law) event).2 wt.1
  rw [one_mul] at prod
  exact abs_le.mpr ⟨by linarith only [prod,(mass_interval (law) (fun ω => event ω ∧ test ω)).1],
    by linarith only [h,mul_nonneg (mass_interval (law) event).1 wt.1]⟩

theorem jointError_compl_right (event test : Sample → Prop) :
    jointError bits nonempty timePositive event (fun ω => ¬ test ω) =
      jointError bits nonempty timePositive event test := by
  have comp : (law).mass (fun ω => ¬ test ω) = 1-(law).mass test := by
    rw [proposalLaw_mass_eq_toReal,proposalLaw_mass_eq_toReal,real_mass_compl]
  have split : (law).mass event =
      (law).mass (fun ω => event ω ∧ ¬ test ω) + (law).mass (fun ω => event ω ∧ test ω) := by
    have part : event = (fun ω => (event ω ∧ ¬ test ω) ∨ (event ω ∧ test ω)) := by
      funext ω
      apply propext
      tauto
    calc
      _ = (law).mass (fun ω => (event ω ∧ ¬ test ω) ∨ (event ω ∧ test ω)) := congrArg (law).mass part
      _ = _ := real_mass_disjoint_add _ _ _ (fun _ h k => h.2 k.2)
  unfold jointError
  rw [comp,show (law).mass (fun ω => event ω ∧ ¬ test ω) =
    (law).mass event-(law).mass (fun ω => event ω ∧ test ω) by linarith only [split]]
  rw [show (law).mass event - (law).mass (fun ω => event ω ∧ test ω) - (law).mass event*(1-(law).mass test) =
    -((law).mass (fun ω => event ω ∧ test ω)-(law).mass event*(law).mass test) by ring,abs_neg]

theorem jointError_comm (event test : Sample → Prop) :
    jointError bits nonempty timePositive event test = jointError bits nonempty timePositive test event := by
  simp only [jointError,and_comm,mul_comm]

theorem nominationWeight_sum_eq_mass {x : Fin n} (S : Finset (RawDraw G bits M x)) :
    (∑ a ∈ S, weight a) = (trial x).toReal.mass (fun a => a ∈ S) := by
  refine Eq.trans ?_ ((trial x).toReal.mass_eq_sum_by_value id S (fun a => a ∈ S) (fun _ h => h)).symm
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (trial x).toReal.mass
  funext b
  exact propext ⟨fun eq => ⟨eq,eq.symm ▸ ha⟩,And.left⟩

variable (event : ((w : Fin n) → RawDraw G bits M w) → Prop) (c : Fin (D+1)) {ρ δ : ℝ}

/-- At most one proposal color per site is exceptional when averaging
over the retained proposal at that site. -/
theorem jointError_retainedAt_le (x : Fin n) (δ0 : 0 ≤ δ)
    (marginal : 1/((crossingHeads G bits x).length : ℝ) ≤ ρ)
    (separated : ∀ a : RawDraw G bits M x, drawnColor old bits x a ≠ c →
      jointError bits nonempty timePositive event (live a) ≤ weight a*δ) :
    jointError bits nonempty timePositive event (retainedAt old bits · x) ≤ δ+ρ := by
  let bad (a : RawDraw G bits M x) := drawnColor old bits x a = c
  let exceptions := Finset.univ.filter bad
  have small : (∑ a ∈ exceptions, weight a) ≤ ρ := by
    rw [nominationWeight_sum_eq_mass]
    exact ((trial x).toReal.mass_mono_of_event_imp (fun a ha => (Finset.mem_filter.mp ha).2)).trans
      ((rowTrial_color_mass_le old bits nonempty timePositive x c).trans marginal)
  have split : (law).mass (retainedAt old bits · x) = ∑ a : RawDraw G bits M x, (law).mass (live a) := by
    simpa only [true_and] using retainedAt_mass_split old bits nonempty timePositive x (fun _ => True)
  unfold jointError
  rw [split,retainedAt_mass_split old bits nonempty timePositive x event,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : RawDraw G bits M x, jointError bits nonempty timePositive event (live a) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : RawDraw G bits M x, (weight a*δ + if bad a then weight a else 0) := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      by_cases hit : bad a
      · rw [if_pos hit]
        exact ((jointError_le_mass bits nonempty timePositive event (live a)).trans
          (liveNomination_mass_le_weight old bits nonempty timePositive a)).trans
            (le_add_of_nonneg_left (mul_nonneg (mass_interval (trial x).toReal _).1 δ0))
      · simpa only [if_neg hit,add_zero] using separated a hit
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_nominationWeight,one_mul,← Finset.sum_filter]
      exact add_le_add le_rfl small

/-- The prescribed head is used by a source in the given set. -/
def headUsedFrom (S : Finset (Fin n)) (y : Fin n) (ω : Sample) : Prop :=
  ∃ u ∈ S, retainedToHead old bits u y ω

theorem headUsedFrom_neighbors (y : Fin n) :
    headUsedFrom (M := M) old bits (neighbors G y) y = (fun ω => headUsed old bits ω y) := by
  funext ω
  apply propext
  constructor
  · rintro ⟨u,_,h⟩
    exact ⟨u,h⟩
  · rintro ⟨u,head,keep⟩
    have edge : G.Adj u y := head ▸ (drawnCell old bits u (ω u)).1
    exact ⟨u,(mem_neighbors G y u).mpr (G.adj_symm edge),head,keep⟩

theorem headUsedFrom_mass_split (S : Finset (Fin n)) (y : Fin n) :
    (law).mass (fun ω => event ω ∧ headUsedFrom old bits S y ω) =
      ∑ u ∈ S, (law).mass (fun ω => event ω ∧ retainedToHead old bits u y ω) := by
  have e : (fun ω => event ω ∧ headUsedFrom old bits S y ω) =
      fun ω => ∃ u ∈ S, event ω ∧ retainedToHead old bits u y ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨h,u,hu,keep⟩
      exact ⟨u,hu,h,keep⟩
    · rintro ⟨u,hu,h,keep⟩
      exact ⟨h,u,hu,keep⟩
  rw [e]
  apply real_mass_union_unique
  intro ω u v _ _ hu hv
  exact (proposalsOf old bits ω).retains_distinct_heads _ (proposalsOf_noTie old bits ω) hu.2.2 hv.2.2
    (hu.2.1.trans hv.2.1.symm)

/-- For a fixed head, at most one row can propose the exceptional
color. Additional explicitly exceptional rows are charged separately. -/
theorem jointError_headUsedFrom_le (S excluded : Finset (Fin n)) (y : Fin n) (δ0 : 0 ≤ δ) (ρ0 : 0 ≤ ρ)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)
    (separated : ∀ {w : Fin n} (a : RawDraw G bits M w), w ∉ excluded → drawnColor old bits w a ≠ c →
      jointError bits nonempty timePositive event (live a) ≤ weight a*δ) :
    jointError bits nonempty timePositive event (headUsedFrom old bits S y) ≤
      ((excluded.card:ℝ)+1)*ρ+(S.card:ℝ)*ρ*δ := by
  let bad (u : Fin n) := u ∈ excluded ∨ old.HeadCell u c y
  let colorSites := Finset.univ.filter (fun u => old.HeadCell u c y)
  have one : colorSites.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    exact old.headCell_unique_row (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have sub : S.filter bad ⊆ excluded ∪ colorSites := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with left | right
    · exact Finset.mem_union_left _ left
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,right⟩)
  have few : ((S.filter bad).card:ℝ) ≤ (excluded.card:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left one _))
  have exceptional : (∑ u ∈ S, if bad u then ρ else 0) ≤ ((excluded.card:ℝ)+1)*ρ := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right few ρ0
  have site (u : Fin n) :
      jointError bits nonempty timePositive event (retainedToHead old bits u y) ≤ ρ*δ+(if bad u then ρ else 0) := by
    by_cases hb : bad u
    · rw [if_pos hb]
      have mass : (law).mass (retainedToHead old bits u y) ≤ ρ := by
        refine ((law).mass_mono_of_event_imp (second := fun ω => drawnHead bits u (ω u) = y) (fun _ h => h.1)).trans ?_
        rw [proposalLaw_coordinate_mass bits nonempty timePositive u (fun a => drawnHead bits u a = y)]
        exact (rowTrial_head_mass_le bits nonempty timePositive u y).trans (marginal u)
      exact ((jointError_le_mass bits nonempty timePositive event _).trans mass).trans
        (le_add_of_nonneg_left (mul_nonneg ρ0 δ0))
    · rw [if_neg hb,add_zero]
      have split : (law).mass (retainedToHead old bits u y) =
          ∑ a ∈ headNominations (M := M) bits u y, (law).mass (live a) := by
        simpa only [true_and] using retainedToHead_mass_split old bits nonempty timePositive u y (fun _ => True)
      unfold jointError
      rw [split,retainedToHead_mass_split old bits nonempty timePositive u y event,Finset.mul_sum,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ a ∈ headNominations (M := M) bits u y, jointError bits nonempty timePositive event (live a) :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ headNominations (M := M) bits u y, weight a*δ := by
          refine Finset.sum_le_sum (fun a ha => separated a (fun h => hb (.inl h)) (fun same => hb (.inr ?_)))
          simpa only [same,(mem_headNominations bits a).mp ha] using drawnCell old bits u a
        _ ≤ _ := by
          rw [← Finset.sum_mul,sum_headNominationWeight]
          exact mul_le_mul_of_nonneg_right ((rowTrial_head_mass_le bits nonempty timePositive u y).trans (marginal u)) δ0
  have split : (law).mass (headUsedFrom old bits S y) =
      ∑ u ∈ S, (law).mass (retainedToHead old bits u y) := by
    simpa only [true_and] using headUsedFrom_mass_split old bits nonempty timePositive (fun _ => True) S y
  unfold jointError
  rw [split,headUsedFrom_mass_split old bits nonempty timePositive event S y,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ S, jointError bits nonempty timePositive event (retainedToHead old bits u y) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, (ρ*δ+(if bad u then ρ else 0)) := Finset.sum_le_sum (fun u _ => site u)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      nlinarith only [exceptional]

end
end WeakTotalColoring.VirtualColoring
