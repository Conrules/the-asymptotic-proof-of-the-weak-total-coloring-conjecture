import WeakTotalColoringMathlib.VirtualJointNominations

namespace WeakTotalColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability

namespace RealFiniteProbability

theorem mass_eq_sum_by_value {Ω A : Type*} (Q : RealFiniteProbability Ω) (value : Ω → A)
    (indices : Finset A) (event : Ω → Prop) (covered : ∀ ω, event ω → value ω ∈ indices) :
    Q.mass event = ∑ i ∈ indices, Q.mass (fun ω => value ω = i ∧ event ω) := by
  have partition : event = fun ω => ∃ i ∈ indices, value ω = i ∧ event ω := by
    funext ω
    exact propext ⟨fun h => ⟨value ω,covered _ h,rfl,h⟩,fun h => h.choose_spec.2.2⟩
  exact (congrArg Q.mass partition).trans (real_mass_union_unique Q indices (fun i ω => value ω = i ∧ event ω)
    (fun ω i j _ _ hi hj => hi.1.symm.trans hj.1))

end RealFiniteProbability

namespace VirtualColoring
open RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "law" => proposalLaw bits nonempty timePositive
local notation "weight" => nominationWeight bits nonempty timePositive
local notation "live" => liveNomination old bits

def headNominations (x y : Fin n) : Finset (RawDraw G bits M x) :=
  Finset.univ.filter (fun a => drawnHead bits x a = y)

theorem mem_headNominations {x y : Fin n} (a : RawDraw G bits M x) :
    a ∈ headNominations (M := M) bits x y ↔ drawnHead bits x a = y := by
  simp only [headNominations,Finset.mem_filter,Finset.mem_univ,true_and]

theorem sum_nominationWeight (x : Fin n) :
    (∑ a : RawDraw G bits M x, weight a) = 1 := by
  have h := (trial x).toReal.mass_eq_sum_by_value id Finset.univ (fun _ => True) (fun a _ => Finset.mem_univ (id a))
  simpa only [id,and_true,nominationWeight,real_mass_true] using h.symm

theorem sum_headNominationWeight (x y : Fin n) :
    (∑ a ∈ headNominations (M := M) bits x y, weight a) =
      (trial x).toReal.mass (fun a => drawnHead bits x a = y) := by
  rw [(trial x).toReal.mass_eq_sum_by_value id (headNominations (M := M) bits x y) _
    (fun a h => (mem_headNominations bits a).mpr h)]
  apply Finset.sum_congr rfl
  intro a ha
  have h : drawnHead bits x a = y := (mem_headNominations bits a).mp ha
  unfold nominationWeight
  apply congrArg (trial x).toReal.mass
  funext b
  exact propext ⟨fun eq => ⟨eq,eq.symm ▸ h⟩,And.left⟩

theorem rowTrial_color_mass_le (x : Fin n) (c : Fin (D+1)) :
    (trial x).toReal.mass (fun a => drawnColor old bits x a = c) ≤ 1/((crossingHeads G bits x).length:ℝ) := by
  by_cases chosen : ∃ a : RawDraw G bits M x, drawnColor old bits x a = c
  · obtain ⟨a,ha⟩ := chosen
    apply le_trans ((trial x).toReal.mass_mono_of_event_imp (second := fun b => drawnHead bits x b = drawnHead bits x a) ?_)
      (rowTrial_head_mass_le bits nonempty timePositive x (drawnHead bits x a))
    intro b hb
    exact old.headCell_unique_head ((hb.trans ha.symm) ▸ drawnCell old bits x b) (drawnCell old bits x a)
  · have eq : (fun a : RawDraw G bits M x => drawnColor old bits x a = c) = fun _ => False := by
      funext a
      exact propext ⟨fun h => chosen ⟨a,h⟩,False.elim⟩
    rw [eq,real_mass_false]
    positivity

def retainedToHead (x y : Fin n) (ω : (v : Fin n) → RawDraw G bits M v) : Prop :=
  drawnHead bits x (ω x) = y ∧ retainedAt old bits ω x

theorem retainedToHead_mass_split (x y : Fin n) (event : ((v : Fin n) → RawDraw G bits M v) → Prop) :
    (law).mass (fun ω => event ω ∧ retainedToHead old bits x y ω) =
      ∑ a ∈ headNominations (M := M) bits x y, (law).mass (fun ω => event ω ∧ live a ω) := by
  rw [(law).mass_eq_sum_by_value (fun ω => ω x) (headNominations (M := M) bits x y) _
    (fun ω h => (mem_headNominations bits (ω x)).mpr h.2.1)]
  apply Finset.sum_congr rfl
  intro a ha
  have h : drawnHead bits x a = y := (mem_headNominations bits a).mp ha
  apply congrArg (law).mass
  funext ω
  apply propext
  constructor
  · rintro ⟨matchA,good,_,ret⟩
    exact ⟨good,matchA,ret⟩
  · rintro ⟨good,matchA,ret⟩
    exact ⟨matchA,good,matchA.symm ▸ h,ret⟩

theorem headUsed_mass_split (y : Fin n) (event : ((v : Fin n) → RawDraw G bits M v) → Prop) :
    (law).mass (fun ω => event ω ∧ headUsed old bits ω y) =
      ∑ u ∈ neighbors G y, (law).mass (fun ω => event ω ∧ retainedToHead old bits u y ω) := by
  have layout : (fun ω => event ω ∧ headUsed old bits ω y) =
      fun ω => ∃ u ∈ neighbors G y, event ω ∧ retainedToHead old bits u y ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨success,u,head,liveU⟩
      have adj : G.Adj u y := head ▸ (drawnCell old bits u (ω u)).1
      exact ⟨u,(mem_neighbors G y u).mpr (G.adj_symm adj),success,head,liveU⟩
    · rintro ⟨u,_,success,head,kept⟩
      exact ⟨success,u,head,kept⟩
  rw [layout]
  apply real_mass_union_unique
  intro ω u v _ _ hu hv
  exact (proposalsOf old bits ω).retains_distinct_heads _ (proposalsOf_noTie old bits ω) hu.2.2 hv.2.2
    (hu.2.1.trans hv.2.1.symm)

end VirtualColoring
end
end WeakTotalColoring
