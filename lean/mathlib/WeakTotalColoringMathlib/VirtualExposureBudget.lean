import WeakTotalColoringMathlib.VirtualExposureCore
import WeakTotalColoringMathlib.FiniteResampling
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open AdaptiveExposure FiniteProbability GraphFinsets
set_option maxHeartbeats 700000

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
variable (bits : Fin n → Bool) {domain : Fin n → Type u}
variable (raw : (i : Fin n) → domain i → RawDraw G bits M i)
variable (trials : Trials domain)

def headQuery (y i : Fin n) (a : domain i) : Bool :=
  decide (drawnHead bits i (raw i a) = y)

def colorQuery (x : Fin n) (c : Fin (D+1)) (i : Fin n) (a : domain i) : Bool :=
  decide (G.Adj x i ∧ drawnColor old bits i (raw i a) = c)

theorem mass_decide_exists_le {Ω I : Type*} (law : FiniteProbability Ω)
    (s : Finset I) (test : I → Ω → Bool) (decider : ∀ a, Decidable (∃ i ∈ s, test i a = true)) :
    law.mass (fun a => @decide (∃ i ∈ s, test i a = true) (decider a)) ≤
      ∑ i ∈ s, law.mass (test i) := by
  have same : (fun a => @decide (∃ i ∈ s, test i a = true) (decider a)) =
      fun a => @decide (∃ i ∈ s, test i a = true) Finset.decidableExistsAndFinsetCoe := by
    funext a
    exact Bool.eq_iff_iff.mpr
      ((@decide_eq_true_iff _ (decider a)).trans (@decide_eq_true_iff _ Finset.decidableExistsAndFinsetCoe).symm)
  refine (le_of_eq (congrArg law.mass same)).trans ?_
  exact mass_exists_bool_finset_le law s test

variable {bound : Nat} {ρ : Rat}

theorem sum_masked_mass_le {domain : Fin n → Type u} (trials : Trials domain)
    (scope : Finset (Fin n)) (test : (i : Fin n) → domain i → Bool)
    (sites : scope.card ≤ bound) (rho0 : 0 ≤ ρ)
    (outside : ∀ i, i ∉ scope → test i = fun _ => false)
    (inside : ∀ i ∈ scope, (trials i).mass (test i) ≤ ρ) :
    (∑ i, (trials i).mass (test i)) ≤ (bound : Rat)*ρ := by
  have restricted : (∑ i ∈ scope, (trials i).mass (test i)) =
      ∑ i, (trials i).mass (test i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [outside i hi,mass_const,Bool.false_eq_true,if_false]
  rw [← restricted]
  refine (Finset.sum_le_sum inside).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sites) rho0

theorem headQuery_mass_sum_le (y : Fin n) (degree : G.degree y ≤ bound)
    (rho0 : 0 ≤ ρ)
    (marginal : ∀ i, (trials i).mass (headQuery bits raw y i) ≤ ρ) :
    (∑ i, (trials i).mass (headQuery bits raw y i)) ≤ (bound : Rat)*ρ := by
  apply sum_masked_mass_le trials (neighbors G y) (headQuery bits raw y)
    ((neighbors_card G y).trans_le degree) rho0 _ (fun i _ => marginal i)
  intro i absent
  funext a
  apply decide_eq_false
  intro hit
  have edge := ((mem_crossingHeads bits i _).mp (drawnHead_mem bits i (raw i a))).1
  exact absent ((mem_neighbors G y i).mpr (G.adj_symm (hit ▸ edge)))

theorem colorQuery_mass_sum_le (x : Fin n) (c : Fin (D+1)) (degree : G.degree x ≤ bound)
    (rho0 : 0 ≤ ρ)
    (marginal : ∀ i, (trials i).mass (fun a => decide (drawnColor old bits i (raw i a) = c)) ≤ ρ) :
    (∑ i, (trials i).mass (colorQuery old bits raw x c i)) ≤ (bound : Rat)*ρ := by
  apply sum_masked_mass_le trials (neighbors G x) (colorQuery old bits raw x c)
    ((neighbors_card G x).trans_le degree) rho0
  · intro i absent
    funext a
    exact decide_eq_false (fun hit => absent ((mem_neighbors G x i).mpr hit.1))
  · intro i _
    refine ((trials i).mass_mono (b := fun a => decide (drawnColor old bits i (raw i a) = c)) ?_).trans
      (marginal i)
    intro a hit
    exact decide_eq_true (of_decide_eq_true hit).2

variable (design : ExposureDesign n D)
variable (degree : ∀ x, G.degree x ≤ bound) (rho0 : 0 ≤ ρ)
variable (headMarginal : ∀ i y, (trials i).mass (headQuery bits raw y i) ≤ ρ)
variable (colorMarginal : ∀ i c, (trials i).mass (fun a => decide (drawnColor old bits i (raw i a) = c)) ≤ ρ)

include degree rho0 headMarginal colorMarginal

/-- There are at most as many possible query sites for a fixed head or
color request as the graph's degree bound. -/
theorem ExposureDesign.primary_mass_sum_le :
    (∑ i, (trials i).mass (design.primaryTest old bits raw i)) ≤
      (design.direct.card : Rat) + ((design.heads.card : Rat)+(design.colors.card : Rat))*((bound : Rat)*ρ) := by
  have atSite (i : Fin n) :
      (trials i).mass (design.primaryTest old bits raw i) ≤
        (if i ∈ design.direct then (1 : Rat) else 0) +
        (∑ y ∈ design.heads, (trials i).mass (headQuery bits raw y i)) +
        (∑ e ∈ design.colors, (trials i).mass (colorQuery old bits raw e.1 e.2 i)) := by
    let direct (_ : domain i) := decide (i ∈ design.direct)
    let heads (a : domain i) := decide (∃ y ∈ design.heads, headQuery bits raw y i a = true)
    let colors (a : domain i) := decide (∃ e ∈ design.colors, colorQuery old bits raw e.1 e.2 i a = true)
    have split : (trials i).mass (design.primaryTest old bits raw i) ≤
        (trials i).mass (fun a => (direct a || heads a) || colors a) := by
      apply (trials i).mass_mono
      intro a hit
      have tests : design.Primary old bits raw i a := of_decide_eq_true hit
      obtain h | h | h := tests
      · simp [direct,h]
      · have hitHead : heads a = true := decide_eq_true ⟨_,h,decide_eq_true rfl⟩
        simp [hitHead]
      · have hitColor : colors a = true := by
          obtain ⟨e,listed,adj,label⟩ := h
          exact decide_eq_true ⟨e,listed,decide_eq_true ⟨adj,label⟩⟩
        simp [hitColor]
    calc
      _ ≤ (trials i).mass (fun a => (direct a || heads a) || colors a) := split
      _ ≤ (trials i).mass (direct) + (trials i).mass (heads) + (trials i).mass (colors) :=
        ((trials i).mass_or_le (fun a => direct a || heads a) colors).trans
          (add_le_add ((trials i).mass_or_le direct heads) le_rfl)
      _ ≤ _ := by
        have dc : (trials i).mass direct = if i ∈ design.direct then 1 else 0 := by
          simp only [direct,mass_const,decide_eq_true_eq]
        rw [dc]
        exact add_le_add (add_le_add le_rfl (mass_decide_exists_le (trials i) design.heads
          (fun y => headQuery bits raw y i) _)) (mass_decide_exists_le (trials i) design.colors
          (fun e => colorQuery old bits raw e.1 e.2 i) _)
  have hMass : (∑ i : Fin n, ∑ y ∈ design.heads, (trials i).mass (headQuery bits raw y i)) ≤
      (design.heads.card : Rat)*((bound : Rat)*ρ) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun y _ =>
      headQuery_mass_sum_le bits raw trials y (degree y) rho0 (fun i => headMarginal i y)).trans
      (by simp)
  have cMass : (∑ i : Fin n, ∑ e ∈ design.colors, (trials i).mass (colorQuery old bits raw e.1 e.2 i)) ≤
      (design.colors.card : Rat)*((bound : Rat)*ρ) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun e _ =>
      colorQuery_mass_sum_le old bits raw trials e.1 e.2 (degree e.1) rho0
        (fun i => colorMarginal i e.2)).trans (by simp)
  have directSum : (∑ i : Fin n, if i ∈ design.direct then (1 : Rat) else 0) = (design.direct.card : Rat) := by
    have allMem : (Finset.univ.filter (fun i => i ∈ design.direct)) = design.direct := by
      ext i
      simp
    rw [← Finset.sum_filter,allMem]
    simp
  refine (Finset.sum_le_sum fun i _ => atSite i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,directSum,add_mul]
  linarith only [hMass,cMass]

omit design in
theorem competition_mass_sum_le (selected : Finset (Fin n)) (a : Outcome domain) :
    (∑ i, (trials i).mass (competitionTest old bits raw selected a i)) ≤
      (selected.card : Rat)*(2*(bound : Rat)*ρ) := by
  let test (i j : Fin n) (t : domain i) :=
    colorQuery old bits raw j (drawnColor old bits j (raw j (a j))) i t ||
      headQuery bits raw (drawnHead bits j (raw j (a j))) i t
  have atSite (i : Fin n) :
      (trials i).mass (competitionTest old bits raw selected a i) ≤ ∑ j ∈ selected, (trials i).mass (test i j) := by
    refine ((trials i).mass_mono (b := fun t => decide (∃ j ∈ selected,test i j t = true)) ?_).trans
      (mass_decide_exists_le (trials i) selected (test i) _)
    intro t hit
    have tests : ∃ j ∈ selected,
        (G.Adj j i ∧ drawnColor old bits j (raw j (a j)) = drawnColor old bits i (raw i t)) ∨
        (j ≠ i ∧ drawnHead bits j (raw j (a j)) = drawnHead bits i (raw i t)) :=
      of_decide_eq_true hit
    obtain ⟨j,listed,⟨adj,label⟩ | ⟨_,head⟩⟩ := tests
    · exact decide_eq_true ⟨j,listed,Bool.or_eq_true_iff.mpr (.inl (decide_eq_true ⟨adj,label.symm⟩))⟩
    · exact decide_eq_true ⟨j,listed,Bool.or_eq_true_iff.mpr (.inr (decide_eq_true head.symm))⟩
  have each (j : Fin n) : (∑ i, (trials i).mass (test i j)) ≤ 2*(bound : Rat)*ρ := by
    have boundAt (i : Fin n) := (trials i).mass_or_le
      (colorQuery old bits raw j (drawnColor old bits j (raw j (a j))) i)
      (headQuery bits raw (drawnHead bits j (raw j (a j))) i)
    refine (Finset.sum_le_sum fun i _ => boundAt i).trans ?_
    rw [Finset.sum_add_distrib]
    have heads := headQuery_mass_sum_le bits raw trials _ (degree (drawnHead bits j (raw j (a j))))
      rho0 (fun i => headMarginal i _)
    have colors := colorQuery_mass_sum_le old bits raw trials j (drawnColor old bits j (raw j (a j)))
      (degree j) rho0 (fun i => colorMarginal i (drawnColor old bits j (raw j (a j))))
    linarith only [heads,colors]
  refine (Finset.sum_le_sum fun i _ => atSite i).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ => each j).trans (by simp)

end
end WeakTotalColoring.VirtualColoring
