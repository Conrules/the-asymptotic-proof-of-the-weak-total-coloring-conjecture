import WeakTotalColoringMathlib.MissingColorArcWeights
import WeakTotalColoringMathlib.IndependentIndicatorCount
import WeakTotalColoringMathlib.DegreeScales
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace WeakTotalColoring.MissingColorStats

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C]

noncomputable section
open scoped Classical BigOperators
open FiniteProbability GraphFinsets

variable (G : Graph V) (missing : V → C) (active : V → Finset V)

abbrev AvailableArcKey := {p : V × C // p.2 ∈ availableColors G missing p.1}

abbrev arcTrialCount := Fintype.card (AvailableArcKey G missing)

def arcTrialKey : Fin (arcTrialCount G missing) ≃ AvailableArcKey G missing :=
  (Fintype.equivFin _).symm

def arcTrialLeaves (i : Fin (arcTrialCount G missing)) : Finset V :=
  let key := arcTrialKey G missing i
  chosenLeaves G missing active key.val.1 key.val.2

abbrev ArcTrial (i : Fin (arcTrialCount G missing)) := {x // x ∈ arcTrialLeaves G missing active i}

theorem arcTrialLeaves_nonempty (i : Fin (arcTrialCount G missing)) :
    (arcTrialLeaves G missing active i).Nonempty := by
  let key := arcTrialKey G missing i
  exact chosenLeaves_nonempty G missing active key.val.1 key.val.2
    ((mem_availableColors G missing _ _).mp key.property).2

theorem arcTrialLeaves_eligible (i : Fin (arcTrialCount G missing)) (x : V)
    (atLeaf : x ∈ arcTrialLeaves G missing active i) :
    G.Adj (arcTrialKey G missing i).val.1 x ∧ missing x = (arcTrialKey G missing i).val.2 := by
  exact (mem_matchingLeaves G missing (arcTrialKey G missing i).val.1 x _).mp
    (chosenLeaves_subset G missing active _ _ atLeaf)

def sampleArcTail (i : Fin (arcTrialCount G missing)) : FiniteProbability (ArcTrial G missing active i) :=
  let P := arcTrialLeaves G missing active i
  let e := Fintype.equivFin (ArcTrial G missing active i)
  let positive : 0 < P.card := Finset.card_pos.mpr (arcTrialLeaves_nonempty G missing active i)
  let positive' : 0 < Fintype.card (ArcTrial G missing active i) := by
    rw [Fintype.card_coe]
    exact positive
  (uniformFin _ positive').map e.symm

def observesTail (x : V) (i : Fin (arcTrialCount G missing))
    (a : ArcTrial G missing active i) : Bool :=
  decide (a.val=x)

theorem sampleArcTail_mass (i : Fin (arcTrialCount G missing)) (x : V) :
    (sampleArcTail G missing active i).mass (observesTail G missing active x i) =
      if x ∈ arcTrialLeaves G missing active i then (1:Rat)/((arcTrialLeaves G missing active i).card : Rat) else 0 := by
  let P := arcTrialLeaves G missing active i
  let e := Fintype.equivFin (ArcTrial G missing active i)
  unfold sampleArcTail
  rw [FiniteProbability.mass_map]
  by_cases chosen : x ∈ P
  · have event : (fun j => observesTail G missing active x i (e.symm j)) =
      fun j => decide (j = e ⟨x,chosen⟩) := by
      funext j
      apply decide_eq_decide.mpr
      constructor
      · intro eq
        exact (e.apply_symm_apply j).symm.trans (congrArg e (Subtype.ext eq))
      · rintro rfl
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x,chosen⟩)
    rw [event, uniformFin_mass_eq, Fintype.card_coe, if_pos chosen]
  · have event : (fun j => observesTail G missing active x i (e.symm j)) = fun _ => false := by
      funext j
      have different : (e.symm j).val ≠ x := fun eq => chosen (eq ▸ (e.symm j).property)
      exact decide_eq_false different
    rw [event, FiniteProbability.mass_const, if_neg chosen]
    rfl

def tailSites (x : V) : Finset (Fin (arcTrialCount G missing)) :=
  Finset.univ.filter (fun i => x ∈ arcTrialLeaves G missing active i)

def eligibleCenters (x : V) : Finset V :=
  Finset.univ.filter (fun v => missing x ≠ missing v ∧ x ∈ chosenLeaves G missing active v (missing x))

theorem image_tailSites (x : V) :
    (tailSites G missing active x).image (fun i => (arcTrialKey G missing i).val.1) =
      eligibleCenters G missing active x := by
  ext v
  simp only [Finset.mem_image, tailSites, eligibleCenters, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, atLeaf, rfl⟩
    have source := arcTrialLeaves_eligible G missing active i x atLeaf
    refine ⟨?_, ?_⟩
    · rw [source.2]
      exact ((mem_availableColors G missing _ _).mp (arcTrialKey G missing i).property).1
    · rw [source.2]
      exact atLeaf
  · rintro ⟨different, atLeaf⟩
    have available : missing x ∈ availableColors G missing v := (mem_availableColors G missing _ _).mpr
      ⟨different, ⟨x, chosenLeaves_subset G missing active _ _ atLeaf⟩⟩
    let k : AvailableArcKey G missing := ⟨(v,missing x), available⟩
    let i := (arcTrialKey G missing).symm k
    have eq : arcTrialKey G missing i = k := Equiv.apply_symm_apply _ _
    have weight : x ∈ arcTrialLeaves G missing active i := by
      unfold arcTrialLeaves
      simpa [eq, k] using atLeaf
    exact ⟨i, weight, congrArg (fun a => a.val.1) eq⟩

theorem tailSites_center_injective (x : V) :
    Set.InjOn (fun i => (arcTrialKey G missing i).val.1) (tailSites G missing active x) := by
  intro i hi j hj eq
  have ii := (arcTrialLeaves_eligible G missing active i x (Finset.mem_filter.mp hi).2).2
  have jj := (arcTrialLeaves_eligible G missing active j x (Finset.mem_filter.mp hj).2).2
  exact (arcTrialKey G missing).injective (Subtype.ext (Prod.ext eq (ii.symm.trans jj)))

omit [Fintype C] in
theorem eligibleCenters_subset_neighbors (x : V) :
    eligibleCenters G missing active x ⊆ neighbors G x := by
  intro v present
  have leaf := (Finset.mem_filter.mp present).2.2
  have edge := ((mem_matchingLeaves G missing v x _).mp (chosenLeaves_subset G missing active _ _ leaf)).1
  exact (mem_neighbors G x v).mpr (G.adj_symm edge)

theorem tailSites_card_le (x : V) : (tailSites G missing active x).card ≤ G.degree x := by
  rw [← Finset.card_image_of_injOn (tailSites_center_injective G missing active x), image_tailSites]
  exact (Finset.card_le_card (eligibleCenters_subset_neighbors G missing active x)).trans_eq (neighbors_card G x)

theorem tailSites_mean (x : V) :
    (∑ i ∈ tailSites G missing active x, (sampleArcTail G missing active i).mass (observesTail G missing active x i)) =
      ∑ v ∈ G.vertices.toFinset, unitArcWeight G missing active v x := by
  let center := fun i => (arcTrialKey G missing i).val.1
  calc
    _ = ∑ i ∈ tailSites G missing active x, unitArcWeight G missing active (center i) x := by
      apply Finset.sum_congr rfl
      intro i hi
      have atLeaf := (Finset.mem_filter.mp hi).2
      have color := (arcTrialLeaves_eligible G missing active i x atLeaf).2
      have different : missing x ≠ missing (center i) := by
        rw [color]
        exact ((mem_availableColors G missing _ _).mp (arcTrialKey G missing i).property).1
      rw [sampleArcTail_mass, if_pos atLeaf, unitArcWeight]
      have equal : chosenLeaves G missing active (center i) (missing x) = arcTrialLeaves G missing active i := by
        rw [color]
        rfl
      have chosen : x ∈ chosenLeaves G missing active (center i) (missing x) := equal.symm ▸ atLeaf
      rw [if_pos ⟨different,chosen⟩, equal]
    _ = ∑ v ∈ eligibleCenters G missing active x, unitArcWeight G missing active v x := by
      rw [← image_tailSites, Finset.sum_image (tailSites_center_injective G missing active x)]
    _ = _ := by
      apply Finset.sum_subset (fun v _ => List.mem_toFinset.mpr (G.mem_vertices v))
      intro v _ no
      have unavailable : ¬ (missing x ≠ missing v ∧ x ∈ chosenLeaves G missing active v (missing x)) :=
        fun hit => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)
      simp [unitArcWeight, unavailable]

def chosenTailCount (x : V) (ω : (i : Fin (arcTrialCount G missing)) → ArcTrial G missing active i) : Nat :=
  ((tailSites G missing active x).filter (fun i => observesTail G missing active x i (ω i) = true)).card

theorem chosenTailCount_centerSet (x : V) (ω : (i : Fin (arcTrialCount G missing)) → ArcTrial G missing active i) :
    chosenTailCount G missing active x ω =
      ((Finset.univ : Finset V).filter (fun v => ∃ i, (arcTrialKey G missing i).val.1=v ∧ (ω i).val=x)).card := by
  let row := (tailSites G missing active x).filter (fun i => observesTail G missing active x i (ω i) = true)
  have result : row.image (fun i => (arcTrialKey G missing i).val.1) =
      Finset.univ.filter (fun v => ∃ i, (arcTrialKey G missing i).val.1=v ∧ (ω i).val=x) := by
    ext v
    simp [row, tailSites, Finset.mem_image, observesTail]
    constructor
    · rintro ⟨i, ⟨_,leaf⟩, center⟩
      exact ⟨i,center,leaf⟩
    · rintro ⟨i, center, leaf⟩
      exact ⟨i, ⟨leaf ▸ (ω i).property, leaf⟩, center⟩
  unfold chosenTailCount
  change row.card = _
  rw [← result, Finset.card_image_of_injOn ((tailSites_center_injective G missing active x).mono (Finset.filter_subset _ _))]

theorem exists_arc_sampling_threshold : ∃ D₀ : Nat, 10000 ≤ D₀ ∧ ∀ D ≥ D₀,
    Real.exp (-((D : ℝ)/100000000)) ≤ 1/(D : ℝ)^4 ∧
    4*(1/(D : Rat)^4)*(((D^2 : Nat) : Rat)+1) ≤ 1 := by
  obtain ⟨M, positive, growth⟩ := eventually_log2_succ_pow_le_degree
    (400000000 : ℝ) (by norm_num) 1
  refine ⟨max M 10000, Nat.le_max_right _ _, ?_⟩
  intro D large
  have m : M ≤ D := (Nat.le_max_left _ _).trans large
  have largeD : 10000 ≤ D := (Nat.le_max_right _ _).trans large
  have D0 : 0 < D := positive.trans_le m
  constructor
  · apply exp_neg_le_inverse_power_of_degree D0 4
    have margin := growth D m
    simp only [pow_one] at margin
    norm_num
    linarith only [margin]
  · have realD : (10000 : Rat) ≤ D := by exact_mod_cast largeD
    have ratD : 0 < (D : Rat) := by exact_mod_cast D0
    push_cast
    rw [show (4:Rat)*(1/(D:Rat)^4)*((D:Rat)^2+1) =
      (4*((D:Rat)^2+1))/(D:Rat)^4 by ring]
    apply (div_le_iff₀ (pow_pos ratD 4)).mpr
    have square : 8 ≤ (D : Rat)^2 := by nlinarith [sq_nonneg ((D : Rat)-10000)]
    have square1 : (1 : Rat) ≤ (D : Rat)^2 := by linarith
    have h := mul_le_mul_of_nonneg_right square (sq_nonneg (D : Rat))
    nlinarith only [h, square1]

theorem exists_good_tail_sample (D : Nat) (regular : G.Regular D)
    (small : 4*(1/(D : Rat)^4)*(((D^2 : Nat) : Rat)+1) ≤ 1)
    (tail : Real.exp (-((D : ℝ)/100000000)) ≤ 1/(D : ℝ)^4) :
    ∃ ω : (i : Fin (arcTrialCount G missing)) → ArcTrial G missing active i,
      ∀ x, tailWeight G missing active x-(0.0002:Rat)*(D : Rat) ≤
        (99:Rat)/100*(chosenTailCount G missing active x ω : Rat) := by
  let trial := sampleArcTail G missing active
  let bits := observesTail G missing active
  let sites := tailSites G missing active
  let acc := fun x => ∑ i ∈ sites x, (trial i).mass (bits x i)
  let event := fun x ω => decide ((chosenTailCount G missing active x ω : Rat) < acc x-(1:Rat)/5000*(D : Rat))
  let neighbors₂ := fun x => (neighbors G x).biUnion (neighbors G)
  let adjacent := fun x y => decide (y ∈ neighbors₂ x)
  let p : Rat := 1/(D : Rat)^4
  have degree (x : V) : (G.vertices.filter (adjacent x)).length ≤ D^2 := by
    have count := Finset.card_biUnion_le_card_mul (neighbors G x) (neighbors G) D
      (fun v _ => (neighbors_card G v).trans_le (regular v).le)
    rw [neighbors_card G x, regular x] at count
    have subset : (G.vertices.filter (adjacent x)).toFinset ⊆ neighbors₂ x := by
      intro y marked
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp marked)).2
    rw [← List.toFinset_card_of_nodup (G.vertices_nodup.filter _), pow_two]
    exact (Finset.card_le_card subset).trans count
  have read (x : V) : FiniteProbability.DependsOn (event x) (fun i => i ∈ sites x) := by
    intro a b agree
    have same :
        (sites x).filter (fun i => bits x i (a i)=true) =
          (sites x).filter (fun i => bits x i (b i)=true) := by
      apply Finset.filter_congr
      intro i hi
      rw [agree i hi]
    have counts := congrArg Finset.card same
    change chosenTailCount G missing active x a = chosenTailCount G missing active x b at counts
    simp [event, counts]
  have localDisjoint (x y : V) (no : adjacent x y=false) (i : Fin (arcTrialCount G missing))
      (one : i ∈ sites x) (two : i ∈ sites y) : False := by
    have bx := arcTrialLeaves_eligible G missing active i x (Finset.mem_filter.mp one).2
    have by' := arcTrialLeaves_eligible G missing active i y (Finset.mem_filter.mp two).2
    have near : y ∈ neighbors₂ x := Finset.mem_biUnion.mpr ⟨(arcTrialKey G missing i).val.1,
      (mem_neighbors G _ _).mpr (G.adj_symm bx.1), (mem_neighbors G _ _).mpr by'.1⟩
    have yes : adjacent x y=true := decide_eq_true near
    cases no.symm.trans yes
  have mass (x : V) : (independentTrials trial).mass (event x) ≤ p := by
    have qLe (i : Fin (arcTrialCount G missing)) : (trial i).mass (bits x i) ≤ 1 :=
      (trial i).mass_le_one _
    have bound : acc x ≤ (D : Rat) := calc
      _ ≤ ∑ _i ∈ sites x, (1 : Rat) := Finset.sum_le_sum (fun i _ => qLe i)
      _ = ((sites x).card : Rat) := by simp [nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast ((tailSites_card_le G missing active x).trans_eq (regular x))
    have mReal : (∑ i ∈ sites x, ((trial i).mass (bits x i) : ℝ)) ≤ (D : ℝ) := by
      exact_mod_cast bound
    have concentration := independent_indicator_count_lower_tail trial (bits x) (sites x)
      (show (0 : ℝ) ≤ 1/5000 by norm_num) mReal
    have realEvent : ((independentTrials trial).mass (event x) : ℝ) ≤ (p : ℝ) := by
      rw [← mass_toReal]
      apply (RealFiniteProbability.mass_mono_of_event_imp _ ?_).trans (concentration.trans ?_)
      · intro ω fail
        have h : (chosenTailCount G missing active x ω : Rat) < acc x-(1:Rat)/5000*(D : Rat) :=
          of_decide_eq_true fail
        have hReal : (chosenTailCount G missing active x ω : ℝ) <
            (acc x : ℝ) - ((1/5000:Rat) : ℝ)*(D : ℝ) := by exact_mod_cast h
        push_cast [acc] at hReal
        exact hReal.le
      · have eq : -((1/5000:ℝ)^2*(D : ℝ)/4) = -((D : ℝ)/100000000) := by ring
        rw [eq]
        simpa only [p, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast] using tail
    exact_mod_cast realEvent
  obtain ⟨ω, avoided⟩ := exists_avoiding_of_bounded_local_dependencies trial event G.vertices
    adjacent (fun x i => i ∈ sites x) p (D^2) G.vertices_nodup small
    (fun x _ => degree x) (fun x _ => read x)
    (fun x _ y _ _ no i ix iy => localDisjoint x y no i ix iy)
    (fun x _ => mass x)
  refine ⟨ω, ?_⟩
  intro x
  have good := avoided x (G.mem_vertices x)
  have h : acc x-(1:Rat)/5000*(D : Rat) ≤ chosenTailCount G missing active x ω :=
    le_of_not_gt (of_decide_eq_false good)
  change (∑ i ∈ sites x, (trial i).mass (bits x i))-(1:Rat)/5000*(D : Rat) ≤ _ at h
  rw [tailSites_mean G missing active x] at h
  unfold tailWeight
  have scaled := mul_le_mul_of_nonneg_left h (show (0:Rat) ≤ 99/100 by norm_num)
  have D0 : (0:Rat) ≤ D := by positivity
  linarith only [scaled,D0]

end
end WeakTotalColoring.MissingColorStats
