import WeakTotalColoringMathlib.StarArcSampling
import WeakTotalColoringMathlib.FractionalStarRoles
import WeakTotalColoring.MissingColor

namespace WeakTotalColoring.MissingColorStats

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {D : Nat}
variable {old : EdgeColoring G (Fin (D+1))} {missing : V → Fin (D+1)} {active : V → Finset V}

noncomputable section
open scoped Classical BigOperators
open StarSegmentation StarSegmentation.StarArcSystem

abbrev ArcOutcome (G : Graph V) (missing : V → Fin (D+1)) (active : V → Finset V) :=
  (i : Fin (arcTrialCount G missing)) → ArcTrial G missing active i

def SelectedAt (ω : ArcOutcome G missing active) (v x : V) : Prop :=
  ∃ i, (arcTrialKey G missing i).val.1=v ∧ (ω i).val=x

theorem selectedAt_info {ω : ArcOutcome G missing active} {v x : V} (sel : SelectedAt ω v x) :
    G.Adj v x ∧ missing x ≠ missing v := by
  obtain ⟨i, center, tail⟩ := sel
  have info := arcTrialLeaves_eligible G missing active i _ (ω i).property
  have available := (mem_availableColors G missing _ _).mp (arcTrialKey G missing i).property
  have different : missing (ω i).val ≠ missing (arcTrialKey G missing i).val.1 := by
    rw [info.2]
    exact available.1
  exact ⟨center ▸ tail ▸ info.1, center ▸ tail ▸ different⟩

theorem selectedAt_unique_for_color {ω : ArcOutcome G missing active} {v x y : V}
    (hx : SelectedAt ω v x) (hy : SelectedAt ω v y) (color : missing x = missing y) : x = y := by
  obtain ⟨i, ci, vi⟩ := hx
  obtain ⟨j, cj, vj⟩ := hy
  have xi := (arcTrialLeaves_eligible G missing active i _ (ω i).property).2
  have yj := (arcTrialLeaves_eligible G missing active j _ (ω j).property).2
  rw [vi] at xi
  rw [vj] at yj
  have same : i = j := (arcTrialKey G missing).injective
    (Subtype.ext (Prod.ext (ci.trans cj.symm) (xi.symm.trans (color.trans yj))))
  exact vi.symm.trans (same.symm ▸ vj)

private def arcHead (old : EdgeColoring G (Fin (D+1))) (v : V) (color : Fin (D+1))
    (present : ¬ old.IsMissing v color) : StarNeighbor G v :=
  let h := old.unique_neighbor_of_not_missing present
  ⟨h.choose, h.choose_spec.choose⟩

omit [Fintype V] [DecidableEq V] in
private theorem arcHead_color (old : EdgeColoring G (Fin (D+1))) (v : V) (color : Fin (D+1))
    (present : ¬ old.IsMissing v color) :
    old.color v (arcHead old v color present).val (arcHead old v color present).property = color :=
  (old.unique_neighbor_of_not_missing present).choose_spec.choose_spec.1

variable (reserve : Finset (Fin (D+1))) (ω : ArcOutcome G missing active)
variable (present : ∀ v c, c ≠ missing v → ¬ old.IsMissing v c)

def sampledNext (v : V) (x : StarNeighbor G v) : Option (StarNeighbor G v) :=
  if h : SelectedAt ω v x.val ∧ old.color v x.val x.property ∉ reserve then
    some (arcHead old v (missing x.val) (present v _ (selectedAt_info h.1).2))
  else none

theorem sampledNext_isSome_iff (v : V) (x : StarNeighbor G v) :
    (∃ y, sampledNext (old := old) reserve ω present v x = some y) ↔
      SelectedAt ω v x.val ∧ old.color v x.val x.property ∉ reserve := by
  unfold sampledNext
  split <;> simp_all

theorem sampledNext_legal (v : V) (x y : StarNeighbor G v)
    (hit : sampledNext (old := old) reserve ω present v x = some y) :
    SelectedAt ω v x.val ∧ old.color v y.val y.property = missing x.val ∧
      old.color v x.val x.property ∉ reserve := by
  unfold sampledNext at hit
  split at hit
  · rename_i good
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨good.1,arcHead_color _ _ _ _,good.2⟩
  · cases hit

def sampledArcSystem : StarArcSystem old missing (· ∉ reserve) where
  next := sampledNext reserve ω present
  injective v := by
    intro a b z ha hb
    have first := sampledNext_legal reserve ω present v a z ha
    have second := sampledNext_legal reserve ω present v b z hb
    exact Subtype.ext (selectedAt_unique_for_color first.1 second.1 (first.2.1.symm.trans second.2.1))
  legal v := by
    intro a b hit
    exact (sampledNext_legal reserve ω present v a b hit).2

theorem sampledArcSystem_hasArcAt (v x : V) :
    (sampledArcSystem (old := old) reserve ω present).HasArcAt v x ↔
      SelectedAt ω v x ∧ OrdinaryPosition old (· ∉ reserve) v x := by
  constructor
  · rintro ⟨adj,y,arc⟩
    have details := sampledNext_legal reserve ω present v ⟨x,adj⟩ y arc
    exact ⟨details.1, adj, details.2.2⟩
  · rintro ⟨sel,adj,ord⟩
    exact ⟨adj, (sampledNext_isSome_iff reserve ω present v ⟨x,adj⟩).mpr ⟨sel,ord⟩⟩

def sampleTailForColor (v : V) (c : {c // c ∈ availableColors G missing v}) : V :=
  (ω ((arcTrialKey G missing).symm ⟨(v,c.val),c.property⟩)).val

theorem sampleTailForColor_spec (v : V) (c : {c // c ∈ availableColors G missing v}) :
    SelectedAt ω v (sampleTailForColor ω v c) ∧ missing (sampleTailForColor ω v c)=c.val := by
  let key : AvailableArcKey G missing := ⟨(v,c.val),c.property⟩
  let i := (arcTrialKey G missing).symm key
  have atKey : arcTrialKey G missing i = key := Equiv.apply_symm_apply _ _
  refine ⟨⟨i, congrArg (fun k => k.val.1) atKey, rfl⟩, ?_⟩
  exact (arcTrialLeaves_eligible G missing active i _ (ω i).property).2.trans
    (congrArg (fun k => k.val.2) atKey)

theorem selectedAt_tails_card (v : V) :
    ((Finset.univ : Finset V).filter (SelectedAt ω v)).card = (availableColors G missing v).card := by
  let f := sampleTailForColor ω v
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext ((sampleTailForColor_spec ω v a).2.symm.trans
      ((congrArg missing eq).trans (sampleTailForColor_spec ω v b).2))
  have asImage : (Finset.univ : Finset {c // c ∈ availableColors G missing v}).image f =
      (Finset.univ : Finset V).filter (SelectedAt ω v) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c,rfl⟩
      exact (sampleTailForColor_spec ω v c).1
    · rintro ⟨i,center,leaf⟩
      let key := arcTrialKey G missing i
      let c : {c // c ∈ availableColors G missing v} := ⟨key.val.2, center ▸ key.property⟩
      have eq : (⟨(v,c.val),c.property⟩ : AvailableArcKey G missing) = key :=
        Subtype.ext (Prod.ext center.symm rfl)
      have idx : (arcTrialKey G missing).symm (⟨(v,c.val),c.property⟩ : AvailableArcKey G missing) = i :=
        (congrArg (arcTrialKey G missing).symm eq).trans (Equiv.symm_apply_apply _ _)
      refine ⟨c,?_⟩
      change (ω ((arcTrialKey G missing).symm ⟨(v,c.val),c.property⟩)).val=x
      rwa [idx]
  rw [← asImage, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]

theorem sampledArcSystem_tail_loss (regular : G.Regular D) (x : V) :
    chosenTailCount G missing active x ω ≤
      ((sampledArcSystem (old := old) reserve ω present).arcCenters x).card+reserve.card := by
  let d := sampledArcSystem (old := old) reserve ω present
  let original := (Finset.univ : Finset V).filter (fun v => SelectedAt ω v x)
  have whereLost : original ⊆ d.arcCenters x ∪ reserveNeighbors old reserve x := by
    intro v hv
    have selected := (Finset.mem_filter.mp hv).2
    by_cases ordinary : OrdinaryPosition old (· ∉ reserve) v x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sampledArcSystem_hasArcAt reserve ω present v x).mpr ⟨selected,ordinary⟩⟩)
    · have edge := (selectedAt_info selected).1
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_neighborSet G x v).mpr (G.adj_symm edge),
        fun h => ordinary ((ordinaryPosition_symm old _ x v).mp h)⟩)
  change chosenTailCount G missing active x ω ≤ (d.arcCenters x).card+reserve.card
  rw [chosenTailCount_centerSet]
  have asSet : original =
      (Finset.univ : Finset V).filter (fun v => ∃ i, (arcTrialKey G missing i).val.1=v ∧ (ω i).val=x) := by
    apply Finset.ext
    intro y
    constructor
    · intro yIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp yIn).2⟩
    · intro yIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp yIn).2⟩
  rw [← asSet]
  exact (Finset.card_le_card whereLost).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (ordinaryNeighbors_count_bounds old reserve regular x).2.2 _))

theorem sampledArcSystem_center_loss (regular : G.Regular D) (v : V) :
    (availableColors G missing v).card ≤
      ((sampledArcSystem (old := old) reserve ω present).arcTails v).card+reserve.card := by
  let d := sampledArcSystem (old := old) reserve ω present
  let original := (Finset.univ : Finset V).filter (SelectedAt ω v)
  have whereLost : original ⊆ d.arcTails v ∪ reserveNeighbors old reserve v := by
    intro x hx
    have selected := (Finset.mem_filter.mp hx).2
    by_cases ordinary : OrdinaryPosition old (· ∉ reserve) v x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sampledArcSystem_hasArcAt reserve ω present v x).mpr ⟨selected,ordinary⟩⟩)
    · have edge := (selectedAt_info selected).1
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_neighborSet G v x).mpr edge, ordinary⟩)
  rw [← selectedAt_tails_card ω v]
  change original.card ≤ _
  exact (Finset.card_le_card whereLost).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (ordinaryNeighbors_count_bounds old reserve regular v).2.2 _))

theorem sampledArcSystem_weight_lower (regular : G.Regular D)
    (few : (reserve.card : Rat) ≤ (D : Rat)/10000)
    (tailGood : ∀ x, tailWeight G missing active x-(0.0002:Rat)*(D : Rat) ≤
      (99:Rat)/100*(chosenTailCount G missing active x ω : Rat))
    (original : ∀ x, (1.01079:Rat)*(D : Rat) ≤
      tailWeight G missing active x + centerWeight G missing active x)
    (x : V) :
    let d := sampledArcSystem (old := old) reserve ω present
    (1.010392:Rat)*(D : Rat) ≤ ((d.arcCenters x).card+(d.arcTails x).card : Nat)*(99:Rat)/100 := by
  let d := sampledArcSystem (old := old) reserve ω present
  have tailBound : (chosenTailCount G missing active x ω : Rat) ≤ ((d.arcCenters x).card : Rat)+reserve.card := by
    exact_mod_cast sampledArcSystem_tail_loss reserve ω present regular x
  have centerBound : ((availableColors G missing x).card : Rat) ≤ ((d.arcTails x).card : Rat)+reserve.card := by
    exact_mod_cast sampledArcSystem_center_loss reserve ω present regular x
  have first := mul_le_mul_of_nonneg_left tailBound (by norm_num : (0:Rat) ≤ 99/100)
  have second := mul_le_mul_of_nonneg_left centerBound (by norm_num : (0:Rat) ≤ 99/100)
  have start := original x
  rw [centerWeight_eq_available] at start
  change (1.010392:Rat)*(D : Rat) ≤ ((d.arcCenters x).card+(d.arcTails x).card : Nat)*(99:Rat)/100
  push_cast
  linarith only [tailGood x, first, second, start, few]

include present in
/-- The weighted-star construction after the old-coloring estimates.
It samples one tail per available color, prunes reserve-colored tails,
cuts the components and fills the ordinary positions. -/
theorem exists_weighted_stars_of_arc_weights (regular : G.Regular D) (large : 10000 ≤ D)
    (few : (reserve.card : Rat) ≤ (D : Rat)/10000)
    (small : 4*(1/(D : Rat)^4)*(((D^2 : Nat) : Rat)+1) ≤ 1)
    (tail : Real.exp (-((D : ℝ)/100000000)) ≤ 1/(D : ℝ)^4)
    (original : ∀ x, (1.01079:Rat)*(D : Rat) ≤
      tailWeight G missing active x + centerWeight G missing active x) :
    ∃ (n : Nat) (family : WeightedStars old missing n) (trials : StarRoleTrials V),
      (∀ v x, family.positionWeight v x ≤ 2) ∧
      (∀ x b, ((family.targetRow x b).map family.weight).sum = trials.roleRate x b*(D : Rat)) ∧
      (∀ x, ((family.host.incident (family.sharedSlot x)).map family.weight).sum ≤
        (trials.roleProbability x-(8:Rat)/1000)*(D : Rat)) ∧
      ∀ i (j : Fin (family.operations i).size), ¬ ((family.operations i).labelAt j).2 ∈ reserve ↔
        (family.operations i).isTarget j := by
  obtain ⟨picked, tailGood⟩ := exists_good_tail_sample G missing active D regular small tail
  let d := sampledArcSystem (old := old) reserve picked present
  have enough := sampledArcSystem_weight_lower reserve picked present regular few tailGood original
  obtain ⟨trials, positions, targets, shared, sides⟩ :=
    exists_fractional_star_trials reserve d regular large few enough
  exact ⟨d.operationCount, d.fractionalStars reserve regular (Nat.lt_of_lt_of_le (by decide) large) few,
    trials, positions, targets, shared, sides⟩

end
end WeakTotalColoring.MissingColorStats
