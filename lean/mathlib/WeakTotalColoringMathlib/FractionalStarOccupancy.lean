import WeakTotalColoringMathlib.StarArcWeightBounds
import WeakTotalColoringMathlib.StarTrialRates

namespace WeakTotalColoring.StarSegmentation.StarArcSystem

universe u
variable {V : Type u} {G : Graph V} [Fintype V] {D : Nat}
variable {old : EdgeColoring G (Fin (D+1))} {missing : V → Fin (D+1)}

noncomputable section
open scoped Classical BigOperators

def targetOccupancy (old : EdgeColoring G (Fin (D+1))) (reserve : Finset (Fin (D+1))) (x : V) : Rat :=
  (D : Rat)/(ordinaryNeighbors old reserve x).card

theorem targetOccupancy_bounds (reserve : Finset (Fin (D+1))) (regular : G.Regular D)
    (D0 : 0 < D) (few : (reserve.card : Rat) ≤ (D : Rat)/10000) (x : V) :
    1 ≤ targetOccupancy old reserve x ∧
      targetOccupancy old reserve x ≤ (D : Rat)/((D : Rat)-(reserve.card : Rat)) ∧
      (D : Rat)/((D : Rat)-(reserve.card : Rat)) ≤ 2 := by
  have posD : 0 < (D : Rat) := by exact_mod_cast D0
  have positive : 0 < (D : Rat)-(reserve.card : Rat) := by linarith
  have bounded : reserve.card ≤ D := by
    exact_mod_cast (show (reserve.card : Rat) ≤ (D : Rat) by linarith)
  have ordinary := ordinaryNeighbors_count_bounds old reserve regular x
  have lower : (D : Rat)-(reserve.card : Rat) ≤ ((ordinaryNeighbors old reserve x).card : Rat) := by
    rw [← Nat.cast_sub bounded]
    exact_mod_cast ordinary.1
  have upper : ((ordinaryNeighbors old reserve x).card : Rat) ≤ D := by
    have b := Finset.card_le_card (Finset.filter_subset (OrdinaryPosition old (· ∉ reserve) x) (neighborSet G x))
    rw [neighborSet_card, regular] at b
    exact_mod_cast b
  have ordinaryPos := positive.trans_le lower
  unfold targetOccupancy
  refine ⟨(le_div_iff₀ ordinaryPos).mpr (by simpa using upper), ?_, ?_⟩
  · exact div_le_div_of_nonneg_left posD.le positive lower
  · apply (div_le_iff₀ positive).mpr
    linarith

theorem ordinary_centers_eq (reserve : Finset (Fin (D+1))) (x : V) :
    Finset.univ.filter (fun v => OrdinaryPosition old (· ∉ reserve) v x) = ordinaryNeighbors old reserve x := by
  ext v
  simp only [ordinaryNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborSet]
  rw [ordinaryPosition_symm old _ v x]
  exact ⟨fun h => ⟨h.choose,h⟩, And.right⟩

variable (reserve : Finset (Fin (D+1))) (d : StarArcSystem old missing (· ∉ reserve))
variable (regular : G.Regular D) (D0 : 0 < D) (few : (reserve.card : Rat) ≤ (D : Rat)/10000)

include regular D0 few in
theorem targetOccupancy_ge_base (x : V) :
    (99:Rat)/100 ≤ targetOccupancy old reserve x :=
  (by norm_num : (99:Rat)/100 ≤ 1).trans (targetOccupancy_bounds (old := old) reserve regular D0 few x).1

def fractionalStars : WeightedStars old missing d.operationCount :=
  d.weightedStars (99/100) (targetOccupancy old reserve) (by norm_num)
    (targetOccupancy_ge_base (old := old) reserve regular D0 few)

theorem fractionalStars_atPosition (v x : V) (adjacent : G.Adj v x) :
    (d.fractionalStars reserve regular D0 few).positionWeight v x =
      if OrdinaryPosition old (· ∉ reserve) v x then targetOccupancy old reserve x else (99:Rat)/100 :=
  d.weightedStars_positionWeight (99/100) (targetOccupancy old reserve) (by norm_num)
    (targetOccupancy_ge_base (old := old) reserve regular D0 few) v x adjacent

theorem fractionalStars_offEdge {v x : V} (nonedge : ¬ G.Adj v x) :
    (d.fractionalStars reserve regular D0 few).positionWeight v x = 0 :=
  d.weightedStars_positionWeight_zero (99/100) (targetOccupancy old reserve) (by norm_num)
    (targetOccupancy_ge_base (old := old) reserve regular D0 few) nonedge

theorem fractionalStars_positionWeight (v x : V) :
    (d.fractionalStars reserve regular D0 few).positionWeight v x ≤ 2 :=
  d.weightedStars_positionWeight_le (99/100) (targetOccupancy old reserve) (by norm_num)
    (targetOccupancy_ge_base (old := old) reserve regular D0 few)
    (fun y => (targetOccupancy_bounds (old := old) reserve regular D0 few y).2.1.trans
      (targetOccupancy_bounds (old := old) reserve regular D0 few y).2.2) v x

theorem fractionalStars_target_iff (i : Fin d.operationCount)
    (j : Fin ((d.fractionalStars reserve regular D0 few).operations i).size) :
    let op := (d.fractionalStars reserve regular D0 few).operations i
    op.isTarget j ↔ OrdinaryPosition old (· ∉ reserve) op.center (op.leaf j) := by
  let op := (d.fractionalStars reserve regular D0 few).operations i
  have h := d.weightedStars_target_is_ordinary (99/100) (targetOccupancy old reserve) (by norm_num)
    (targetOccupancy_ge_base (old := old) reserve regular D0 few) i j
  change op.isTarget j ↔ _ at h
  exact h.trans ⟨fun good => ⟨op.leaf_adj j, good⟩, fun ⟨_, good⟩ => good⟩

theorem fractionalStars_totalTarget (x : V) :
    let family := d.fractionalStars reserve regular D0 few
    ((family.host.incident (family.targetSlot x)).map family.weight).sum = (D : Rat) := by
  let family := d.fractionalStars reserve regular D0 few
  change ((family.host.incident (family.targetSlot x)).map family.weight).sum = _
  rw [family.targetWeight_eq_position_sum (OrdinaryPosition old (· ∉ reserve))
    (d.fractionalStars_target_iff reserve regular D0 few), ordinary_centers_eq]
  let mass := targetOccupancy old reserve x
  calc
    _ = ∑ _v ∈ ordinaryNeighbors old reserve x, mass := by
      apply Finset.sum_congr rfl
      intro v hv
      have here := (Finset.mem_filter.mp hv).2
      have opposite := (ordinaryPosition_symm old (· ∉ reserve) x v).mp here
      have e := d.fractionalStars_atPosition reserve regular D0 few v x opposite.choose
      exact e.trans (if_pos opposite)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have positive : 0 < (targetOccupancy old reserve x : Rat) :=
        zero_lt_one.trans_le (targetOccupancy_bounds (old := old) reserve regular D0 few x).1
      have denom : ((ordinaryNeighbors old reserve x).card : Rat) ≠ 0 := by
        intro zero
        simp [targetOccupancy, zero] at positive
      dsimp [mass,targetOccupancy]
      field_simp

theorem fractionalStars_auxiliary_le (x : V) :
    (d.fractionalStars reserve regular D0 few).auxiliaryLeafWeight x ≤ (99:Rat)/100*reserve.card := by
  let family := d.fractionalStars reserve regular D0 few
  change family.auxiliaryLeafWeight x ≤ _
  rw [family.auxiliaryWeight_eq_position_sum (OrdinaryPosition old (· ∉ reserve))
    (d.fractionalStars_target_iff reserve regular D0 few)]
  let good := reserveNeighbors old reserve x
  have subset : good ⊆ Finset.univ.filter (fun v => ¬ OrdinaryPosition old (· ∉ reserve) v x) := by
    intro v hv
    have miss := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun atLeaf =>
      miss ((ordinaryPosition_symm old _ v x).mp atLeaf)⟩
  have restrict :
      (∑ v ∈ good, family.positionWeight v x) =
      ∑ v ∈ Finset.univ.filter (fun v => ¬ OrdinaryPosition old (· ∉ reserve) v x), family.positionWeight v x := by
    apply Finset.sum_subset subset
    intro v listed excluded
    have nonedge : ¬ G.Adj v x := by
      intro edge
      have noOrd := (Finset.mem_filter.mp listed).2
      exact excluded (Finset.mem_filter.mpr ⟨(mem_neighborSet G x v).mpr (G.adj_symm edge),
        fun h => noOrd ((ordinaryPosition_symm old _ x v).mp h)⟩)
    exact d.fractionalStars_offEdge reserve regular D0 few nonedge
  rw [← restrict]
  calc
    _ = ∑ _v ∈ good, (99:Rat)/100 := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨edge, noOrd⟩ := Finset.mem_filter.mp hv
      have adjacent := G.adj_symm ((mem_neighborSet G x v).mp edge)
      exact (d.fractionalStars_atPosition reserve regular D0 few v x adjacent).trans
        (if_neg (fun h => noOrd ((ordinaryPosition_symm old _ v x).mp h)))
    _ = ((good.card : Nat) : Rat)*((99:Rat)/100) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (_ : Rat) ((99:Rat)/100)]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (ordinaryNeighbors_count_bounds old reserve regular x).2.2) (by norm_num)

theorem fractionalStars_centerOccupancy_le (v : V) :
    let family := d.fractionalStars reserve regular D0 few
    family.arcCenterWeight v + family.pathCenterWeight v ≤
      (D : Rat)+(D : Rat)/((D : Rat)-(reserve.card : Rat))+(99:Rat)/100*reserve.card := by
  let family := d.fractionalStars reserve regular D0 few
  let ratio := (D : Rat)/((D : Rat)-(reserve.card : Rat))
  have posD : 0 < (D : Rat) := by exact_mod_cast D0
  have denom : 0 < (D : Rat)-(reserve.card : Rat) := by linarith
  have ratio0 : 0 < ratio := div_pos posD denom
  have enough : reserve.card ≤ D+1 := by
    exact_mod_cast (show (reserve.card : Rat) ≤ ((D+1 : Nat) : Rat) by push_cast; linarith)
  change family.arcCenterWeight v + family.pathCenterWeight v ≤ _
  rw [← family.sum_positionWeight_at_center]
  have restrict : (∑ x : V, family.positionWeight v x) =
      ∑ x ∈ neighborSet G v, family.positionWeight v x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ outside
    exact d.fractionalStars_offEdge reserve regular D0 few (fun h => outside ((mem_neighborSet G v x).mpr h))
  rw [restrict, ← Finset.sum_filter_add_sum_filter_not (neighborSet G v)
    (OrdinaryPosition old (· ∉ reserve) v) (family.positionWeight v)]
  change (∑ x ∈ ordinaryNeighbors old reserve v, family.positionWeight v x) +
    (∑ x ∈ reserveNeighbors old reserve v, family.positionWeight v x) ≤ (D : Rat)+ratio+(99:Rat)/100*reserve.card
  have ordinarySum : (∑ x ∈ ordinaryNeighbors old reserve v, family.positionWeight v x) ≤ (D : Rat)+ratio := by
    have card : ((ordinaryNeighbors old reserve v).card : Rat) ≤ (D : Rat)+1-(reserve.card : Rat) := by
      rw [← Nat.cast_one (R := Rat), ← Nat.cast_add, ← Nat.cast_sub enough]
      exact_mod_cast (ordinaryNeighbors_count_bounds old reserve regular v).2.1
    calc
      _ ≤ ∑ _x ∈ ordinaryNeighbors old reserve v, ratio := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨atNeighbor, ordinaryAt⟩ := Finset.mem_filter.mp hx
        have e : family.positionWeight v x = _ :=
          d.fractionalStars_atPosition reserve regular D0 few v x ((mem_neighborSet G v x).mp atNeighbor)
        rw [e, if_pos ordinaryAt]
        exact (targetOccupancy_bounds (old := old) reserve regular D0 few x).2.1
      _ = ((ordinaryNeighbors old reserve v).card : Rat)*ratio := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((D : Rat)+1-(reserve.card : Rat))*ratio := mul_le_mul_of_nonneg_right card ratio0.le
      _ = _ := by
        dsimp [ratio]
        field_simp
        ring
  have reserveSum : (∑ x ∈ reserveNeighbors old reserve v, family.positionWeight v x) ≤
      (99:Rat)/100*reserve.card := by
    calc
      _ = ∑ _x ∈ reserveNeighbors old reserve v, (99:Rat)/100 := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨atNeighbor, noOrd⟩ := Finset.mem_filter.mp hx
        exact (d.fractionalStars_atPosition reserve regular D0 few v x ((mem_neighborSet G v x).mp atNeighbor)).trans
          (if_neg noOrd)
      _ = ((99:Rat)/100)*((reserveNeighbors old reserve v).card : Rat) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (ordinaryNeighbors_count_bounds old reserve regular v).2.2) (by norm_num)
  exact add_le_add ordinarySum reserveSum

end
end WeakTotalColoring.StarSegmentation.StarArcSystem
