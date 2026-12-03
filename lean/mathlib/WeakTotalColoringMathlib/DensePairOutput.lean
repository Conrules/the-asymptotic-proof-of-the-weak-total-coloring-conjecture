import WeakTotalColoringMathlib.DensePairSelection
import WeakTotalColoringMathlib.DensePairLayoutFromMatching

namespace WeakTotalColoring.DenseAssignments.PairLayout

open PointChoices
open scoped Classical
noncomputable section

universe u w a
variable {V : Type u} {B : Type w} {U : Type a} [DecidableEq V] [Fintype U]
variable {G : Graph V} {D : Nat} {old : EdgeColoring G (Fin (D+1))}
variable (P : PairLayout G B U (Fin (D+1))) (earlier : Selection old) (lightCap initialLoss : Nat)
variable {s : U → Option (Fin (D+1))}
variable (valid : (P.plan old earlier lightCap initialLoss).Valid earlier s)

include valid in
theorem labelsInBlock_card_eq (complete : ∀ u, ∃ c, s u=some c) (b : B) :
    (P.labelsInBlock s b).card = (P.blockUnits b).card := by
  let label (u : U) := (complete u).choose
  have eq : P.labelsInBlock s b = (P.blockUnits b).image label := by
    ext c
    rw [labelsInBlock,mem_valuesIn,Finset.mem_image]
    exact exists_congr (fun u => and_congr_right fun _ => by rw [(complete u).choose_spec,Option.some.injEq])
  have inj : Set.InjOn label (P.blockUnits b : Set U) := by
    intro u hu v hv same
    by_contra ne
    have atB : P.owner u=P.owner v := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    exact (valid.pairwise ne (complete u).choose_spec (complete v).choose_spec).2 (.inl atB) same
  rw [eq,Finset.card_image_of_injOn inj]

include valid in
theorem labelsInBlock_disjoint (b : B) :
    Disjoint (P.labelsInBlock s b) (P.usedOrOmitted b) := by
  apply Finset.disjoint_left.mpr
  intro c used omitted
  obtain ⟨u,atB,picked⟩ := (mem_valuesIn _ _ _).mp used
  have same := (Finset.mem_filter.mp atB).2
  exact (valid.allowed u c picked).1.1 (same.symm ▸ omitted)

include valid in
theorem chosen_color_iff (x : V) (c : Fin (D+1)) :
    ((P.plan old earlier lightCap initialLoss).chosen earlier valid).colors.color x = some c ↔
      ∃ u, s u = some c ∧ x ∈ P.sources u := by
  rw [SelectionPlan.chosen_color]
  constructor
  · rintro ⟨u,d,picked,labeled⟩
    obtain ⟨source,rfl⟩ := (P.part_color old earlier lightCap initialLoss (valid.allowed u d picked).1 x c).mp labeled
    exact ⟨u,picked,source⟩
  · rintro ⟨u,picked,source⟩
    exact ⟨u,c,picked,(P.part_color old earlier lightCap initialLoss (valid.allowed u c picked).1 x c).mpr ⟨source,rfl⟩⟩

include valid in
theorem chosen_arc_iff (x z : V) :
    ((P.plan old earlier lightCap initialLoss).chosen earlier valid).HasArc x z ↔
      ∃ u c, s u = some c ∧ x ∈ P.sources u ∧ old.HeadCell x c z := by
  rw [SelectionPlan.chosen_arc]
  exact exists_congr fun u => exists_congr fun c => and_congr_right fun picked =>
    P.part_arc old earlier lightCap initialLoss (valid.allowed u c picked).1 x z

include valid in
theorem chosen_head_mem_usedHeads (b : B) (x z : V)
    (arc : ((P.plan old earlier lightCap initialLoss).chosen earlier valid).HasArc x z)
    (inside : z ∈ P.blocks b) : z ∈ P.usedHeads old s b := by
  obtain ⟨u,c,picked,source,cell⟩ := (P.chosen_arc_iff earlier lightCap initialLoss valid x z).mp arc
  have ok := (valid.allowed u c picked).1
  have atOwner := P.part_head_inside old earlier lightCap initialLoss ok
      ((P.part_arc old earlier lightCap initialLoss ok x z).mpr ⟨source,cell⟩)
  have same : P.owner u=b := by
    by_contra ne
    exact Finset.disjoint_left.mp (P.blocksApart ne) atOwner inside
  have atUnit : z ∈ P.localHeads old u c :=
    (mem_valuesIn _ _ _).mpr ⟨x,source,(NarrowCells.head_eq_some old (x,c) z).mpr cell⟩
  exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,by simpa [picked] using atUnit⟩

end
end WeakTotalColoring.DenseAssignments.PairLayout
