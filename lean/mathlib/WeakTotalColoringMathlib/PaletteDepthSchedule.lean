import WeakTotalColoringMathlib.PaletteAveraging
import WeakTotalColoringMathlib.PaletteDepthLayout

namespace WeakTotalColoring.PaletteGroups

noncomputable section
open scoped Classical BigOperators
open PaletteAveraging

variable {k : ℕ} {groups : PaletteGroups k} {d R : ℕ}

def parentIndex (p : groups.Parent d) :
    ↥(groups.parentPalette d p) ≃ Fin (groups.parentPalette d p).card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

def indexedChild (p : groups.Parent d) (b : Bool) : Finset (Fin (groups.parentPalette d p).card) :=
  Finset.univ.filter (fun i => ((parentIndex p).symm i).val ∈ groups.childPalette d p b)

theorem mem_indexedChild (p : groups.Parent d) (b : Bool) (i : Fin (groups.parentPalette d p).card) :
    i ∈ indexedChild p b ↔ ((parentIndex p).symm i).val ∈ groups.childPalette d p b := by
  simp [indexedChild]

theorem indexedChild_card (p : groups.Parent d) (b : Bool) : (indexedChild p b).card = (groups.childPalette d p b).card := by
  let identify (i : Fin (groups.parentPalette d p).card) := ((parentIndex p).symm i).val
  have inj : Function.Injective identify := by
    intro i j h
    exact (parentIndex p).symm.injective (Subtype.ext h)
  have hEq : (indexedChild p b).image identify = groups.childPalette d p b := by
    ext c
    constructor
    · intro hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      exact (mem_indexedChild p b i).mp hi
    · intro hc
      let site : ↥(groups.parentPalette d p) := ⟨c,groups.childPalette_subset d p b hc⟩
      refine Finset.mem_image.mpr ⟨parentIndex p site, (mem_indexedChild p b _).mpr ?_,?_⟩
      · rwa [Equiv.symm_apply_apply]
      · unfold identify
        rw [Equiv.symm_apply_apply]
  rw [← hEq, Finset.card_image_of_injective _ inj]

theorem indexedChild_true_iff (p : groups.Parent d) (i : Fin (groups.parentPalette d p).card) :
    i ∈ indexedChild p true ↔ i ∉ indexedChild p false := by
  rw [mem_indexedChild, mem_indexedChild]
  let c := (parentIndex p).symm i
  constructor
  · intro hF hT
    exact (Finset.disjoint_left.mp (groups.childPalettes_disjoint d p)) hT hF
  · intro h
    have hUnion : c.val ∈ groups.childPalette d p false ∪ groups.childPalette d p true := by
      rw [groups.childPalettes_union]
      exact c.property
    exact (Finset.mem_union.mp hUnion).resolve_left h

/-- Every parent palette has its own sequence of extreme-entry averages.
The corresponding Kempe rounds run in reverse order. -/
structure DepthAverages (groups : PaletteGroups k) (d R : ℕ) where
  rounds : ∀ p : groups.Parent d, List (Round (groups.parentPalette d p).card)
  length : ∀ p, (rounds p).length = R
  near : ∀ p (i : Fin (groups.parentPalette d p).card),
    |averageSchedule (rounds p) (fun j => if j ∈ indexedChild p false then 1 else 0) i -
      ((groups.childPalette d p false).card : Rat) / ((groups.parentPalette d p).card : Rat)| ≤
      1 / (2 : Rat) ^ R

def DepthAverages.choose (positive : ∀ p : groups.Parent d, 0 < (groups.parentPalette d p).card) :
    DepthAverages groups d R where
  rounds p := Classical.choose (exists_child_averaging_schedule (positive p) (indexedChild p false) R)
  length p := (Classical.choose_spec (exists_child_averaging_schedule (positive p) (indexedChild p false) R)).1
  near p i := by
    let chosen := Classical.choose (exists_child_averaging_schedule (positive p) (indexedChild p false) R)
    have h :
        |averageSchedule chosen (fun j => if j ∈ indexedChild p false then 1 else 0) i -
          ((indexedChild p false).card : Rat) / ((groups.parentPalette d p).card : Rat)| ≤ 1 / (2 : Rat)^R :=
      (Classical.choose_spec (exists_child_averaging_schedule (positive p) (indexedChild p false) R)).2 i
    rw [indexedChild_card] at h
    exact h

namespace DepthAverages

variable (plan : DepthAverages groups d R)

def roundAt (p : groups.Parent d) (t : ℕ) : Round (groups.parentPalette d p).card :=
  if h : t < (plan.rounds p).length then (plan.rounds p)[t] else ⟨Equiv.refl _, fun _ => rfl⟩

def localProbability (p : groups.Parent d) (t : ℕ) (b : Bool) (i : Fin (groups.parentPalette d p).card) : Rat :=
  let f := averageSchedule ((plan.rounds p).take t) (fun j => if j ∈ indexedChild p false then 1 else 0) i
  if b then 1 - f else f

def probability (t : ℕ) (b : Bool) (c : Fin k) : Rat :=
  plan.localProbability (groups.parentOf d c) t b (parentIndex (groups.parentOf d c) ⟨c,groups.mem_parentOf d c⟩)

def partner (t : ℕ) (c : Fin k) : Fin k :=
  let p := groups.parentOf d c
  ((parentIndex p).symm ((plan.roundAt p t).partner (parentIndex p ⟨c,groups.mem_parentOf d c⟩))).val

theorem partner_eq_local (t : ℕ) (p : groups.Parent d) (c : Fin k) (hc : c ∈ groups.parentPalette d p) :
    plan.partner t c = ((parentIndex p).symm ((plan.roundAt p t).partner (parentIndex p ⟨c,hc⟩))).val := by
  have h := (groups.mem_parentPalette d p c).mp hc
  subst p
  rfl

theorem partner_preserves_group (t : ℕ) (c : Fin k) : groups.parentOf d (plan.partner t c) = groups.parentOf d c := by
  apply (groups.mem_parentPalette d _ _).mp
  exact (((parentIndex (groups.parentOf d c)).symm _).property)

theorem partner_involutive (t : ℕ) : Function.Involutive (plan.partner t) := by
  intro c
  let p := groups.parentOf d c
  let i := parentIndex p ⟨c,groups.mem_parentOf d c⟩
  let result := (parentIndex p).symm ((plan.roundAt p t).partner i)
  have hResult : plan.partner t c = result.val := rfl
  rw [hResult, plan.partner_eq_local t p result.val result.property]
  change ((parentIndex p).symm ((plan.roundAt p t).partner
    ((parentIndex p) ((parentIndex p).symm ((plan.roundAt p t).partner i))))).val = c
  rw [Equiv.apply_symm_apply, (plan.roundAt p t).involutive i]
  unfold i
  rw [Equiv.symm_apply_apply]

theorem probability_eq_local (t : ℕ) (b : Bool) (p : groups.Parent d) (c : Fin k)
    (hc : c ∈ groups.parentPalette d p) :
    plan.probability t b c = plan.localProbability p t b (parentIndex p ⟨c,hc⟩) := by
  have h := (groups.mem_parentPalette d p c).mp hc
  subst p
  rfl

theorem probability_unit (t : ℕ) (b : Bool) (c : Fin k) :
    0 ≤ plan.probability t b c ∧ plan.probability t b c ≤ 1 := by
  let p := groups.parentOf d c
  let f (i : Fin (groups.parentPalette d p).card) : Rat := if i ∈ indexedChild p false then 1 else 0
  have h : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i
    unfold f
    split <;> norm_num
  have hu := averageSchedule_unit ((plan.rounds p).take t) f h (parentIndex p ⟨c,groups.mem_parentOf d c⟩)
  cases b
  · exact hu
  · change 0 ≤ 1 - _ ∧ 1 - _ ≤ 1
    constructor <;> linarith only [hu.1,hu.2]

theorem probability_zero (b : Bool) (c : Fin k) :
    plan.probability 0 b c = if c ∈ groups.childPalette d (groups.parentOf d c) b then 1 else 0 := by
  let p := groups.parentOf d c
  let i := parentIndex p ⟨c,groups.mem_parentOf d c⟩
  have h (b : Bool) : i ∈ indexedChild p b ↔ c ∈ groups.childPalette d p b := by
    rw [mem_indexedChild]
    unfold i
    rw [Equiv.symm_apply_apply]
  cases b
  · change (if i ∈ indexedChild p false then 1 else 0) = (if c ∈ groups.childPalette d p false then 1 else 0)
    by_cases he : i ∈ indexedChild p false
    · rw [if_pos he, if_pos ((h false).mp he)]
    · rw [if_neg he, if_neg (fun hx => he ((h false).mpr hx))]
  · change (1 : Rat) - (if i ∈ indexedChild p false then 1 else 0) =
      (if c ∈ groups.childPalette d p true then 1 else 0)
    by_cases he : i ∈ indexedChild p false
    · have hn : c ∉ groups.childPalette d p true := fun hT => ((indexedChild_true_iff p i).mp ((h true).mpr hT)) he
      norm_num [he,hn]
    · have hT : c ∈ groups.childPalette d p true := (h true).mp ((indexedChild_true_iff p i).mpr he)
      norm_num [he,hT]

private theorem averageSchedule_append {s : ℕ} (left right : List (Round s)) (f : Fin s → Rat) :
    averageSchedule (left ++ right) f = averageSchedule right (averageSchedule left f) := by
  induction left generalizing f with
  | nil => rfl
  | cons head rest ih => exact ih (average head f)

theorem localProbability_step (p : groups.Parent d) (t : ℕ) (before : t < R) (b : Bool)
    (i : Fin (groups.parentPalette d p).card) :
    plan.localProbability p (t+1) b i =
      (plan.localProbability p t b i + plan.localProbability p t b ((plan.roundAt p t).partner i)) / 2 := by
  have ht : t < (plan.rounds p).length := (plan.length p).symm ▸ before
  have hTake : (plan.rounds p).take (t+1) = (plan.rounds p).take t ++ [plan.roundAt p t] := by
    rw [roundAt, dif_pos ht, List.take_succ_eq_append_getElem ht]
  simp only [localProbability, hTake, averageSchedule_append, averageSchedule, average]
  cases b
  · simp
  · simp
    ring

theorem probability_step (t : ℕ) (before : t < R) (b : Bool) (c : Fin k) :
    plan.probability (t+1) b c = (plan.probability t b c + plan.probability t b (plan.partner t c)) / 2 := by
  let p := groups.parentOf d c
  let i := parentIndex p ⟨c,groups.mem_parentOf d c⟩
  let f := (parentIndex p).symm ((plan.roundAt p t).partner i)
  have hC : plan.partner t c = f.val := rfl
  rw [hC, plan.probability_eq_local t b p f.val f.property]
  change plan.localProbability p (t+1) b i = (plan.localProbability p t b i + plan.localProbability p t b (parentIndex p f)) / 2
  unfold f
  rw [Equiv.apply_symm_apply]
  exact plan.localProbability_step p t before b i

theorem probability_initial_near (b : Bool) (c : Fin k) :
    |plan.probability R b c - ((groups.childPalette d (groups.parentOf d c) b).card : Rat) /
      ((groups.parentPalette d (groups.parentOf d c)).card : Rat)| ≤ 1 / (2 : Rat) ^ R := by
  let p := groups.parentOf d c
  let i := parentIndex p ⟨c,groups.mem_parentOf d c⟩
  let f := averageSchedule ((plan.rounds p).take R)
    (fun j => if j ∈ indexedChild p false then (1 : Rat) else 0) i
  let n := ((groups.parentPalette d p).card : Rat)
  let left := ((groups.childPalette d p false).card : Rat)
  let right := ((groups.childPalette d p true).card : Rat)
  have hF : |f - left / n| ≤ 1 / (2 : Rat) ^ R := by
    unfold f
    rw [List.take_of_length_le (plan.length p).le]
    exact plan.near p i
  cases b
  · exact hF
  · have hN : 0 < n := by
      have h := Finset.card_pos.mpr (show (groups.parentPalette d p).Nonempty from ⟨c,groups.mem_parentOf d c⟩)
      change 0 < ((groups.parentPalette d p).card : Rat)
      exact_mod_cast h
    have hSum := congrArg Finset.card (groups.childPalettes_union d p)
    rw [Finset.card_union_of_disjoint (groups.childPalettes_disjoint d p)] at hSum
    have hSizes : left + right = n := by
      change ((groups.childPalette d p false).card : Rat) + ((groups.childPalette d p true).card : Rat) =
        ((groups.parentPalette d p).card : Rat)
      exact_mod_cast hSum
    have hEq : 1 - left / n = right / n := by
      calc
        _ = n / n - left / n := by rw [div_self hN.ne']
        _ = (n-left) / n := (sub_div _ _ _).symm
        _ = _ := by rw [← hSizes]; ring
    change |(1-f) - right/n| ≤ _
    rw [← hEq, show (1-f) - (1-left/n) = left/n-f by ring, abs_sub_comm]
    exact hF

end DepthAverages
end
end WeakTotalColoring.PaletteGroups
