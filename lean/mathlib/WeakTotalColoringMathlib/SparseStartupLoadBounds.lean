import WeakTotalColoringMathlib.SparseStartupLists
import WeakTotalColoringMathlib.OptionLoadsByRow

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices VirtualColoring

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (owner : Fin n → Option B)
    (ω : (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x)
    (absent : ∀ x, old.IsMissing x (missing x))

local notation "raw" => rawOf bits ω
local notation "proposal" => proposalsOf old bits (rawOf bits ω)
local notation "earlier" => (fun x y => earlierDraw bits (rawOf bits ω x) (rawOf bits ω y))
local notation "early" => startupSelection old R missing bits ω absent
local notation "table" => initialTable old R missing bits owner ω absent
local notation "Js" => R.sourceGraph G

def DiscardedVirtual (x : Fin n) : Prop :=
  retainedAt old bits raw x ∧ ¬ R.KeepRaw old proposal x

theorem available_source_failure_or_discarded {x : Fin n} {c : Fin (D+1)} {y : Fin n}
    (h : Available old R missing bits owner ω absent x c y) :
    ¬ retainedAt old bits raw x ∨ DiscardedVirtual old R bits ω x := by
  by_cases retained : retainedAt old bits raw x
  · refine .inr ⟨retained, ?_⟩
    intro keep
    have colored := (selection_color_iff old R missing proposal earlier (fun v => (ω v).2.1)
      (fun v => (ω v).1.2) absent (proposalsOf_noTie old bits raw) x ((proposal).color x)).mpr
        (.inl ⟨⟨keep,retained⟩,rfl⟩)
    exact h.source_open ⟨_,colored⟩
  · exact .inl retained

theorem available_not_neutral {x : Fin n} {c : Fin (D+1)} {y : Fin n}
    (h : Available old R missing bits owner ω absent x c y) : assignedNeutral old R missing bits x ω ≠ true := by
  intro neutral
  have chosen := (assignedNeutral_eq_true old R missing bits x ω).mp neutral
  exact h.source_open ⟨_,(selection_color_iff old R missing proposal earlier (fun v => (ω v).2.1)
    (fun v => (ω v).1.2) absent (proposalsOf_noTie old bits raw) x (missing x)).mpr (.inr ⟨chosen,rfl⟩)⟩

theorem available_nonheavy {x : Fin n} {c : Fin (D+1)} {y : Fin n}
    (h : Available old R missing bits owner ω absent x c y) (nonheavy : R.heavyBlocks x = ∅) :
    ¬ retainedAt old bits raw x ∧ assignedNeutral old R missing bits x ω ≠ true ∧ ¬ headUsed old bits raw y := by
  have keep : R.KeepRaw old proposal x := by
    refine ⟨h.sparse,by simp [Restrictions.forbidden,nonheavy],?_⟩
    intro z artificial
    obtain ⟨b,hb,_⟩ := artificial.2.2.2.2
    simp [nonheavy] at hb
  have failure := (available_source_failure_or_discarded old R missing bits owner ω absent h).resolve_right
    (fun disc => disc.2 keep)
  refine ⟨failure,available_not_neutral old R missing bits owner ω absent h,?_⟩
  apply h.option_case.resolve_right
  intro extra
  simpa [nonheavy] using extra.1

/-- The upper indicator used in the sparse head test. The heavy term
charges one possible discarded virtual proposal separately. -/
def sparseHeadCharge (x : Fin n) (c : Fin (D+1)) : ℕ :=
  if R.heavyBlocks x = ∅ then
    if ¬ retainedAt old bits raw x ∧ NoRetainedNeighbor old bits ω x c ∧
      assignedNeutral old R missing bits x ω ≠ true then 1 else 0
  else
    (if ¬ retainedAt old bits raw x ∧ NoRetainedNeighbor old bits ω x c then 1 else 0) +
      (if DiscardedVirtual old R bits ω x then 1 else 0)

/-- The color-load test omits the fixed-color virtual-neighbor predicate.
At a heavy source it also charges the independent extra-option coin. -/
def colorCharge (x : Fin n) (c : Fin (D+1)) (y : Fin n) : ℕ :=
  if R.heavyBlocks x = ∅ then
    if ¬ retainedAt old bits raw x ∧ ¬ headUsed old bits raw y ∧
      assignedNeutral old R missing bits x ω ≠ true then 1 else 0
  else
    (if ¬ retainedAt old bits raw x ∧ ¬ headUsed old bits raw y then 1 else 0) +
      (if DiscardedVirtual old R bits ω x then 1 else 0) +
      (if (ω x).2.2 c = true then 1 else 0)

theorem available_headCharge_ge_one {x : Fin n} {c : Fin (D+1)} {y : Fin n}
    (h : Available old R missing bits owner ω absent x c y) :
    1 ≤ sparseHeadCharge old R missing bits ω x c := by
  by_cases nonheavy : R.heavyBlocks x = ∅
  · have hh := available_nonheavy old R missing bits owner ω absent h nonheavy
    simp [sparseHeadCharge,nonheavy,hh.1,h.avoids_virtual,hh.2.1]
  · simp only [sparseHeadCharge,if_neg nonheavy]
    rcases available_source_failure_or_discarded old R missing bits owner ω absent h with failed | disc
    · simp [failed,h.avoids_virtual]
    · simp [disc]

theorem available_colorCharge_ge_one {x : Fin n} {c : Fin (D+1)} {y : Fin n}
    (h : Available old R missing bits owner ω absent x c y) :
    1 ≤ colorCharge old R missing bits ω x c y := by
  by_cases nonheavy : R.heavyBlocks x = ∅
  · have hh := available_nonheavy old R missing bits owner ω absent h nonheavy
    simp [colorCharge,nonheavy,hh.1,hh.2.2,hh.2.1]
  · simp only [colorCharge,if_neg nonheavy]
    rcases h.option_case with free | extra
    · rcases available_source_failure_or_discarded old R missing bits owner ω absent h with failed | disc
      · simp [failed,free] <;> omega
      · simp [disc] <;> omega
    · simp [extra.2.2]

def headSites (y : Fin n) : Finset (Fin n × Fin (D+1)) :=
  Finset.univ.filter fun xc => xc.1 ∈ R.sparse ∧ old.HeadCell xc.1 xc.2 y ∧ bits xc.1 ≠ bits y

def colorSites (root : Fin n) (c : Fin (D+1)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun xh =>
    xh.1 ∈ R.sparse ∧ (Js).Adj root xh.1 ∧ old.HeadCell xh.1 c xh.2 ∧ bits xh.1 ≠ bits xh.2

theorem headSites_card_le_crossing (y : Fin n) :
    (headSites old R bits y).card ≤ ((crossingHeads G bits y).toFinset ∩ R.sparse).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨sparse,cell,cross⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((mem_crossingHeads bits y e.1).mpr
      ⟨G.adj_symm cell.1,cross.symm⟩),sparse⟩
  · intro e he f hf same
    have first := (Finset.mem_filter.mp he).2.2.1
    have second := (Finset.mem_filter.mp hf).2.2.1
    exact Prod.ext same (old.headCell_unique_color (same ▸ first) second)

private theorem sum_image_le_of_weights {A U : Type*} (s : Finset A) (t : Finset U) (map : A → U)
    (left : A → Rat) (right : U → Rat)
    (inside : Set.MapsTo map (s : Set A) t) (injective : Set.InjOn map (s : Set A))
    (nonnegative : ∀ i ∈ t, 0 ≤ right i) (term : ∀ i ∈ s, left i ≤ right (map i)) :
    (∑ i ∈ s, left i) ≤ ∑ j ∈ t, right j := by
  calc
    _ ≤ ∑ i ∈ s, right (map i) := Finset.sum_le_sum term
    _ = ∑ j ∈ s.image map, right j := (Finset.sum_image injective).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj; exact inside hi) (fun j hj _ => nonnegative j hj)

variable (quota : Fin n → ℕ)

theorem quotaHeadLoad_le_sparseHeadCharge (y : Fin n) :
    (table).quotaHeadLoad quota y ≤
      ∑ xc ∈ headSites old R bits y, (sparseHeadCharge old R missing bits ω xc.1 xc.2 : Rat) / (quota xc.1 : Rat) := by
  unfold OptionTable.quotaHeadLoad
  apply sum_image_le_of_weights ((table).headOptions y) (headSites old R bits y)
    (fun e => ((table).source e,(table).color e))
  · intro e he
    have eq := (table).mem_headOptions.mp he
    have allow := initialTable_available old R missing bits owner ω absent e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,allow.sparse,eq ▸ allow.old_cell,eq ▸ allow.crosses⟩
  · intro e he f hf eq
    exact (table).eq_of_source_color (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · intro e he
    positivity
  · intro e _
    have h := initialTable_available old R missing bits owner ω absent e
    exact div_le_div_of_nonneg_right (by exact_mod_cast available_headCharge_ge_one old R missing bits owner ω absent h)
      (by positivity)

theorem quotaConflictLoad_le_colorCharge (root : Fin n) (c : Fin (D+1)) :
    (table).quotaConflictLoad quota Js root c ≤
      ∑ xh ∈ colorSites old R bits root c, (colorCharge old R missing bits ω xh.1 c xh.2 : Rat) / (quota xh.1 : Rat) := by
  unfold OptionTable.quotaConflictLoad
  apply sum_image_le_of_weights ((table).colorNeighbors Js root c) (colorSites old R bits root c)
    (fun e => ((table).source e,(table).head e))
  · intro e he
    obtain ⟨adj,eq⟩ := (table).mem_colorNeighbors.mp he
    have allow := initialTable_available old R missing bits owner ω absent e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,allow.sparse,adj,eq ▸ allow.old_cell,allow.crosses⟩
  · intro e he f hf eq
    have headEq : (table).head e = (table).head f := congrArg (Prod.snd : Fin n × Fin n → Fin n) eq
    exact (table).eq_of_source_head (congrArg Prod.fst eq) headEq
  · intro e he
    positivity
  · intro e he
    have allow := initialTable_available old R missing bits owner ω absent e
    have eq := ((table).mem_colorNeighbors.mp he).2
    have charge := available_colorCharge_ge_one old R missing bits owner ω absent allow
    rw [eq] at charge
    exact div_le_div_of_nonneg_right (by exact_mod_cast charge) (by positivity)

/-- A dense head has few crossing sparse neighbors, so no stochastic
estimate of its load is needed once the quotas have a uniform lower bound. -/
theorem quotaHeadLoad_le_crossingRatio (y : Fin n) (minQuota : ℕ) (positive : 0 < minQuota)
    (sizes : ∀ x ∈ R.sparse, minQuota ≤ quota x) :
    (table).quotaHeadLoad quota y ≤ (((crossingHeads G bits y).toFinset ∩ R.sparse).card : Rat) / (minQuota : Rat) := by
  unfold OptionTable.quotaHeadLoad
  have bound : (∑ e ∈ (table).headOptions y, (table).quotaWeight quota e) ≤
      ∑ _xc ∈ headSites old R bits y, 1/(minQuota : Rat) := by
    apply sum_image_le_of_weights ((table).headOptions y) (headSites old R bits y)
      (fun e => ((table).source e,(table).color e))
    · intro e he
      have eq := (table).mem_headOptions.mp he
      have allow := initialTable_available old R missing bits owner ω absent e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,allow.sparse,eq ▸ allow.old_cell,eq ▸ allow.crosses⟩
    · intro e he f hf eq
      exact (table).eq_of_source_color (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    · intro _ _; positivity
    · intro e _
      have hs := sizes ((table).source e) (initialTable_available old R missing bits owner ω absent e).sparse
      apply one_div_le_one_div_of_le (by exact_mod_cast positive)
      exact_mod_cast hs
  calc
    _ ≤ _ := bound
    _ = ((headSites old R bits y).card : Rat) / (minQuota : Rat) := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast headSites_card_le_crossing old R bits y) (by positivity)

end
end WeakTotalColoring.SparseStartup
