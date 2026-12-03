import WeakTotalColoring.CleanupSampling

namespace WeakTotalColoring.CleanupSampling

open FiniteProbability

universe u

variable {n : Nat}

/-- Each way of selecting exactly `r` positions, in the order of their source list. -/
def subsetsOfSize {A : Type u} : Nat → List A → List (List A)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, a :: as => (subsetsOfSize r as).map (a :: ·) ++ subsetsOfSize (r + 1) as

theorem subsetsOfSize_spec {A : Type u} {xs ys : List A} {r : Nat} (h : ys ∈ subsetsOfSize r xs) :
    ys.Sublist xs ∧ ys.length = r := by
  induction xs generalizing r ys with
  | nil =>
    cases r <;> simp_all [subsetsOfSize]
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton] at h
      subst ys
      exact ⟨List.nil_sublist _, rfl⟩
    | succ r =>
      rcases List.mem_append.mp h with h | h
      · obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp h
        obtain ⟨sub, rfl⟩ := ih hys
        exact ⟨sub.cons_cons _, rfl⟩
      · obtain ⟨sub, len⟩ := ih h
        exact ⟨sub.cons _, len⟩

/-- An event with at least `r` successes contains one listed witness of size `r`. -/
theorem exists_subsetsOfSize_all {A : Type u} (xs : List A) (bits : A → Bool) (r : Nat)
    (count : r ≤ (xs.filter bits).length) :
    ∃ ys ∈ subsetsOfSize r xs, ys.all bits = true := by
  induction xs generalizing r with
  | nil =>
    have hr : r = 0 := by simpa using count
    subst r
    exact ⟨[], List.mem_singleton_self _, rfl⟩
  | cons x xs ih =>
    cases r with
    | zero => exact ⟨[], List.mem_singleton_self _, rfl⟩
    | succ r =>
      cases hx : bits x with
      | false =>
        have h := ih (r + 1) (by simpa [hx] using count)
        obtain ⟨ys, hy, hb⟩ := h
        exact ⟨ys, List.mem_append_right _ hy, hb⟩
      | true =>
        have h := ih r (by simpa [hx] using count)
        obtain ⟨ys, hy, hb⟩ := h
        exact ⟨x :: ys, List.mem_append_left _ (List.mem_map.mpr ⟨ys, hy, rfl⟩),
          by simp [hx, hb]⟩

private theorem allSample_congr (items : List (Fin n)) {a b : Fin n → Bool}
    (agree : ∀ i ∈ items, a i = b i) : items.all a = items.all b := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h i hi => (agree i hi) ▸ h i hi, fun h i hi => (agree i hi).symm ▸ h i hi⟩

/-- The exact mass that a specified list of distinct items is entirely sampled. -/
theorem allSample_mass {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (items : List (Fin n)) (distinct : items.Nodup) :
    (law n p nonneg leOne).mass (fun bits => items.all bits) = p ^ items.length := by
  induction items with
  | nil =>
    change (law n p nonneg leOne).mass (fun _ => true) = p ^ 0
    simp [Rat.pow_zero]
  | cons a items ih =>
    obtain ⟨away, nd⟩ := List.nodup_cons.mp distinct
    have factored : (law n p nonneg leOne).mass (fun bits => (a :: items).all bits) =
        (law n p nonneg leOne).mass (fun bits => bits a) *
          (law n p nonneg leOne).mass (fun bits => items.all bits) :=
      mass_and_of_disjoint_coordinates (fun _ : Fin n => bernoulli p nonneg leOne)
        (fun bits => bits a) (fun bits => items.all bits) (fun i => i = a) (fun i => i ∈ items)
        (fun _ _ agree => agree a rfl)
        (fun _ _ agree => allSample_congr items agree)
        (fun _ eq hm => away (eq ▸ hm))
    rw [factored, root_sample_mass, ih nd, List.length_cons, Rat.pow_succ, Rat.mul_comm]

/-- At least one of the specified witnesses is entirely sampled. -/
def witnessEvent (family : List (List (Fin n))) (bits : Fin n → Bool) : Bool :=
  family.any (fun witness => witness.all bits)

theorem witnessEvent_depends {root : Fin n} {family : List (List (Fin n))}
    (away : ∀ witness ∈ family, root ∉ witness) :
    DependsOn (witnessEvent family) (fun i => i ≠ root) := by
  intro a b agree
  unfold witnessEvent
  have hEq (witness : List (Fin n)) (hw : witness ∈ family) :
      witness.all a = witness.all b :=
    allSample_congr witness (fun i hi => agree i (fun eq => away witness hw (eq ▸ hi)))
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, hEq w hw ▸ h⟩,
    fun ⟨w, hw, h⟩ => ⟨w, hw, (hEq w hw).symm ▸ h⟩⟩

/-- A union of length-`r` witnesses has mass at most their number times `p^r`. -/
theorem witnessEvent_mass_le {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (family : List (List (Fin n))) (r : Nat)
    (witnesses : ∀ witness ∈ family, witness.Nodup ∧ witness.length = r) :
    (law n p nonneg leOne).mass (witnessEvent family) ≤ (family.length : Rat) * p ^ r := by
  let P := law n p nonneg leOne
  have hSum : (family.map (fun witness => P.mass (fun bits => witness.all bits))).sum =
      (family.length : Rat) * p ^ r := by
    induction family with
    | nil => simp [Rat.zero_mul]
    | cons witness rest ih =>
      obtain ⟨nd, len⟩ := witnesses witness List.mem_cons_self
      have hRest := ih (fun w hw => witnesses w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
      rw [hRest, allSample_mass nonneg leOne witness nd, len, Rat.add_mul, Rat.one_mul, Rat.add_comm]
  have hUnion := P.mass_any_le (family.map (fun witness (bits : Fin n → Bool) => witness.all bits))
  simp only [List.any_map, List.map_map] at hUnion
  exact hSum ▸ hUnion

theorem conditional_witnessEvent_mass_le {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) (family : List (List (Fin n))) (r : Nat)
    (witnesses : ∀ witness ∈ family, witness.Nodup ∧ witness.length = r ∧ root ∉ witness) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (witnessEvent family) ≤
      (family.length : Rat) * p ^ r := by
  rw [mass_condition_root_of_depends positive leOne root _
    (witnessEvent_depends fun w hw => (witnesses w hw).2.2)]
  exact witnessEvent_mass_le (Rat.le_of_lt positive) leOne family r
    (fun w hw => ⟨(witnesses w hw).1, (witnesses w hw).2.1⟩)

/-- The Bernoulli upper-tail bound by the number of size-`r` subsets. -/
theorem sampleCount_mass_le {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (items : List (Fin n)) (distinct : items.Nodup) (r : Nat) :
    (law n p nonneg leOne).mass (fun bits => decide (r ≤ (items.filter bits).length)) ≤
      ((subsetsOfSize r items).length : Rat) * p ^ r := by
  let P := law n p nonneg leOne
  apply Rat.le_trans (P.mass_mono (b := witnessEvent (subsetsOfSize r items)) ?_)
  · exact witnessEvent_mass_le nonneg leOne _ r fun _ h =>
      let spec := subsetsOfSize_spec h
      ⟨spec.1.nodup distinct, spec.2⟩
  · intro bits hb
    obtain ⟨w, hw, htrue⟩ := exists_subsetsOfSize_all items bits r (of_decide_eq_true hb)
    exact List.any_eq_true.mpr ⟨w, hw, htrue⟩

private theorem subsetsOfSize_one_length {A : Type u} (xs : List A) :
    (subsetsOfSize 1 xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [subsetsOfSize, List.map_cons, List.map_nil, List.length_append,
      List.length_cons, List.length_nil, ih]
    omega

private theorem subsetsOfSize_two_length_le_square {A : Type u} (xs : List A) :
    (subsetsOfSize 2 xs).length ≤ xs.length * xs.length := by
  induction xs with
  | nil => simp [subsetsOfSize]
  | cons _ xs ih =>
    simp only [subsetsOfSize, List.length_append, List.length_map, List.length_cons,
      subsetsOfSize_one_length]
    have h : xs.length + xs.length * xs.length ≤ (xs.length + 1) * (xs.length + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]
      omega
    exact Nat.le_trans (Nat.add_le_add_left ih _) h

private theorem sum_incidence_cons {A : Type u} (slots : List A) (f : A → Bool) (g : A → Nat) :
    (slots.map (fun s => (if f s then 1 else 0) + g s)).sum =
      (slots.filter f).length + (slots.map g).sum := by
  induction slots with
  | nil => rfl
  | cons s slots ih =>
    cases hf : f s <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, hf,
      Bool.false_eq_true, if_false, if_true, List.length_cons, ih] <;> omega

private theorem sum_incidence_rows_le {A : Type u} {B : Type _} (items : List B) (slots : List A)
    (contains : B → A → Bool) (k : Nat)
    (cap : ∀ item ∈ items, (slots.filter (contains item)).length ≤ k) :
    (slots.map (fun s => (items.filter (fun j => contains j s)).length)).sum ≤ k * items.length := by
  induction items with
  | nil =>
    simp only [List.filter_nil, List.length_nil, Nat.mul_zero, Nat.le_zero]
    clear cap
    induction slots with
    | nil => rfl
    | cons s slots ih => simp [ih]
  | cons j items ih =>
    have hstep (s : A) : ((j :: items).filter (fun i => contains i s)).length =
        (if contains j s then 1 else 0) + (items.filter (fun i => contains i s)).length := by
      cases h : contains j s <;> simp [h, Nat.add_comm]
    simp only [hstep, sum_incidence_cons, List.length_cons, Nat.mul_succ]
    have hj := cap j List.mem_cons_self
    have hs := ih (fun i hi => cap i (List.mem_cons_of_mem _ hi))
    omega

private theorem flatMap_length_le_scaled_sum {A : Type u} {B : Type _}
    (rows : List A) (witnesses : A → List B) (size : A → Nat) (Bnd : Nat)
    (rowBound : ∀ row ∈ rows, (witnesses row).length ≤ Bnd * size row) :
    (rows.flatMap witnesses).length ≤ Bnd * (rows.map size).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (rowBound row List.mem_cons_self)
      (ih (fun r hr => rowBound r (List.mem_cons_of_mem _ hr)))

section RuleFour

variable {S : Type u} {H : MultiHypergraph S (Fin n)} (d : ConflictCleanup H)

/-- All neighbors of a root in the host conflict graph. -/
def conflictNeighbors (root : Fin n) : List (Fin n) :=
  H.items.filter (d.conflict.adjacent root)

theorem conflictNeighbors_nodup (root : Fin n) : (conflictNeighbors d root).Nodup :=
  List.filter_sublist.nodup H.items_nodup

theorem conflictNeighbors_away (root : Fin n) : root ∉ conflictNeighbors d root := by
  intro h
  have hLoop := (List.mem_filter.mp h).2
  simp [d.conflict.irreflexive] at hLoop

theorem conflictNeighbors_length (root : Fin n) :
    (conflictNeighbors d root).length = d.conflictDegree (fun _ => true) root := by
  change (conflictNeighbors d root).length =
    (H.items.filter (fun j => true && d.conflict.adjacent root j)).length
  rfl

/-- All conflict neighbors through a specified slot. -/
def mixedNeighbors (root : Fin n) (slot : S) : List (Fin n) :=
  (conflictNeighbors d root).filter (fun j => H.contains j slot)

private theorem mixedNeighbors_filtered_length (root : Fin n) (slot : S) (bits : Fin n → Bool) :
    ((mixedNeighbors d root slot).filter bits).length = d.conflictThrough bits root slot := by
  change ((mixedNeighbors d root slot).filter bits).length =
    (H.items.filter (fun j => bits j && (d.conflict.adjacent root j && H.contains j slot))).length
  simp only [mixedNeighbors, conflictNeighbors, List.filter_filter]
  exact congrArg (fun p : Fin n → Bool => (H.items.filter p).length)
    (funext fun j => by rw [Bool.and_comm (H.contains j slot)])

/-- Rule (4) tests every slot where the root is nonheavy. -/
noncomputable def ruleFour (root : Fin n) (bits : Fin n → Bool) : Bool :=
  open Classical in bits root && decide (∃ slot : S,
    ¬ d.HeavyFor root slot ∧ d.mixedLimit < d.conflictThrough bits root slot)

theorem ruleFour_marks (root : Fin n) (h : ruleFour d root d.sampled = true) : d.Marked root := by
  classical
  obtain ⟨s, light, overflow⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact .mixed light overflow

private noncomputable def lightSlots (root : Fin n) : List S :=
  open Classical in H.slots.filter (fun s => decide (¬ d.HeavyFor root s))

private noncomputable def ruleFourWitnesses (root : Fin n) : List (List (Fin n)) :=
  (lightSlots d root).flatMap (fun s => subsetsOfSize 2 (mixedNeighbors d root s))

private theorem ruleFourWitnesses_spec (root : Fin n) :
    ∀ w ∈ ruleFourWitnesses d root, w.Nodup ∧ w.length = 2 ∧ root ∉ w := by
  intro w hw
  obtain ⟨s, _, hit⟩ := List.mem_flatMap.mp hw
  obtain ⟨sub, len⟩ := subsetsOfSize_spec hit
  have neighborSub := sub.trans (List.filter_sublist (p := fun j => H.contains j s))
  exact ⟨neighborSub.nodup (conflictNeighbors_nodup d root), len,
    fun h => conflictNeighbors_away d root (neighborSub.subset h)⟩

private theorem ruleFour_imp_witness (root : Fin n) (lower : 2 ≤ d.mixedLimit)
    (bits : Fin n → Bool) (h : ruleFour d root bits = true) :
    witnessEvent (ruleFourWitnesses d root) bits = true := by
  classical
  obtain ⟨s, light, overflow⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hslot : s ∈ lightSlots d root := List.mem_filter.mpr ⟨H.mem_slots s, decide_eq_true light⟩
  have hlen : 2 ≤ ((mixedNeighbors d root s).filter bits).length := by
    rw [mixedNeighbors_filtered_length]
    omega
  obtain ⟨w, hw, all⟩ := exists_subsetsOfSize_all (mixedNeighbors d root s) bits 2 hlen
  exact List.any_eq_true.mpr ⟨w, List.mem_flatMap.mpr ⟨s, hslot, hw⟩, all⟩

private theorem ruleFourWitnesses_length (root : Fin n) {k C : Nat} (uniform : H.IsUniform k)
    (degree : d.conflictDegree (fun _ => true) root ≤ C) :
    (ruleFourWitnesses d root).length ≤ d.heavyLimit * (k * C) := by
  classical
  have witnessCount : (ruleFourWitnesses d root).length ≤ d.heavyLimit *
      ((lightSlots d root).map (fun s => (mixedNeighbors d root s).length)).sum := by
    apply flatMap_length_le_scaled_sum
    intro s hs
    have light : ¬ d.HeavyFor root s := of_decide_eq_true (List.mem_filter.mp hs).2
    have hle : (mixedNeighbors d root s).length ≤ d.heavyLimit := by
      have hn := Nat.le_of_not_gt light
      rw [← mixedNeighbors_filtered_length] at hn
      rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at hn
    exact Nat.le_trans (subsetsOfSize_two_length_le_square _)
      (Nat.mul_le_mul_right _ hle)
  apply Nat.le_trans witnessCount
  apply Nat.mul_le_mul_left
  have total : ((lightSlots d root).map (fun s => (mixedNeighbors d root s).length)).sum ≤
      k * (conflictNeighbors d root).length := by
    apply sum_incidence_rows_le
    intro j _
    have subset : ((lightSlots d root).filter (H.contains j)).Sublist (H.slots.filter (H.contains j)) :=
      List.Sublist.filter _ List.filter_sublist
    rw [← uniform j]
    exact subset.length_le
  rw [conflictNeighbors_length] at total
  exact Nat.le_trans total (Nat.mul_le_mul_left k degree)

/-- A root of host conflict degree at most `C` and rank `k` triggers rule (4)
with conditional probability at most `k C heavyLimit p^2`.
With `p = U/D`, `C = bD`, and `heavyLimit ≤ θD`, this is at most
`kb θ U^2`, the manuscript's simplified coefficient. -/
theorem conditional_ruleFour_mass_le {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) {k C : Nat} (uniform : H.IsUniform k) (lower : 2 ≤ d.mixedLimit)
    (degree : d.conflictDegree (fun _ => true) root ≤ C) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (ruleFour d root) ≤
      ((d.heavyLimit * (k * C) : Nat) : Rat) * p ^ 2 := by
  let Q := (law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
    (root_sample_pos positive leOne root)
  have hMono : Q.mass (ruleFour d root) ≤ Q.mass (witnessEvent (ruleFourWitnesses d root)) :=
    Q.mass_mono (ruleFour_imp_witness d root lower)
  have hWitness := conditional_witnessEvent_mass_le positive leOne root (ruleFourWitnesses d root) 2
    (ruleFourWitnesses_spec d root)
  refine Rat.le_trans (Rat.le_trans hMono hWitness) ?_
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (ruleFourWitnesses_length d root uniform degree)) (Rat.pow_nonneg (Rat.le_of_lt positive))

end RuleFour

section RuleFive

variable {S : Type u} {H : MultiHypergraph S (Fin n)} (d : ConflictCleanup H)

/-- Common conflict neighbors of a distinct pair below the heavy-partner threshold. -/
private noncomputable def lightCommonNeighbors (root pivot : Fin n) : List (Fin n) :=
  open Classical in
  if root ≠ pivot ∧ ¬ d.HeavyPartners root pivot then
    H.items.filter (fun j => d.conflict.adjacent root j && d.conflict.adjacent pivot j)
  else []

private theorem lightCommonNeighbors_length (root pivot : Fin n) :
    (lightCommonNeighbors d root pivot).length ≤ d.heavyLimit := by
  classical
  unfold lightCommonNeighbors
  split
  · rename_i h
    apply Nat.le_of_not_gt
    intro more
    exact h.2 ⟨h.1, more⟩
  · exact Nat.zero_le _

private theorem mem_lightCommonNeighbors {root pivot last : Fin n} (ne : root ≠ pivot)
    (light : ¬ d.HeavyPartners root pivot) (hRoot : d.conflict.adjacent root last = true)
    (hPivot : d.conflict.adjacent pivot last = true) :
    last ∈ lightCommonNeighbors d root pivot := by
  classical
  rw [lightCommonNeighbors, if_pos ⟨ne, light⟩]
  exact List.mem_filter.mpr ⟨H.mem_items last, Bool.and_eq_true_iff.mpr ⟨hRoot, hPivot⟩⟩

private noncomputable def validCycleWitness (root : Fin n) (w : List (Fin n)) : Bool :=
  open Classical in decide (w.Nodup ∧ root ∉ w)

private noncomputable def triangleWitnesses (root : Fin n) : List (List (Fin n)) :=
  ((conflictNeighbors d root).flatMap fun a =>
    (lightCommonNeighbors d root a).map fun b => [a,b]).filter (validCycleWitness root)

private noncomputable def quadrilateralWitnesses (root : Fin n) : List (List (Fin n)) :=
  ((conflictNeighbors d root).flatMap fun a =>
    (conflictNeighbors d a).flatMap fun b =>
      (lightCommonNeighbors d root b).map fun c => [a,b,c]).filter (validCycleWitness root)

private theorem triangleWitnesses_spec (root : Fin n) (w : List (Fin n))
    (hw : w ∈ triangleWitnesses d root) : w.Nodup ∧ w.length = 2 ∧ root ∉ w := by
  classical
  obtain ⟨raw, valid⟩ := List.mem_filter.mp hw
  obtain ⟨nd, away⟩ := of_decide_eq_true valid
  obtain ⟨a, _, hLast⟩ := List.mem_flatMap.mp raw
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hLast
  exact ⟨nd, rfl, away⟩

private theorem quadrilateralWitnesses_spec (root : Fin n) (w : List (Fin n))
    (hw : w ∈ quadrilateralWitnesses d root) : w.Nodup ∧ w.length = 3 ∧ root ∉ w := by
  classical
  obtain ⟨raw, valid⟩ := List.mem_filter.mp hw
  obtain ⟨nd, away⟩ := of_decide_eq_true valid
  obtain ⟨a, _, more⟩ := List.mem_flatMap.mp raw
  obtain ⟨b, _, hLast⟩ := List.mem_flatMap.mp more
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hLast
  exact ⟨nd, rfl, away⟩

private theorem flatMap_length_le_of_cap {A : Type u} {B : Type _}
    (rows : List A) (f : A → List B) (cap : Nat)
    (rowBound : ∀ row ∈ rows, (f row).length ≤ cap) :
    (rows.flatMap f).length ≤ rows.length * cap := by
  have bound := flatMap_length_le_scaled_sum rows f (fun _ => 1) cap
    (fun row hr => by simpa using rowBound row hr)
  have sumOnes : (rows.map fun _ => (1 : Nat)).sum = rows.length := by
    clear bound rowBound
    induction rows with
    | nil => rfl
    | cons _ rows ih => simp [ih, Nat.add_comm]
  rw [sumOnes, Nat.mul_comm] at bound
  exact bound

private theorem triangleWitnesses_length (root : Fin n) (C : Nat)
    (degree : d.conflictDegree (fun _ => true) root ≤ C) :
    (triangleWitnesses d root).length ≤ C * d.heavyLimit := by
  apply Nat.le_trans List.filter_sublist.length_le
  apply Nat.le_trans (flatMap_length_le_of_cap _ _ d.heavyLimit ?_)
  · rw [conflictNeighbors_length]
    exact Nat.mul_le_mul_right _ degree
  · intro a _
    rw [List.length_map]
    exact lightCommonNeighbors_length d root a

private theorem quadrilateralWitnesses_length (root : Fin n) (C : Nat)
    (degree : ∀ i, d.conflictDegree (fun _ => true) i ≤ C) :
    (quadrilateralWitnesses d root).length ≤ C * (C * d.heavyLimit) := by
  apply Nat.le_trans List.filter_sublist.length_le
  apply Nat.le_trans (flatMap_length_le_of_cap _ _ (C * d.heavyLimit) ?_)
  · rw [conflictNeighbors_length]
    exact Nat.mul_le_mul_right _ (degree root)
  · intro a _
    apply Nat.le_trans (flatMap_length_le_of_cap _ _ d.heavyLimit ?_)
    · rw [conflictNeighbors_length]
      exact Nat.mul_le_mul_right _ (degree a)
    · intro b _
      rw [List.length_map]
      exact lightCommonNeighbors_length d root b

/-- Rule (5) marks a sampled root in any light conflict triangle or quadrilateral. -/
noncomputable def ruleFive (root : Fin n) (bits : Fin n → Bool) : Bool :=
  open Classical in bits root && decide (∃ (m : Nat) (positive : 0 < m) (cycle : Fin m → Fin n),
    3 ≤ m ∧ m ≤ 4 ∧ d.IsCycle positive cycle ∧ (∀ j, bits (cycle j) = true) ∧
      (∀ a b, ¬ d.HeavyPartners (cycle a) (cycle b)) ∧ (∃ j, cycle j = root))

theorem ruleFive_marks (root : Fin n) (h : ruleFive d root d.sampled = true) : d.Marked root := by
  classical
  obtain ⟨m, pos, cycle, lower, upper, isCycle, sample, light, rooted⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact .shortCycle pos cycle lower upper isCycle sample light rooted

private def cycleNext {m : Nat} (positive : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ positive⟩

private theorem three_cycle_positions (j : Fin 3) (h : 0 < 3) :
    let a := cycleNext h j
    let b := cycleNext h a
    j ≠ a ∧ j ≠ b ∧ a ≠ b ∧ cycleNext h b = j := by
  have hj := j.isLt
  have hCases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hCases with h | h | h <;> simp only [cycleNext, ne_eq, Fin.ext_iff, h] <;> decide

private theorem four_cycle_positions (j : Fin 4) (h : 0 < 4) :
    let a := cycleNext h j
    let b := cycleNext h a
    let c := cycleNext h b
    j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ cycleNext h c = j := by
  have hj := j.isLt
  have hCases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases hCases with h | h | h | h <;> simp only [cycleNext, ne_eq, Fin.ext_iff, h] <;> decide

private theorem ruleFive_imp_witness (root : Fin n) (bits : Fin n → Bool)
    (marked : ruleFive d root bits = true) :
    (witnessEvent (triangleWitnesses d root) bits ||
      witnessEvent (quadrilateralWitnesses d root) bits) = true := by
  classical
  obtain ⟨m, pos, cycle, lower, upper, isCycle, sample, light, j, hj⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp marked).2
  subst root
  have adj (i : Fin m) : d.conflict.adjacent (cycle i) (cycle (cycleNext pos i)) = true :=
    isCycle.2 i
  have ne {s t : Fin m} (hne : s ≠ t) : cycle s ≠ cycle t := fun eq => hne (isCycle.1 eq)
  have length : m = 3 ∨ m = 4 := by omega
  rcases length with hm | hm
  · subst m
    let a := cycleNext pos j
    let b := cycleNext pos a
    obtain ⟨ja, jb, ab, close⟩ := three_cycle_positions j pos
    change cycleNext pos b = j at close
    have edgeClose : d.conflict.adjacent (cycle j) (cycle b) = true := by
      rw [d.conflict.symmetric]
      simpa only [close] using adj b
    refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨[cycle a, cycle b], ?_, ?_⟩))
    · apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨cycle a, ?_, List.mem_map.mpr ⟨cycle b, ?_, rfl⟩⟩, ?_⟩
      · exact List.mem_filter.mpr ⟨H.mem_items _, adj j⟩
      · exact mem_lightCommonNeighbors d (ne ja) (light j a) edgeClose (adj a)
      · simp [validCycleWitness]
        exact ⟨ne ab, ne ja, ne jb⟩
    · simp [sample]
  · subst m
    let a := cycleNext pos j
    let b := cycleNext pos a
    let c := cycleNext pos b
    obtain ⟨ja, jb, jc, ab, ac, bc, close⟩ := four_cycle_positions j pos
    change cycleNext pos c = j at close
    have edgeClose : d.conflict.adjacent (cycle j) (cycle c) = true := by
      rw [d.conflict.symmetric]
      simpa only [close] using adj c
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨[cycle a, cycle b, cycle c], ?_, ?_⟩))
    · apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨cycle a, ?_, List.mem_flatMap.mpr ⟨cycle b, ?_,
        List.mem_map.mpr ⟨cycle c, ?_, rfl⟩⟩⟩, ?_⟩
      · exact List.mem_filter.mpr ⟨H.mem_items _, adj j⟩
      · exact List.mem_filter.mpr ⟨H.mem_items _, adj a⟩
      · exact mem_lightCommonNeighbors d (ne jb) (light j b) edgeClose (adj b)
      · simp [validCycleWitness]
        exact ⟨⟨⟨ne ab, ne ac⟩, ne bc⟩, ne ja, ne jb, ne jc⟩
    · simp [sample]

/-- Conditional on sampling the root, rule (5) has probability at most
`C·heavyLimit·p² + C²·heavyLimit·p³`, for host conflict maximum degree `C`. -/
theorem conditional_ruleFive_mass_le {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) (C : Nat) (degree : ∀ i, d.conflictDegree (fun _ => true) i ≤ C) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (ruleFive d root) ≤
      ((C * d.heavyLimit : Nat) : Rat) * p ^ 2 +
        ((C * (C * d.heavyLimit) : Nat) : Rat) * p ^ 3 := by
  let Q := (law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
    (root_sample_pos positive leOne root)
  let A := witnessEvent (triangleWitnesses d root)
  let B := witnessEvent (quadrilateralWitnesses d root)
  have hMono : Q.mass (ruleFive d root) ≤ Q.mass (fun bits => A bits || B bits) :=
    Q.mass_mono (ruleFive_imp_witness d root)
  have hTriangle : Q.mass A ≤ ((C * d.heavyLimit : Nat) : Rat) * p ^ 2 := by
    apply Rat.le_trans (conditional_witnessEvent_mass_le positive leOne root
      (triangleWitnesses d root) 2 (triangleWitnesses_spec d root))
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (triangleWitnesses_length d root C (degree root))) (Rat.pow_nonneg (Rat.le_of_lt positive))
  have hQuadrilateral : Q.mass B ≤ ((C * (C * d.heavyLimit) : Nat) : Rat) * p ^ 3 := by
    apply Rat.le_trans (conditional_witnessEvent_mass_le positive leOne root
      (quadrilateralWitnesses d root) 3 (quadrilateralWitnesses_spec d root))
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (quadrilateralWitnesses_length d root C degree)) (Rat.pow_nonneg (Rat.le_of_lt positive))
  exact Rat.le_trans (Rat.le_trans hMono (Q.mass_or_le A B)) (Rat.le_trans
    (Rat.add_le_add_right.mpr hTriangle) (Rat.add_le_add_left.mpr hQuadrilateral))

end RuleFive

end WeakTotalColoring.CleanupSampling
