import WeakTotalColoring.Hypergraph
import WeakTotalColoring.Nibble

namespace WeakTotalColoring

universe u v

variable {S : Type u} {I : Type v}

/-- Symmetric conflicts between distinct indexed items in a host hypergraph. -/
structure ItemConflicts (I : Type v) where
  adjacent : I → I → Bool
  symmetric : ∀ i j, adjacent i j = adjacent j i
  irreflexive : ∀ i, adjacent i i = false

/-- Sampled-host data and integer cutoffs for the six deletion rules in
the proof of Lemma 13.1. -/
structure ConflictCleanup (H : MultiHypergraph S I) where
  conflict : ItemConflicts I
  sampled : I → Bool
  degreeLimit : Nat
  conflictLimit : Nat
  heavyLimit : Nat
  mixedLimit : Nat

namespace ConflictCleanup

variable {H : MultiHypergraph S I} (d : ConflictCleanup H)

private def count (active predicate : I → Bool) : Nat :=
  (H.items.filter fun i => active i && predicate i).length

private theorem count_mono {a b : I → Bool} (imp : ∀ i, a i = true → b i = true)
    (predicate : I → Bool) :
    count (H := H) a predicate ≤ count (H := H) b predicate := by
  apply (List.filter_sublist.nodup H.items_nodup).length_le_of_subset
  intro i hi
  obtain ⟨hm, hb⟩ := List.mem_filter.mp hi
  obtain ⟨ha, hp⟩ := Bool.and_eq_true_iff.mp hb
  exact List.mem_filter.mpr ⟨hm, Bool.and_eq_true_iff.mpr ⟨imp i ha, hp⟩⟩

private theorem exists_active_of_count_pos {active predicate : I → Bool}
    (h : 0 < count (H := H) active predicate) :
    ∃ i, active i = true ∧ predicate i = true := by
  obtain ⟨i, hi⟩ := List.length_filter_pos_iff.mp h
  exact ⟨i, Bool.and_eq_true_iff.mp hi.2⟩

def slotDegree (active : I → Bool) (s : S) : Nat :=
  count (H := H) active (fun i => H.contains i s)

def slotCodegree (active : I → Bool) (s t : S) : Nat :=
  count (H := H) active (fun i => H.contains i s && H.contains i t)

def conflictDegree (active : I → Bool) (i : I) : Nat :=
  count (H := H) active (d.conflict.adjacent i)

def conflictThrough (active : I → Bool) (i : I) (s : S) : Nat :=
  count (H := H) active (fun j => d.conflict.adjacent i j && H.contains j s)

def HeavyFor (i : I) (s : S) : Prop :=
  d.heavyLimit < d.conflictThrough (fun _ => true) i s

def HeavyPartners (i j : I) : Prop :=
  i ≠ j ∧ d.heavyLimit < count (H := H) (fun _ => true)
    (fun a => d.conflict.adjacent i a && d.conflict.adjacent j a)

/-- A cyclic list of distinct items linked by conflict edges. -/
def IsCycle {m : Nat} (positive : 0 < m) (cycle : Fin m → I) : Prop :=
  (∀ {a b}, cycle a = cycle b → a = b) ∧
    ∀ j : Fin m, d.conflict.adjacent
      (cycle j) (cycle ⟨(j.val + 1) % m, Nat.mod_lt _ positive⟩) = true

/-- The six reasons a sampled item is marked for deletion. -/
inductive Marked (d : ConflictCleanup H) (i : I) : Prop
  | degree {s} : H.contains i s = true →
      d.degreeLimit < slotDegree (H := H) d.sampled s → Marked d i
  | conflict : d.conflictLimit < d.conflictDegree d.sampled i → Marked d i
  | partners {j} : d.sampled j = true → d.HeavyPartners i j → Marked d i
  | heavyOther {j s} : j ≠ i → d.sampled j = true → H.contains i s = true →
      d.HeavyFor j s → Marked d i
  | mixed {s} : ¬ d.HeavyFor i s →
      d.mixedLimit < d.conflictThrough d.sampled i s → Marked d i
  | shortCycle {m} (positive : 0 < m) (cycle : Fin m → I) :
      3 ≤ m → m ≤ 4 → d.IsCycle positive cycle →
      (∀ j, d.sampled (cycle j) = true) →
      (∀ a b, ¬ d.HeavyPartners (cycle a) (cycle b)) →
      (∃ j, cycle j = i) → Marked d i
  | codegree {s t} : s ≠ t → H.contains i s = true → H.contains i t = true →
      2 < slotCodegree (H := H) d.sampled s t → Marked d i

noncomputable def kept (i : I) : Bool :=
  open Classical in decide (d.sampled i = true ∧ ¬ d.Marked i)

theorem kept_iff (i : I) : d.kept i = true ↔ d.sampled i = true ∧ ¬ d.Marked i := by
  classical
  exact decide_eq_true_iff

private theorem sampled_of_kept (i : I) (h : d.kept i = true) : d.sampled i = true :=
  ((d.kept_iff i).mp h).1

private theorem unmarked_of_kept (i : I) (h : d.kept i = true) : ¬ d.Marked i :=
  ((d.kept_iff i).mp h).2

/-- The sampled-slot degree cap holds after all marked items are deleted. -/
theorem kept_slotDegree_le (s : S) :
    slotDegree (H := H) d.kept s ≤ d.degreeLimit := by
  by_cases hle : slotDegree (H := H) d.kept s ≤ d.degreeLimit
  · exact hle
  · have hd : d.degreeLimit < slotDegree (H := H) d.kept s := Nat.lt_of_not_ge hle
    obtain ⟨i, hi, hs⟩ := exists_active_of_count_pos (Nat.zero_lt_of_lt hd)
    have hsamp := Nat.lt_of_lt_of_le hd (count_mono (d.sampled_of_kept) (fun j => H.contains j s))
    exact False.elim (d.unmarked_of_kept i hi (.degree hs hsamp))

/-- Surviving items have conflict degree at most the chosen cap. -/
theorem kept_conflictDegree_le {i : I} (kept : d.kept i = true) :
    d.conflictDegree d.kept i ≤ d.conflictLimit := by
  have hs : d.conflictDegree d.sampled i ≤ d.conflictLimit :=
    Nat.le_of_not_gt (fun h => d.unmarked_of_kept i kept (.conflict h))
  exact Nat.le_trans (count_mono (d.sampled_of_kept) (d.conflict.adjacent i)) hs

/-- Distinct slots have codegree at most two once the sixth deletion
rule has been applied. -/
theorem kept_slotCodegree_le {s t : S} (hne : s ≠ t) :
    slotCodegree (H := H) d.kept s t ≤ 2 := by
  by_cases hle : slotCodegree (H := H) d.kept s t ≤ 2
  · exact hle
  · have hd : 2 < slotCodegree (H := H) d.kept s t := Nat.lt_of_not_ge hle
    obtain ⟨i, hi, hs⟩ := exists_active_of_count_pos (Nat.zero_lt_of_lt hd)
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hs
    have hsamp := Nat.lt_of_lt_of_le hd
      (count_mono (d.sampled_of_kept) (fun j => H.contains j s && H.contains j t))
    exact False.elim (d.unmarked_of_kept i hi (.codegree hne hs ht hsamp))

/-- A surviving item's conflict neighbors through any slot satisfy the
mixed-degree cap. At a heavy slot, they all fail the third deletion rule. -/
theorem kept_conflictThrough_le {i : I} (kept : d.kept i = true) (s : S) :
    d.conflictThrough d.kept i s ≤ d.mixedLimit := by
  classical
  by_cases hheavy : d.HeavyFor i s
  · have hzero : d.conflictThrough d.kept i s = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      obtain ⟨j, hj, h⟩ := exists_active_of_count_pos hpos
      obtain ⟨hjconf, hjslot⟩ := Bool.and_eq_true_iff.mp h
      have hne : i ≠ j := by
        intro he
        subst j
        rw [d.conflict.irreflexive] at hjconf
        contradiction
      exact d.unmarked_of_kept j hj (.heavyOther hne (d.sampled_of_kept i kept) hjslot hheavy)
    rw [hzero]
    exact Nat.zero_le _
  · have hs : d.conflictThrough d.sampled i s ≤ d.mixedLimit :=
      Nat.le_of_not_gt (fun h => d.unmarked_of_kept i kept (.mixed hheavy h))
    exact Nat.le_trans (count_mono (d.sampled_of_kept) _) hs

/-- In the retained conflict graph there is no triangle or quadrilateral.
A heavy partner pair in such a cycle triggers the third rule. Otherwise
the entire cycle triggers the fifth rule. -/
theorem kept_no_short_cycle {m : Nat} (positive : 0 < m) (hm : 3 ≤ m) (hm' : m ≤ 4)
    (cycle : Fin m → I) (hc : d.IsCycle positive cycle)
    (allKept : ∀ j, d.kept (cycle j) = true) : False := by
  classical
  by_cases hheavy : ∃ a b, d.HeavyPartners (cycle a) (cycle b)
  · obtain ⟨a, b, hab⟩ := hheavy
    exact d.unmarked_of_kept _ (allKept a) (.partners (d.sampled_of_kept _ (allKept b)) hab)
  · let j : Fin m := ⟨0, positive⟩
    exact d.unmarked_of_kept _ (allKept j) (.shortCycle positive cycle hm hm' hc
      (fun a => d.sampled_of_kept _ (allKept a)) (fun a b h => hheavy ⟨a,b,h⟩) ⟨j,rfl⟩)


def TouchesDeletion (s : S) : Prop :=
  ∃ i, d.sampled i = true ∧ d.Marked i ∧ H.contains i s = true

noncomputable def markedMeeting (test : List S) : List I :=
  open Classical in
  H.items.filter fun i => decide (d.sampled i = true ∧ d.Marked i ∧
    ∃ s ∈ test, H.contains i s = true)

noncomputable def touchedSlots (test : List S) : List S :=
  open Classical in
  test.filter fun s => decide (d.TouchesDeletion s)

private theorem expanded_length {k : Nat} (uniform : H.IsUniform k) (rows : List I) :
    (rows.flatMap (fun i => H.slots.filter (H.contains i))).length = rows.length * k := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    rw [List.flatMap_cons, List.length_append, uniform i, ih, List.length_cons, Nat.succ_mul]
    omega

/-- A test meets at most kX slots touched by deletions, where X counts
its marked k-uniform items. -/
theorem touchedSlots_le {k : Nat} (uniform : H.IsUniform k) (test : List S)
    (nodup : test.Nodup) :
    (d.touchedSlots test).length ≤ (d.markedMeeting test).length * k := by
  classical
  have hsub : d.touchedSlots test ⊆
      (d.markedMeeting test).flatMap (fun i => H.slots.filter (H.contains i)) := by
    intro s hs
    obtain ⟨hS, hm⟩ := List.mem_filter.mp hs
    obtain ⟨i, hsample, hmarked, hinc⟩ := of_decide_eq_true hm
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_filter.mpr ⟨H.mem_items i, ?_⟩, ?_⟩
    · exact decide_eq_true ⟨hsample, hmarked, s, hS, hinc⟩
    · exact List.mem_filter.mpr ⟨H.mem_slots s, hinc⟩
  exact Nat.le_trans ((List.filter_sublist.nodup nodup).length_le_of_subset hsub)
    (Nat.le_of_eq (expanded_length uniform (d.markedMeeting test)))

private theorem kept_degree_eq_if_untouched (s : S) (h : ¬ d.TouchesDeletion s) :
    slotDegree (H := H) d.kept s = slotDegree (H := H) d.sampled s := by
  unfold slotDegree count
  congr 2
  funext i
  have hn : ¬ (d.sampled i = true ∧ H.contains i s = true ∧ d.Marked i) :=
    fun ⟨hs, hi, hm⟩ => h ⟨i, hs, hm, hi⟩
  cases hi : H.contains i s
  · simp [hi]
  · cases hs : d.sampled i
    · have hk : d.kept i = false := by
        cases hk : d.kept i
        · rfl
        · have hSample := d.sampled_of_kept i hk
          rw [hs] at hSample
          contradiction
      simp [hi, hk]
    · have hk := (d.kept_iff i).mpr ⟨hs, fun hm => hn ⟨hs, hi, hm⟩⟩
      simp [hi, hk]

private theorem length_filter_union {A : Type _} (p q : A → Bool) (xs : List A) :
    (xs.filter fun x => p x || q x).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- Second degree-completion bound. A slot requiring additions either
was already low in the sampled host or lost a marked item. -/
theorem low_degree_after_le {k : Nat} (uniform : H.IsUniform k) (test : List S)
    (nodup : test.Nodup) (threshold : Nat) :
    (test.filter (fun s => decide (slotDegree (H := H) d.kept s < threshold))).length ≤
      (test.filter (fun s => decide (slotDegree (H := H) d.sampled s < threshold))).length +
        (d.markedMeeting test).length * k := by
  classical
  let p : S → Bool :=
    fun s => decide (slotDegree (H := H) d.sampled s < threshold)
  let q : S → Bool := fun s => decide (d.TouchesDeletion s)
  have hsub : test.filter (fun s => decide (slotDegree (H := H) d.kept s < threshold)) ⊆
      test.filter (fun s => p s || q s) := by
    intro s hs
    obtain ⟨htest, hb⟩ := List.mem_filter.mp hs
    have hl : slotDegree (H := H) d.kept s < threshold := of_decide_eq_true hb
    apply List.mem_filter.mpr
    refine ⟨htest, Bool.or_eq_true_iff.mpr ?_⟩
    by_cases hit : d.TouchesDeletion s
    · exact .inr (decide_eq_true hit)
    · rw [d.kept_degree_eq_if_untouched s hit] at hl
      exact .inl (decide_eq_true hl)
  calc
    _ ≤ (test.filter (fun s => p s || q s)).length :=
      (List.filter_sublist.nodup nodup).length_le_of_subset hsub
    _ ≤ (test.filter p).length + (d.touchedSlots test).length := length_filter_union p q test
    _ ≤ _ := Nat.add_le_add_left (d.touchedSlots_le uniform test nodup) _


/-- The retained host, with surviving item identities carried in its type. -/
noncomputable def retained : MultiHypergraph S {i : I // d.kept i = true} :=
  H.restrictItems d.kept

theorem retained_uniform {k : Nat} (h : H.IsUniform k) : d.retained.IsUniform k :=
  H.restrict_uniform h d.kept

theorem retained_degree_le (s : S) : d.retained.degree s ≤ d.degreeLimit := by
  rw [show d.retained.degree s = slotDegree (H := H) d.kept s from H.restrict_degree d.kept s]
  exact d.kept_slotDegree_le s

theorem retained_codegree_le {s t : S} (hne : s ≠ t) : d.retained.codegree s t ≤ 2 := by
  rw [show d.retained.codegree s t = slotCodegree (H := H) d.kept s t from
    H.restrict_codegree d.kept s t]
  exact d.kept_slotCodegree_le hne

end ConflictCleanup



namespace MultiHypergraph

/-- Use ordinary incidence for intersection and use the supplied conflict
graph for the distinct obstruction in the nibble. -/
def nibbleRelations (H : MultiHypergraph S I) (conflict : ItemConflicts I) :
    Nibble.Relations I where
  intersects i j := ∃ s, H.contains i s = true ∧ H.contains j s = true
  conflicts i j := conflict.adjacent i j = true
  intersects_refl := by
    intro i
    obtain ⟨s, h⟩ := H.nonempty_item i
    exact ⟨s,h,h⟩
  intersects_symm := by
    rintro i j ⟨s, hi, hj⟩
    exact ⟨s, hj, hi⟩
  conflicts_symm := by
    intro i j h
    rw [← conflict.symmetric i j]
    exact h

theorem nibble_intersection (H : MultiHypergraph S I) (conflict : ItemConflicts I) (i j : I) :
    (H.nibbleRelations conflict).intersects i j ↔
      ∃ s, H.contains i s = true ∧ H.contains j s = true :=
  Iff.rfl

end MultiHypergraph

namespace ConflictCleanup

variable {H : MultiHypergraph S I} (d : ConflictCleanup H)

/-- The retained items inherit the original conflict relation. -/
def retainedConflicts : ItemConflicts {i : I // d.kept i = true} where
  adjacent i j := d.conflict.adjacent i.val j.val
  symmetric i j := d.conflict.symmetric i.val j.val
  irreflexive i := d.conflict.irreflexive i.val

/-- Initially every item of the retained host is live and no item has
been selected. Later rounds use the verified Nibble.State invariant. -/
noncomputable def initialNibble : Nibble.State (d.retained.nibbleRelations d.retainedConflicts) :=
  Nibble.State.initial (fun _ => True)

end ConflictCleanup

namespace DegreeCompletion

variable {k J : Nat} {zero : Fin k} {deficit : S → Nat}

/-- Conflicts are copied inside each old copy, and no added item has a
conflict. This is the conflict graph on the completed host in Section 13. -/
noncomputable def completedConflicts (conflict : ItemConflicts I) :
    ItemConflicts (CompletedItem I zero J deficit) where
  adjacent i j :=
    match i, j with
    | .inl a, .inl b =>
      open Classical in decide (a.2 = b.2) && conflict.adjacent a.1 b.1
    | _, _ => false
  symmetric := by
    intro i j
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        classical
        change (decide (a.2 = b.2) && conflict.adjacent a.1 b.1) =
          (decide (b.2 = a.2) && conflict.adjacent b.1 a.1)
        by_cases h : a.2 = b.2
        · simp [h, conflict.symmetric a.1 b.1]
        · have h' : b.2 ≠ a.2 := Ne.symm h
          simp [h, h']
      | inr b => rfl
    | inr a => cases j <;> rfl
  irreflexive := by
    intro i
    cases i with
    | inl a =>
      classical
      change (decide (a.2 = a.2) && conflict.adjacent a.1 a.1) = false
      simp [conflict.irreflexive]
    | inr a => rfl

/-- The exact conflict relation inherited by old items in the completed host. -/
theorem completedConflicts_old (conflict : ItemConflicts I) (a b : I × Word k J) :
    (completedConflicts (zero := zero) (deficit := deficit) conflict).adjacent (.inl a) (.inl b) =
      true ↔ a.2 = b.2 ∧ conflict.adjacent a.1 b.1 = true := by
  classical
  change (decide (a.2 = b.2) && conflict.adjacent a.1 b.1) = true ↔ _
  rw [Bool.and_eq_true_iff, decide_eq_true_iff]

/-- Start the round process after degree completion, with all items live. -/
noncomputable def completedNibble (cap : ∀ s, deficit s ≤ J) (H : MultiHypergraph S I)
    (conflict : ItemConflicts I) :
    Nibble.State ((completed (zero := zero) cap H).nibbleRelations (completedConflicts conflict)) :=
  Nibble.State.initial (fun _ => True)

end DegreeCompletion

end WeakTotalColoring
