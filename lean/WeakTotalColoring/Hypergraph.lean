import WeakTotalColoring.Basic

namespace WeakTotalColoring

universe u v

/-- An incidence presentation of a finite multihypergraph. Separate item
identities allow two items to have the same set of slots. -/
structure MultiHypergraph (S : Type u) (I : Type v) where
  slots : List S
  items : List I
  slots_nodup : slots.Nodup
  items_nodup : items.Nodup
  mem_slots : ∀ s, s ∈ slots
  mem_items : ∀ i, i ∈ items
  contains : I → S → Bool
  nonempty_item : ∀ item, ∃ slot, contains item slot = true

namespace MultiHypergraph

variable {S : Type u} {I : Type v} (H : MultiHypergraph S I)

def incident (s : S) : List I := H.items.filter fun i => H.contains i s

def degree (s : S) : Nat := (H.incident s).length

def codegree (s t : S) : Nat := ((H.incident s).filter fun i => H.contains i t).length

def IsUniform (k : Nat) : Prop := ∀ i, (H.slots.filter (H.contains i)).length = k

def IsMatching (chosen : List I) : Prop :=
  chosen.Pairwise (fun a b => ∀ s, H.contains a s = true → H.contains b s = false)

def Covers (chosen : List I) (s : S) : Prop :=
  ∃ i ∈ chosen, H.contains i s = true

def AvoidsConflicts (chosen : List I) (conflict : I → I → Prop) : Prop :=
  chosen.Pairwise (fun a b => ¬ conflict a b)


private def selectedItem (active : I → Bool) (i : I) : Option {j : I // active j = true} :=
  if h : active i = true then some ⟨i,h⟩ else none

private theorem selectedItem_spec {active : I → Bool} {i : I} {j : {j : I // active j = true}}
    (h : selectedItem active i = some j) : i = j.val := by
  unfold selectedItem at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · contradiction

/-- Removing items preserves the slot type and leaves distinct original
item identifiers distinct. -/
def restrictItems (active : I → Bool) : MultiHypergraph S {i : I // active i = true} where
  slots := H.slots
  items := H.items.filterMap (selectedItem active)
  slots_nodup := H.slots_nodup
  items_nodup := by
    apply List.pairwise_filterMap.mpr
    apply H.items_nodup.imp
    intro a b hab x hx y hy he
    exact hab ((selectedItem_spec hx).trans ((congrArg Subtype.val he).trans
      (selectedItem_spec hy).symm))
  mem_slots := H.mem_slots
  mem_items i := List.mem_filterMap.mpr ⟨i.val, H.mem_items i.val, by
    simp [selectedItem, i.property]⟩
  contains i := H.contains i.val
  nonempty_item i := H.nonempty_item i.val

private theorem restrict_filter_length_aux (active pred : I → Bool) (listed : List I) :
    ((listed.filterMap (selectedItem active)).filter (fun i => pred i.val)).length =
      (listed.filter (fun i => active i && pred i)).length := by
  induction listed with
  | nil => simp
  | cons i tail ih =>
    cases h : active i
    · simp [selectedItem, h, ih]
    · cases hb : pred i <;> simp [selectedItem, h, hb, ih]

theorem restrict_filter_length (active pred : I → Bool) :
    (((H.restrictItems active).items).filter (fun i => pred i.val)).length =
      (H.items.filter (fun i => active i && pred i)).length :=
  restrict_filter_length_aux active pred H.items

theorem restrict_degree (active : I → Bool) (s : S) :
    (H.restrictItems active).degree s = (H.items.filter (fun i => active i && H.contains i s)).length :=
  H.restrict_filter_length active (fun i => H.contains i s)

theorem restrict_codegree (active : I → Bool) (s t : S) :
    (H.restrictItems active).codegree s t =
      (H.items.filter (fun i => active i && (H.contains i s && H.contains i t))).length := by
  unfold codegree incident
  rw [List.filter_filter]
  change ((H.restrictItems active).items.filter
      (fun i => H.contains i.val t && H.contains i.val s)).length =
    (H.items.filter (fun i => active i && (H.contains i s && H.contains i t))).length
  simpa only [Bool.and_comm] using
    H.restrict_filter_length active (fun i => H.contains i s && H.contains i t)

theorem restrict_uniform {k : Nat} (h : H.IsUniform k) (active : I → Bool) :
    (H.restrictItems active).IsUniform k :=
  fun i => h i.val

end MultiHypergraph

namespace DegreeCompletion

variable {S : Type u} {I : Type v} {k J : Nat}

abbrev Word (k J : Nat) := Fin J → Fin k
abbrev CopiedSlot (S : Type u) (k J : Nat) := S × Word k J

/-- The added edge along one direction at a base slot. Its coordinate in
that direction is normalized to the distinguished symbol zero. -/
structure AddedItem (zero : Fin k) (J : Nat) (deficit : S → Nat) where
  slot : S
  direction : Fin J
  allowed : direction.val < deficit slot
  fixed : Word k J
  normalized : fixed direction = zero

variable {zero : Fin k} {deficit : S → Nat}

namespace AddedItem

def Contains (a : AddedItem zero J deficit) (x : CopiedSlot S k J) : Prop :=
  x.1 = a.slot ∧ ∀ j, j ≠ a.direction → x.2 j = a.fixed j

/-- The copy at position c along an added edge. -/
def point (a : AddedItem zero J deficit) (c : Fin k) : CopiedSlot S k J :=
  (a.slot, fun j => if j = a.direction then c else a.fixed j)

theorem contains_point (a : AddedItem zero J deficit) (c : Fin k) :
    a.Contains (a.point c) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  simp [point, hj]

theorem point_coordinate (a : AddedItem zero J deficit) (c : Fin k) :
    (a.point c).2 a.direction = c := by simp [point]

theorem point_injective (a : AddedItem zero J deficit) {c d : Fin k}
    (h : a.point c = a.point d) : c = d := by
  rw [← a.point_coordinate c, ← a.point_coordinate d, h]

theorem eq_point_of_contains (a : AddedItem zero J deficit) {x : CopiedSlot S k J}
    (h : a.Contains x) : a.point (x.2 a.direction) = x := by
  apply Prod.ext
  · exact h.1.symm
  · funext j
    by_cases hdir : j = a.direction
    · subst j
      simp [point]
    · simpa [point, hdir] using (h.2 j hdir).symm

theorem eq_of_slot_direction_fixed {a b : AddedItem zero J deficit}
    (hslot : a.slot = b.slot) (hdir : a.direction = b.direction) (hfixed : a.fixed = b.fixed) :
    a = b := by
  cases a
  cases b
  cases hslot
  cases hdir
  cases hfixed
  rfl

/-- Two different copies of slots lie together in at most one added edge. -/
theorem pair_unique {x y : CopiedSlot S k J} (hne : x ≠ y)
    {a b : AddedItem zero J deficit}
    (hax : a.Contains x) (hay : a.Contains y) (hbx : b.Contains x) (hby : b.Contains y) :
    a = b := by
  classical
  have hxySlot : x.1 = y.1 := hax.1.trans hay.1.symm
  have hdiff : ∃ j, x.2 j ≠ y.2 j := by
    by_cases h : ∃ j, x.2 j ≠ y.2 j
    · exact h
    · apply False.elim (hne (Prod.ext hxySlot ?_))
      funext j
      by_cases e : x.2 j = y.2 j
      · exact e
      · exact False.elim (h ⟨j, e⟩)
  obtain ⟨j, hj⟩ := hdiff
  have hDir (c : AddedItem zero J deficit) (hcx : c.Contains x) (hcy : c.Contains y) :
      j = c.direction := by
    by_cases e : j = c.direction
    · exact e
    · exact False.elim (hj ((hcx.2 j e).trans (hcy.2 j e).symm))
  have hab : a.direction = b.direction :=
    (hDir a hax hay).symm.trans (hDir b hbx hby)
  apply eq_of_slot_direction_fixed (hax.1.symm.trans hbx.1) hab
  funext i
  by_cases hi : i = a.direction
  · subst i
    exact a.normalized.trans (hab.symm ▸ b.normalized).symm
  · have hb : i ≠ b.direction := fun e => hi (e.trans hab.symm)
    exact (hax.2 i hi).symm.trans (hbx.2 i hb)

end AddedItem

variable (cap : ∀ s, deficit s ≤ J)

/-- The unique added edge in a given allowed direction through a slot copy. -/
def edgeThrough (x : CopiedSlot S k J) (i : Fin (deficit x.1)) : AddedItem zero J deficit where
  slot := x.1
  direction := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (cap x.1)⟩
  allowed := i.isLt
  fixed j := if j.val = i.val then zero else x.2 j
  normalized := by simp

theorem edgeThrough_contains (x : CopiedSlot S k J) (i : Fin (deficit x.1)) :
    (edgeThrough (zero := zero) cap x i).Contains x := by
  refine ⟨rfl, ?_⟩
  intro j hj
  have hn : j.val ≠ i.val := fun e => hj (Fin.ext e)
  simp [edgeThrough, hn]

theorem edgeThrough_injective (x : CopiedSlot S k J) {i j : Fin (deficit x.1)}
    (h : edgeThrough (zero := zero) cap x i = edgeThrough cap x j) : i = j := by
  apply Fin.ext
  exact congrArg (fun a : AddedItem zero J deficit => a.direction.val) h

theorem edgeThrough_complete (x : CopiedSlot S k J) (a : AddedItem zero J deficit)
    (h : a.Contains x) : ∃ i, edgeThrough cap x i = a := by
  let i : Fin (deficit x.1) :=
    ⟨a.direction.val, by simpa only [h.1] using a.allowed⟩
  refine ⟨i, AddedItem.eq_of_slot_direction_fixed h.1 rfl ?_⟩
  funext j
  by_cases hj : j = a.direction
  · subst j
    exact (edgeThrough (zero := zero) cap x i).normalized.trans a.normalized.symm
  · exact (if_neg (fun e => hj (Fin.ext e))).trans (h.2 j hj)

/-- A duplicate-free enumeration of the added edges through a slot copy. -/
def addedAt (x : CopiedSlot S k J) : List (AddedItem zero J deficit) :=
  (List.finRange (deficit x.1)).map (edgeThrough cap x)

theorem addedAt_length (x : CopiedSlot S k J) : (addedAt (zero := zero) cap x).length = deficit x.1 :=
  by simp [addedAt]

theorem addedAt_nodup (x : CopiedSlot S k J) : (addedAt (zero := zero) cap x).Nodup := by
  unfold addedAt List.Nodup
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange _).imp
  intro i j h hEq
  exact h (edgeThrough_injective cap x hEq)

theorem mem_addedAt {x : CopiedSlot S k J} {a : AddedItem zero J deficit} :
    a ∈ addedAt cap x ↔ a.Contains x := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact edgeThrough_contains cap x i
  · intro h
    obtain ⟨i, rfl⟩ := edgeThrough_complete cap x a h
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩


abbrev CompletedItem (I : Type v) (zero : Fin k) (J : Nat) (deficit : S → Nat) :=
  (I × Word k J) ⊕ AddedItem zero J deficit

variable (H : MultiHypergraph S I)

/-- An original item only contains slots in its own copy of the original host. -/
def completedContains (i : CompletedItem I zero J deficit) (x : CopiedSlot S k J) : Prop :=
  match i with
  | .inl (e, word) => H.contains e x.1 = true ∧ word = x.2
  | .inr a => a.Contains x

/-- The host incidence list at one slot copy, partitioned into original
and added items. -/
def completedAt (x : CopiedSlot S k J) : List (CompletedItem I zero J deficit) :=
  ((H.incident x.1).map fun e => .inl (e, x.2)) ++
    ((addedAt cap x).map Sum.inr)

theorem completedAt_length (x : CopiedSlot S k J) :
    (completedAt (zero := zero) cap H x).length = H.degree x.1 + deficit x.1 := by
  simp [completedAt, MultiHypergraph.degree, addedAt_length]

theorem completedAt_nodup (x : CopiedSlot S k J) :
    (completedAt (zero := zero) cap H x).Nodup := by
  unfold completedAt List.Nodup
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply (List.filter_sublist.nodup H.items_nodup).imp
    intro a b hn he
    injection he with he
    exact hn (congrArg Prod.fst he)
  · apply List.pairwise_map.mpr
    apply (addedAt_nodup (zero := zero) cap x).imp
    intro a b hn he
    injection he with he
    exact hn he
  · intro a ha b hb he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    contradiction

theorem mem_completedAt {x : CopiedSlot S k J} {i : CompletedItem I zero J deficit} :
    i ∈ completedAt cap H x ↔ completedContains H i x := by
  cases i with
  | inl pair =>
    rcases pair with ⟨e, word⟩
    simp [completedAt, completedContains, MultiHypergraph.incident, H.mem_items]
    constructor
    · rintro ⟨i, hin, rfl, he⟩
      exact ⟨hin, he.symm⟩
    · rintro ⟨hin, rfl⟩
      exact ⟨e, hin, rfl, rfl⟩
  | inr a =>
    simp [completedAt, completedContains, mem_addedAt]

noncomputable def completedCodegree (x y : CopiedSlot S k J) : Nat := by
  classical
  exact ((completedAt (zero := zero) cap H x).filter
    (fun i => decide (completedContains H i y))).length

private noncomputable def commonAdded (x y : CopiedSlot S k J) :
    List (AddedItem zero J deficit) := by
  classical
  exact (addedAt cap x).filter (fun i => decide (i.Contains y))

private theorem mem_commonAdded {x y : CopiedSlot S k J} {a : AddedItem zero J deficit} :
    a ∈ commonAdded cap x y ↔ a.Contains x ∧ a.Contains y := by
  simp [commonAdded, mem_addedAt]

private theorem commonAdded_le_one {x y : CopiedSlot S k J} (hne : x ≠ y) :
    (commonAdded (zero := zero) cap x y).length ≤ 1 := by
  cases hl : commonAdded (zero := zero) cap x y with
  | nil => simp
  | cons a items =>
    have hsub : commonAdded (zero := zero) cap x y ⊆ [a] := by
      intro b hb
      have ha : a ∈ commonAdded (zero := zero) cap x y := by simp [hl]
      obtain ⟨hax, hay⟩ := (mem_commonAdded cap).mp ha
      obtain ⟨hbx, hby⟩ := (mem_commonAdded cap).mp hb
      exact List.mem_singleton.mpr (AddedItem.pair_unique hne hbx hby hax hay)
    have hlen := (List.filter_sublist.nodup (addedAt_nodup cap x)).length_le_of_subset hsub
    change (commonAdded (zero := zero) cap x y).length ≤ [a].length at hlen
    simpa [hl] using hlen

private theorem commonAdded_eq_nil {x y : CopiedSlot S k J} (hne : x.1 ≠ y.1) :
    commonAdded (zero := zero) cap x y = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨hx, hy⟩ := (mem_commonAdded cap).mp ha
  exact hne (hx.1.trans hy.1.symm)

/-- Different copies interact only through the added items, so their
codegree is at most one. Within one copy, the original codegree is unchanged. -/
theorem completedCodegree_cases {x y : CopiedSlot S k J} (hne : x ≠ y) :
    (x.2 = y.2 → completedCodegree (zero := zero) cap H x y = H.codegree x.1 y.1) ∧
    (x.2 ≠ y.2 → completedCodegree (zero := zero) cap H x y ≤ 1) := by
  classical
  unfold completedCodegree completedAt
  simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
  change ((x.2 = y.2 → ((H.incident x.1).filter (fun i => decide
      (completedContains (zero := zero) (deficit := deficit) H (.inl (i,x.2)) y))).length +
      (commonAdded cap x y).length = H.codegree x.1 y.1) ∧
    (x.2 ≠ y.2 → ((H.incident x.1).filter (fun i => decide
      (completedContains (zero := zero) (deficit := deficit) H (.inl (i,x.2)) y))).length +
      (commonAdded cap x y).length ≤ 1))
  constructor
  · intro hs
    have hbase : x.1 ≠ y.1 := fun he => hne (Prod.ext he hs)
    have hf : (fun i : I => decide
        (completedContains (zero := zero) (deficit := deficit) H (.inl (i,x.2)) y)) =
        (fun i => H.contains i y.1) := by
      funext i
      simp [completedContains, hs]
    rw [hf, commonAdded_eq_nil cap hbase]
    rfl
  · intro hs
    have hf : (List.filter (fun i => decide
        (completedContains (zero := zero) (deficit := deficit) H (.inl (i,x.2)) y))
        (H.incident x.1)).length = 0 := by
      simp [completedContains, hs]
    rw [hf, Nat.zero_add]
    exact commonAdded_le_one cap hne


private theorem nodup_flatMap_project {A : Type _} {B : Type _}
    {xs : List A} (hxs : xs.Nodup) (f : A → List B) (project : B → A)
    (rows : ∀ a, (f a).Nodup) (projects : ∀ a b, b ∈ f a → project b = a) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => rows a, ?_⟩
  apply hxs.imp
  intro a b hab p hp q hq he
  exact hab ((projects a p hp).symm.trans ((congrArg project he).trans (projects b q hq)))

private theorem nodup_map_injective {A : Type _} {B : Type _}
    {xs : List A} (hxs : xs.Nodup) (f : A → B)
    (injective : ∀ {a b}, f a = f b → a = b) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply hxs.imp
  intro a b hab he
  exact hab (injective he)

def cartesian {A : Type _} {B : Type _} (xs : List A) (ys : List B) :
    List (A × B) :=
  xs.flatMap fun a => ys.map (Prod.mk a)

theorem mem_cartesian {A : Type _} {B : Type _} {xs : List A} {ys : List B} {p : A × B} :
    p ∈ cartesian xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨a,b⟩
  simp [cartesian, Prod.mk.injEq]

theorem cartesian_nodup {A : Type _} {B : Type _} {xs : List A} {ys : List B}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cartesian xs ys).Nodup := by
  exact nodup_flatMap_project hx _ Prod.fst
    (fun a => nodup_map_injective hy (Prod.mk a) (fun h => congrArg Prod.snd h))
    (by intro a p hp; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; rfl)

def words (k : Nat) : (J : Nat) → List (Word k J)
  | 0 => [fun a => a.elim0]
  | J + 1 => (List.finRange k).flatMap fun c => (words k J).map (Fin.cases c)

theorem mem_words (word : Word k J) : word ∈ words k J := by
  induction J with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ J ih =>
    refine List.mem_flatMap.mpr ⟨word 0, List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨fun i => word i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem words_nodup : (words k J).Nodup := by
  induction J with
  | zero => simp [words]
  | succ J ih =>
    apply nodup_flatMap_project (List.nodup_finRange k) _ (fun word : Word k (J + 1) => word 0)
    · intro c
      apply nodup_map_injective ih
      intro a b hab
      exact funext (fun i => congrFun hab i.succ)
    · intro c word hm
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      rfl

private def addedFrom (s : S) (i : Fin (deficit s)) (base : Word k J) :
    Option (AddedItem zero J deficit) :=
  let j : Fin J := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (cap s)⟩
  if h : base j = zero then some ⟨s, j, i.isLt, base, h⟩ else none

private theorem addedFrom_fields {s : S} {i : Fin (deficit s)} {word : Word k J}
    {a : AddedItem zero J deficit} (h : addedFrom cap s i word = some a) :
    a.slot = s ∧ a.direction.val = i.val ∧ a.fixed = word := by
  unfold addedFrom at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

private def addedRow (s : S) (i : Fin (deficit s)) : List (AddedItem zero J deficit) :=
  (words k J).filterMap (addedFrom cap s i)

private theorem addedRow_nodup (s : S) (i : Fin (deficit s)) :
    (addedRow (zero := zero) cap s i).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply (words_nodup (k := k) (J := J)).imp
  intro a b hab x hx y hy hxy
  have ha := (addedFrom_fields cap hx).2.2
  have hb := (addedFrom_fields cap hy).2.2
  exact hab (ha.symm.trans ((congrArg AddedItem.fixed hxy).trans hb))

private def addedAtBaseSlot (s : S) : List (AddedItem zero J deficit) :=
  (List.finRange (deficit s)).flatMap (addedRow cap s)

private theorem addedAtBaseSlot_nodup (s : S) :
    (addedAtBaseSlot (zero := zero) cap s).Nodup := by
  unfold addedAtBaseSlot
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => addedRow_nodup cap s i, ?_⟩
  apply (List.nodup_finRange (deficit s)).imp
  intro i j hij a ha b hb heq
  obtain ⟨wa, _, ha⟩ := List.mem_filterMap.mp ha
  obtain ⟨wb, _, hb⟩ := List.mem_filterMap.mp hb
  have hai := (addedFrom_fields cap ha).2.1
  have hbj := (addedFrom_fields cap hb).2.1
  exact hij (Fin.ext (hai.symm.trans ((congrArg (fun x => x.direction.val) heq).trans hbj)))

private def allAdded : List (AddedItem zero J deficit) :=
  H.slots.flatMap (addedAtBaseSlot cap)

private theorem allAdded_nodup : (allAdded (zero := zero) cap H).Nodup := by
  apply nodup_flatMap_project H.slots_nodup _ AddedItem.slot (addedAtBaseSlot_nodup cap)
  intro s a ha
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨word, _, hw⟩ := List.mem_filterMap.mp hi
  exact (addedFrom_fields cap hw).1

private theorem mem_allAdded (a : AddedItem zero J deficit) : a ∈ allAdded cap H := by
  apply List.mem_flatMap.mpr
  refine ⟨a.slot, H.mem_slots _, ?_⟩
  apply List.mem_flatMap.mpr
  let i : Fin (deficit a.slot) := ⟨a.direction.val, a.allowed⟩
  refine ⟨i, List.mem_finRange i, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨a.fixed, mem_words a.fixed, ?_⟩
  unfold addedFrom
  rw [dif_pos a.normalized]

/-- The finite copied-and-completed multihypergraph used in Section 13.
Original items retain their identity and added items carry a distinct tag. -/
noncomputable def completed : MultiHypergraph (CopiedSlot S k J) (CompletedItem I zero J deficit) where
  slots := cartesian H.slots (words k J)
  items := ((cartesian H.items (words k J)).map Sum.inl) ++ ((allAdded cap H).map Sum.inr)
  slots_nodup := cartesian_nodup H.slots_nodup words_nodup
  items_nodup := by
    apply List.pairwise_append.mpr
    exact ⟨nodup_map_injective (cartesian_nodup H.items_nodup words_nodup) Sum.inl Sum.inl.inj,
      nodup_map_injective (allAdded_nodup cap H) Sum.inr Sum.inr.inj,
      fun x hx y hy h => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        contradiction⟩
  mem_slots x := mem_cartesian.mpr ⟨H.mem_slots x.1, mem_words x.2⟩
  mem_items := by
    intro i
    cases i with
    | inl e =>
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨e, mem_cartesian.mpr ⟨H.mem_items e.1, mem_words e.2⟩, rfl⟩)
    | inr a =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨a, mem_allAdded cap H a, rfl⟩)
  contains := fun i x => open Classical in decide (completedContains H i x)
  nonempty_item := by
    classical
    intro i
    cases i with
    | inl e =>
      obtain ⟨s, hs⟩ := H.nonempty_item e.1
      exact ⟨(s, e.2), decide_eq_true ⟨hs, rfl⟩⟩
    | inr a =>
      exact ⟨a.point zero, decide_eq_true (a.contains_point zero)⟩

theorem completed_incident_perm (x : CopiedSlot S k J) :
    ((completed (zero := zero) cap H).incident x).Perm (completedAt cap H x) := by
  apply (List.perm_ext_iff_of_nodup
    (List.filter_sublist.nodup (completed cap H).items_nodup) (completedAt_nodup cap H x)).mpr
  intro i
  rw [mem_completedAt]
  rw [List.mem_filter]
  simp only [(completed cap H).mem_items i, true_and]
  classical
  exact decide_eq_true_iff

/-- Each slot in each copy gains precisely its prescribed deficit. -/
theorem completed_degree (x : CopiedSlot S k J) :
    (completed (zero := zero) cap H).degree x = H.degree x.1 + deficit x.1 :=
  (completed_incident_perm (zero := zero) cap H x).length_eq.trans
    (completedAt_length cap H x)

/-- Codegrees of the completed host agree with the incidence count for
each pair of slots. -/
theorem completed_codegree (x y : CopiedSlot S k J) :
    (completed (zero := zero) cap H).codegree x y =
      completedCodegree (zero := zero) cap H x y :=
  ((completed_incident_perm (zero := zero) cap H x).filter
    ((completed (zero := zero) cap H).contains · y)).length_eq


theorem completed_contains_iff (i : CompletedItem I zero J deficit) (x : CopiedSlot S k J) :
    (completed cap H).contains i x = true ↔ completedContains H i x := by
  classical
  exact decide_eq_true_iff

/-- Copying and adding the coordinate lines preserves uniformity. -/
theorem completed_uniform (h : H.IsUniform k) : (completed (zero := zero) cap H).IsUniform k := by
  intro item
  cases item with
  | inl pair =>
    let list := (H.slots.filter (H.contains pair.1)).map (fun s => (s, pair.2))
    have hList : list.Nodup :=
      nodup_map_injective (List.filter_sublist.nodup H.slots_nodup) _
        (fun e => congrArg Prod.fst e)
    have hPerm : ((completed (zero := zero) cap H).slots.filter
        ((completed (zero := zero) cap H).contains (.inl pair))).Perm list := by
      apply (List.perm_ext_iff_of_nodup
        (List.filter_sublist.nodup (completed cap H).slots_nodup) hList).mpr
      intro x
      constructor
      · intro hx
        obtain ⟨_, hx⟩ := List.mem_filter.mp hx
        have hinc : H.contains pair.1 x.1 = true ∧ pair.2 = x.2 :=
          (completed_contains_iff cap H (.inl pair) x).mp hx
        exact List.mem_map.mpr ⟨x.1, List.mem_filter.mpr ⟨H.mem_slots _, hinc.1⟩,
          Prod.ext rfl hinc.2⟩
      · intro hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact List.mem_filter.mpr ⟨(completed cap H).mem_slots _,
          (completed_contains_iff cap H (.inl pair) _).mpr ⟨(List.mem_filter.mp hs).2, rfl⟩⟩
    exact hPerm.length_eq.trans (by simpa only [list, List.length_map] using h pair.1)
  | inr a =>
    let list := (List.finRange k).map a.point
    have hList : list.Nodup := nodup_map_injective (List.nodup_finRange k) _ a.point_injective
    have hPerm : ((completed (zero := zero) cap H).slots.filter
        ((completed cap H).contains (.inr a))).Perm list := by
      apply (List.perm_ext_iff_of_nodup
        (List.filter_sublist.nodup (completed cap H).slots_nodup) hList).mpr
      intro x
      constructor
      · intro hx
        obtain ⟨_, hx⟩ := List.mem_filter.mp hx
        have hinc : a.Contains x := (completed_contains_iff cap H (.inr a) x).mp hx
        exact List.mem_map.mpr ⟨x.2 a.direction, List.mem_finRange _, a.eq_point_of_contains hinc⟩
      · intro hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact List.mem_filter.mpr ⟨(completed cap H).mem_slots _,
          (completed_contains_iff cap H (.inr a) _).mpr (a.contains_point c)⟩
    exact hPerm.length_eq.trans (by simp [list])

/-- An old codegree bound changes only to allow a cross-copy codegree of one. -/
theorem completed_codegree_bound (B : Nat)
    (oldBound : ∀ {s t}, s ≠ t → H.codegree s t ≤ B)
    {x y : CopiedSlot S k J} (hne : x ≠ y) :
    (completed (zero := zero) cap H).codegree x y ≤ max B 1 := by
  rw [completed_codegree]
  classical
  by_cases hs : x.2 = y.2
  · rw [(completedCodegree_cases (zero := zero) cap H hne).1 hs]
    have hn : x.1 ≠ y.1 := fun he => hne (Prod.ext he hs)
    exact Nat.le_trans (oldBound hn) (Nat.le_max_left _ _)
  · exact Nat.le_trans ((completedCodegree_cases (zero := zero) cap H hne).2 hs)
      (Nat.le_max_right _ _)

end DegreeCompletion

end WeakTotalColoring
