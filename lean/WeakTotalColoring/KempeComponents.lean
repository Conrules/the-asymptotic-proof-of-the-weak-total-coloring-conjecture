import WeakTotalColoring.Kempe

namespace WeakTotalColoring

universe u

namespace Walk

variable {V : Type u} {R : V → V → Prop} {x y : V} {n : Nat}

/-- The vertex list of a walk including both endpoints. -/
def fullVertices (path : Walk R x y n) : List V := path.vertices ++ [y]

@[simp] theorem fullVertices_nil (x : V) : (Walk.nil (R := R) x).fullVertices = [x] := rfl

@[simp] theorem fullVertices_cons {a : V} (edge : R x a) (tail : Walk R a y n) :
    (Walk.cons edge tail).fullVertices = x :: tail.fullVertices := rfl

theorem end_mem_fullVertices (path : Walk R x y n) : y ∈ path.fullVertices := by
  simp [fullVertices]

theorem start_mem_fullVertices (path : Walk R x y n) : x ∈ path.fullVertices := by
  cases path <;> simp

private theorem suffix_of_mem_fullVertices (path : Walk R x y n) (simple : path.fullVertices.Nodup)
    {z : V} (mem : z ∈ path.fullVertices) :
    ∃ k, ∃ suffix : Walk R z y k, suffix.fullVertices.Nodup := by
  induction path with
  | nil x =>
    simp only [fullVertices_nil, List.mem_singleton] at mem
    subst z
    exact ⟨0, .nil x, by simp⟩
  | @cons x a y n edge tail ih =>
    rw [fullVertices_cons, List.mem_cons] at mem
    rcases mem with heq | mem
    · subst z
      exact ⟨n + 1, .cons edge tail, simple⟩
    · exact ih (List.nodup_cons.mp simple).2 mem

/-- A reachable vertex has a walk with no repeated vertex. -/
theorem exists_simple_of_reachable (reachable : Reachable R x y) :
    ∃ k, ∃ path : Walk R x y k, path.fullVertices.Nodup := by
  obtain ⟨k, ⟨path⟩⟩ := reachable
  induction path with
  | nil x => exact ⟨0, .nil x, by simp⟩
  | @cons x a y n edge tail ih =>
    obtain ⟨m, simpleTail, simple⟩ := ih
    by_cases appears : x ∈ simpleTail.fullVertices
    · exact suffix_of_mem_fullVertices simpleTail simple appears
    · exact ⟨m + 1, .cons edge simpleTail, List.nodup_cons.mpr ⟨appears, simple⟩⟩

/-- A vertex with exactly one neighbor. -/
def IsLeaf (R : V → V → Prop) (x : V) : Prop :=
  ∃ a, R x a ∧ ∀ b, R x b → b = a

/-- Two different neighbors of a vertex exhaust its neighbors. -/
def AtMostTwoNeighbors (R : V → V → Prop) : Prop :=
  ∀ {x a b}, R x a → R x b → a ≠ b → ∀ {c}, R x c → c = a ∨ c = b

private theorem start_neighbor_on_path (path : Walk R x y n) (hne : x ≠ y) :
    ∃ a, R x a ∧ a ∈ path.fullVertices := by
  cases path with
  | nil x => exact False.elim (hne rfl)
  | cons edge tail => exact ⟨_, edge, List.mem_cons_of_mem _ tail.start_mem_fullVertices⟩

private theorem end_neighbor_on_path (symm : ∀ {a b}, R a b → R b a)
    (path : Walk R x y n) (hne : x ≠ y) : ∃ a, R y a ∧ a ∈ path.fullVertices := by
  induction path with
  | nil x => exact False.elim (hne rfl)
  | @cons x a y n edge tail ih =>
    by_cases heq : a = y
    · exact ⟨x, heq ▸ symm edge, List.mem_cons_self⟩
    · obtain ⟨b, hedge, hmem⟩ := ih heq
      exact ⟨b, hedge, List.mem_cons_of_mem _ hmem⟩

private theorem internal_neighbors_on_path (symm : ∀ {a b}, R a b → R b a)
    (path : Walk R x y n) (simple : path.fullVertices.Nodup) {z : V}
    (hmem : z ∈ path.fullVertices) (hx : z ≠ x) (hy : z ≠ y) :
    ∃ a b, R z a ∧ R z b ∧ a ≠ b ∧ a ∈ path.fullVertices ∧ b ∈ path.fullVertices := by
  induction path with
  | nil => simp_all
  | @cons x v y n edge tail ih =>
    have hz : z ∈ tail.fullVertices := (List.mem_cons.mp hmem).resolve_left hx
    have hnd := List.nodup_cons.mp simple
    by_cases heq : z = v
    · subst z
      obtain ⟨b, hb, hbtail⟩ := start_neighbor_on_path tail hy
      exact ⟨x, b, symm edge, hb, (fun heq => hnd.1 (heq ▸ hbtail)),
        List.mem_cons_self, List.mem_cons_of_mem _ hbtail⟩
    · obtain ⟨a, b, ha, hb, hab, hamem, hbmem⟩ := ih hnd.2 hz heq hy
      exact ⟨a, b, ha, hb, hab, List.mem_cons_of_mem _ hamem, List.mem_cons_of_mem _ hbmem⟩

private theorem leaf_path_closed (symm : ∀ {a b}, R a b → R b a)
    (hdegree : AtMostTwoNeighbors R) (path : Walk R x y n) (simple : path.fullVertices.Nodup)
    (hx : IsLeaf R x) (hy : IsLeaf R y) (hne : x ≠ y) :
    ∀ {a b}, a ∈ path.fullVertices → R a b → b ∈ path.fullVertices := by
  intro a b ha h
  by_cases heqx : a = x
  · subst a
    obtain ⟨neighbor, hadj, hmem⟩ := start_neighbor_on_path path hne
    obtain ⟨w, _, unique⟩ := hx
    have heq := (unique b h).trans (unique neighbor hadj).symm
    exact heq ▸ hmem
  · by_cases heqy : a = y
    · subst a
      obtain ⟨neighbor, hadj, hmem⟩ := end_neighbor_on_path symm path hne
      obtain ⟨w, _, unique⟩ := hy
      have heq := (unique b h).trans (unique neighbor hadj).symm
      exact heq ▸ hmem
    · obtain ⟨prev, next, hp, hn, hpn, hprev, hnext⟩ := internal_neighbors_on_path symm path simple ha heqx heqy
      rcases hdegree hp hn hpn h with h | h
      · exact h ▸ hprev
      · exact h ▸ hnext

private theorem closed_under_walk {S : V → Prop} (closed : ∀ {a b}, S a → R a b → S b)
    (path : Walk R x y n) (hx : S x) : S y := by
  induction path with
  | nil => exact hx
  | cons edge tail ih => exact ih (closed hx edge)

private theorem reachable_reverse {a b : V} (symm : ∀ {a b}, R a b → R b a)
    (reach : Reachable R a b) : Reachable R b a := by
  obtain ⟨n, ⟨p⟩⟩ := reach
  exact ⟨n, ⟨p.reverse (fun _ _ h => symm h)⟩⟩

private theorem reachable_trans {a b c : V} (hab : Reachable R a b) (hbc : Reachable R b c) :
    Reachable R a c := by
  obtain ⟨i, ⟨p⟩⟩ := hab
  obtain ⟨j, ⟨q⟩⟩ := hbc
  exact ⟨j + i, ⟨p.append q⟩⟩

/-- If a component of a degree-at-most-two relation contains two distinct leaves, these are
    its only leaves. The simple path joining them is closed under taking neighbors. -/
theorem leaf_eq_endpoint {a b root z : V} (symm : ∀ {a b}, R a b → R b a)
    (hdegree : AtMostTwoNeighbors R) (ha : Reachable R root a) (hb : Reachable R root b)
    (hz : Reachable R root z) (leafA : IsLeaf R a) (leafB : IsLeaf R b) (leafZ : IsLeaf R z)
    (hne : a ≠ b) : z = a ∨ z = b := by
  have toRoot := reachable_reverse (R := R) (fun h => symm h) ha
  obtain ⟨n, path, simple⟩ := exists_simple_of_reachable (reachable_trans toRoot hb)
  have hclosed : ∀ {s t}, s ∈ path.fullVertices → R s t → t ∈ path.fullVertices :=
    fun hs ht => leaf_path_closed symm hdegree path simple leafA leafB hne hs ht
  obtain ⟨m, ⟨pz⟩⟩ := reachable_trans toRoot hz
  have hmem := closed_under_walk (R := R) (S := fun v => v ∈ path.fullVertices)
    (fun hs ht => hclosed hs ht) pz path.start_mem_fullVertices
  by_cases hza : z = a
  · exact Or.inl hza
  · by_cases hzb : z = b
    · exact Or.inr hzb
    · obtain ⟨u, v, hu, hv, huv, _, _⟩ := internal_neighbors_on_path symm path simple hmem hza hzb
      obtain ⟨r, _, unique⟩ := leafZ
      exact False.elim (huv ((unique u hu).trans (unique v hv).symm))

/-- A component of a degree-at-most-two relation has at most two leaves. -/
theorem exists_list_covering_component_leaves (symm : ∀ {a b}, R a b → R b a)
    (hdegree : AtMostTwoNeighbors R) (root : V) :
    ∃ leaves : List V, leaves.Nodup ∧ leaves.length ≤ 2 ∧
      ∀ x, Reachable R root x → IsLeaf R x → x ∈ leaves := by
  classical
  by_cases anyLeaf : ∃ a, Reachable R root a ∧ IsLeaf R a
  · obtain ⟨a, ha, la⟩ := anyLeaf
    by_cases otherLeaf : ∃ b, b ≠ a ∧ Reachable R root b ∧ IsLeaf R b
    · obtain ⟨b, hne, hb, lb⟩ := otherLeaf
      refine ⟨[a, b], by simp [Ne.symm hne], by simp, ?_⟩
      intro z hz lz
      simpa using leaf_eq_endpoint symm hdegree ha hb hz la lb lz (Ne.symm hne)
    · refine ⟨[a], by simp, by simp, ?_⟩
      intro z hz lz
      by_cases heq : z = a
      · simp [heq]
      · exact False.elim (otherLeaf ⟨z, heq, hz, lz⟩)
  · exact ⟨[], by simp, by simp, fun x hx lx => False.elim (anyLeaf ⟨x, hx, lx⟩)⟩

end Walk

namespace EdgeColoring

variable {V : Type u} {G : Graph V} {D : Nat} (old : EdgeColoring G (Fin (D + 1)))

/-- The unique absent color in the old palette at a vertex of a regular graph. -/
noncomputable def missingColor (regular : G.Regular D) (v : V) : Fin (D + 1) :=
  Classical.choose (old.unique_missing_color regular v)

theorem missingColor_isMissing (regular : G.Regular D) (v : V) :
    old.IsMissing v (old.missingColor regular v) :=
  (Classical.choose_spec (old.unique_missing_color regular v)).1

theorem eq_missingColor_of_isMissing (regular : G.Regular D) {v : V} {c : Fin (D + 1)}
    (h : old.IsMissing v c) : c = old.missingColor regular v :=
  (Classical.choose_spec (old.unique_missing_color regular v)).2 c h

end EdgeColoring

namespace Kempe

variable {V : Type u} {G : Graph V} {C : Type v} (old : EdgeColoring G C) (a b : C)

/-- Proper edge coloring gives at most two neighbors at each vertex of a two-color component. -/
theorem usesPair_atMostTwoNeighbors : Walk.AtMostTwoNeighbors (UsesPair old a b) := by
  classical
  intro x u v hu hv huv w hw
  by_cases hwu : w = u
  · exact Or.inl hwu
  · by_cases hwv : w = v
    · exact Or.inr hwv
    · obtain ⟨eu, cu⟩ := hu
      obtain ⟨ev, cv⟩ := hv
      obtain ⟨ew, cw⟩ := hw
      have neuv := old.proper x u v eu ev huv
      have newu := old.proper x w u ew eu hwu
      have newv := old.proper x w v ew ev hwv
      rcases cu with cu | cu <;> rcases cv with cv | cv <;> rcases cw with cw | cw <;> simp_all

private theorem leaf_of_first_missing {x : V} (missing : old.IsMissing x a)
    (present : ¬old.IsMissing x b) : Walk.IsLeaf (UsesPair old a b) x := by
  obtain ⟨y, hxy, color, unique⟩ := old.unique_neighbor_of_not_missing present
  refine ⟨y, ⟨hxy, Or.inr color⟩, ?_⟩
  rintro z ⟨hxz, hz | hz⟩
  · exact False.elim (missing z hxz hz)
  · exact unique z hxz hz

private theorem leaf_of_second_missing {x : V} (present : ¬old.IsMissing x a)
    (missing : old.IsMissing x b) : Walk.IsLeaf (UsesPair old a b) x := by
  obtain ⟨y, hxy, color, unique⟩ := old.unique_neighbor_of_not_missing present
  refine ⟨y, ⟨hxy, Or.inl color⟩, ?_⟩
  rintro z ⟨hxz, hz | hz⟩
  · exact unique z hxz hz
  · exact False.elim (missing z hxz hz)

variable {D : Nat} (coloring : EdgeColoring G (Fin (D + 1))) (c d : Fin (D + 1))

theorem interchangeAt_missingColor_of_reachable (regular : G.Regular D) {root x : V}
    (inside : Walk.Reachable (UsesPair coloring c d) root x) :
    (interchangeAt coloring c d root).missingColor regular x = swap c d (coloring.missingColor regular x) := by
  apply Eq.symm
  apply (interchangeAt coloring c d root).eq_missingColor_of_isMissing regular
  exact (missing_inside (component_closed coloring c d root) inside _).mpr (coloring.missingColor_isMissing regular x)

theorem interchangeAt_missingColor_of_not_reachable (regular : G.Regular D) {root x : V}
    (outside : ¬Walk.Reachable (UsesPair coloring c d) root x) :
    (interchangeAt coloring c d root).missingColor regular x = coloring.missingColor regular x := by
  apply Eq.symm
  apply (interchangeAt coloring c d root).eq_missingColor_of_isMissing regular
  exact (missing_outside (component_closed coloring c d root) outside _).mpr (coloring.missingColor_isMissing regular x)

theorem changed_missingColor_is_leaf (regular : G.Regular D) {root x : V}
    (changed : (interchangeAt coloring c d root).missingColor regular x ≠ coloring.missingColor regular x) :
    Walk.Reachable (UsesPair coloring c d) root x ∧ Walk.IsLeaf (UsesPair coloring c d) x := by
  classical
  have inside : Walk.Reachable (UsesPair coloring c d) root x := by
    by_cases hr : Walk.Reachable (UsesPair coloring c d) root x
    · exact hr
    · exact False.elim (changed (interchangeAt_missingColor_of_not_reachable coloring c d regular hr))
  refine ⟨inside, ?_⟩
  rw [interchangeAt_missingColor_of_reachable coloring c d regular inside] at changed
  have oldMissing := coloring.missingColor_isMissing regular x
  by_cases hc : coloring.missingColor regular x = c
  · have hdc : d ≠ c := by simpa only [hc, swap_left] using changed
    have present : ¬coloring.IsMissing x d := fun hd =>
      hdc ((coloring.eq_missingColor_of_isMissing regular hd).trans hc)
    exact leaf_of_first_missing coloring c d (hc ▸ oldMissing) present
  · by_cases hd : coloring.missingColor regular x = d
    · have hcd : c ≠ d := by simpa only [hd, swap_right] using changed
      have present : ¬coloring.IsMissing x c := fun hc =>
        hcd ((coloring.eq_missingColor_of_isMissing regular hc).trans hd)
      exact leaf_of_second_missing coloring c d present (hd ▸ oldMissing)
    · exact False.elim (changed (swap_other hc hd))

/-- For distinct colors, the vertices whose missing color changes are precisely the leaves
    of the chosen two-color component. -/
theorem changed_missingColor_iff_component_leaf (regular : G.Regular D) {root x : V} (distinct : c ≠ d) :
    ((interchangeAt coloring c d root).missingColor regular x ≠ coloring.missingColor regular x) ↔
      Walk.Reachable (UsesPair coloring c d) root x ∧ Walk.IsLeaf (UsesPair coloring c d) x := by
  refine ⟨changed_missingColor_is_leaf coloring c d regular, ?_⟩
  rintro ⟨inside, leaf⟩
  rw [interchangeAt_missingColor_of_reachable coloring c d regular inside]
  classical
  by_cases hc : coloring.IsMissing x c
  · rw [← coloring.eq_missingColor_of_isMissing regular hc, swap_left]
    exact Ne.symm distinct
  · by_cases hd : coloring.IsMissing x d
    · rw [← coloring.eq_missingColor_of_isMissing regular hd, swap_right]
      exact distinct
    · obtain ⟨u, hu, colorU, _⟩ := coloring.unique_neighbor_of_not_missing hc
      obtain ⟨v, hv, colorV, _⟩ := coloring.unique_neighbor_of_not_missing hd
      obtain ⟨neighbor, _, unique⟩ := leaf
      have h := (unique u ⟨hu, .inl colorU⟩).trans (unique v ⟨hv, .inr colorV⟩).symm
      subst v
      exact False.elim (distinct (colorU.symm.trans colorV))

/-- One component interchange affects the unique missing color at at most two vertices. -/
theorem interchangeAt_changes_at_most_two (regular : G.Regular D) (root : V) :
    ∃ affected : List V, affected.Nodup ∧ affected.length ≤ 2 ∧
      ∀ x, (interchangeAt coloring c d root).missingColor regular x ≠ coloring.missingColor regular x →
        x ∈ affected := by
  obtain ⟨vertices, hnd, hsz, hcover⟩ := Walk.exists_list_covering_component_leaves
    (R := UsesPair coloring c d) (fun h => usesPair_symm coloring c d h)
    (usesPair_atMostTwoNeighbors coloring c d) root
  refine ⟨vertices, hnd, hsz, ?_⟩
  intro x hx
  obtain ⟨reach, leaf⟩ := changed_missingColor_is_leaf coloring c d regular hx
  exact hcover x reach leaf

end Kempe

end WeakTotalColoring
