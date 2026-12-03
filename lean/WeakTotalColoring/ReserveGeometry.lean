import WeakTotalColoring.Reserve

namespace WeakTotalColoring

universe u v

variable {V : Type u} {C : Type v} {G : Graph V} {n : Nat}
variable {old : EdgeColoring G C} {missing : V → C}

/-- A legal two-edge reserve option replaces one edge by the target's
missing color and the other edge by the extra color. Each center
occurs at most once among the options of a target. -/
structure ReserveGeometry (old : EdgeColoring G C) (missing : V → C) (n : Nat) where
  count : Fin n → Nat
  target : Fin n → V
  center : ∀ x, Fin (count x) → V
  terminal : ∀ x, Fin (count x) → V
  target_adj : ∀ x i, G.Adj (center x i) (target x)
  terminal_adj : ∀ x i, G.Adj (center x i) (terminal x i)
  shifted : ∀ x i, old.color (center x i) (terminal x i) (terminal_adj x i) = missing (target x)
  center_injective : ∀ {x i j}, center x i = center x j → i = j

namespace ReserveGeometry

variable (d : ReserveGeometry old missing n)

private theorem neighbor_injective {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (h : old.color a b hab = old.color a c hac) : b = c := by
  classical
  by_cases he : b = c
  · exact he
  · exact False.elim (old.proper a b c hab hac he h)

private theorem center_eq_of_shared_terminal {x y a b : V} {c : C}
    (hax : G.Adj a x) (hby : G.Adj b y) (ht : x = y)
    (hca : old.color a x hax = c) (hcb : old.color b y hby = c) :
    a = b := by
  subst y
  exact neighbor_injective (G.adj_symm hax) (G.adj_symm hby)
    ((old.symm a x hax).symm.trans (hca.trans (hcb.symm.trans (old.symm b x hby))))

theorem terminal_injective {x : Fin n} {i j : Fin (d.count x)}
    (h : d.terminal x i = d.terminal x j) : i = j :=
  d.center_injective (center_eq_of_shared_terminal (d.terminal_adj x i) (d.terminal_adj x j) h
    (d.shifted x i) (d.shifted x j))

def options : ReserveOptions G C n where
  count := d.count
  target := d.target
  endpoints x i := (d.center x i, d.terminal x i)
  color x i := old.color (d.center x i) (d.target x) (d.target_adj x i)

theorem color_injective {x : Fin n} {i j : Fin (d.count x)}
    (h : d.options.color x i = d.options.color x j) : i = j := by
  apply d.center_injective
  apply neighbor_injective (G.adj_symm (d.target_adj x i)) (G.adj_symm (d.target_adj x j))
  exact (old.symm _ _ (d.target_adj x i)).symm.trans
    (h.trans (old.symm _ _ (d.target_adj x j)))

private theorem FinTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h : i.val = 0 ∨ i.val = 1 := by omega
  exact h.elim (fun h => .inl (Fin.ext h)) (fun h => .inr (Fin.ext h))

private def twoLeaves {A : Type _} (a b : A) (i : Fin 2) : A :=
  if i = 0 then a else b

private def twoNext (i : Fin 2) : Option (Fin 2) :=
  if i = 0 then some 1 else none

private theorem target_ne_terminal {a x y : V} (hy : G.Adj a y)
    (hc : old.color a y hy = missing x)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) : x ≠ y := by
  intro h
  subst x
  exact absent y a (G.adj_symm hy) ((old.symm a y hy).symm.trans hc)

/-- Lemma 12.1's completion move at a target x, with its terminal as
the second leaf. Only the target is assigned a vertex color. -/
def reserveStar (x : Fin n) (i : Fin (d.count x))
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) :
    StarOperation old missing where
  center := d.center x i
  size := 2
  leaf := twoLeaves (d.target x) (d.terminal x i)
  leaf_adj j := by
    rcases FinTwo j with rfl | rfl
    · simpa [twoLeaves] using d.target_adj x i
    · simpa [twoLeaves] using d.terminal_adj x i
  leaf_injective := by
    intro j k hk
    have hne := target_ne_terminal (d.terminal_adj x i) (d.shifted x i) absent
    rcases FinTwo j with rfl | rfl <;> rcases FinTwo k with rfl | rfl
    · rfl
    · exact False.elim (hne (by simpa [twoLeaves] using hk))
    · exact False.elim (hne (by simpa [twoLeaves] using hk.symm))
    · rfl
  next := twoNext
  next_injective := by
    intro j k t hj hk
    rcases FinTwo j with rfl | rfl <;> rcases FinTwo k with rfl | rfl <;>
      simp [twoNext] at *
  isTarget j := j = 0
  internal_target := by
    intro j k hj
    rcases FinTwo j with h | h
    · exact h
    · simp [twoNext, h] at hj
  shifted_color := by
    intro j k hj
    rcases FinTwo j with rfl | rfl
    · have hk : k = 1 := by simpa [twoNext, eq_comm] using hj
      subst k
      exact d.shifted x i
    · simp [twoNext] at hj

@[simp] theorem reserveStar_center (x : Fin n) (i : Fin (d.count x)) (absent) :
    (d.reserveStar x i absent).center = d.center x i := rfl

@[simp] theorem reserveStar_target (x : Fin n) (i : Fin (d.count x)) (absent) :
    (d.reserveStar x i absent).leaf (0 : Fin 2) = d.target x := rfl

@[simp] theorem reserveStar_terminal (x : Fin n) (i : Fin (d.count x)) (absent) :
    (d.reserveStar x i absent).leaf (1 : Fin 2) = d.terminal x i := rfl

@[simp] theorem reserveStar_terminal_next (x : Fin n) (i : Fin (d.count x)) (absent) :
    (d.reserveStar x i absent).next (1 : Fin 2) = none := rfl

private theorem length_at_most_one {A : Type _} {l : List A} (h : l.Nodup)
    (unique : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    apply h.length_le_of_subset (l₂ := [a])
    intro b hb
    exact List.mem_singleton.mpr (unique b hb a List.mem_cons_self)

private theorem count_union_le {A : Type _} (xs : List A) (p q : A → Bool) :
    (xs.filter fun a => p a || q a).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hp : p a <;> cases hq : q a <;> simp [hp,hq] <;> omega

/-- Among one target's options, a fixed vertex occurs at most once as
center and at most once as terminal. -/
theorem endpoint_count_le [DecidableEq V] (x : Fin n) (z : V) :
    ((d.options.choicesAt x).filter (fun a => decide (d.options.uses a z))).length ≤ 2 := by
  let p : d.options.Choice → Bool := fun a => decide (d.center a.1 a.2 = z)
  let q : d.options.Choice → Bool := fun a => decide (d.terminal a.1 a.2 = z)
  have hp : ((d.options.choicesAt x).filter p).length ≤ 1 := by
    apply length_at_most_one (List.filter_sublist.nodup (d.options.choicesAt_nodup x))
    intro a ha b hb
    obtain ⟨ha, haP⟩ := List.mem_filter.mp ha
    obtain ⟨hb, hbP⟩ := List.mem_filter.mp hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    have ha' : d.center x i = z := of_decide_eq_true haP
    have hb' : d.center x j = z := of_decide_eq_true hbP
    cases d.center_injective (ha'.trans hb'.symm)
    rfl
  have hq : ((d.options.choicesAt x).filter q).length ≤ 1 := by
    apply length_at_most_one (List.filter_sublist.nodup (d.options.choicesAt_nodup x))
    intro a ha b hb
    obtain ⟨ha, haP⟩ := List.mem_filter.mp ha
    obtain ⟨hb, hbP⟩ := List.mem_filter.mp hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    have ha' : d.terminal x i = z := of_decide_eq_true haP
    have hb' : d.terminal x j = z := of_decide_eq_true hbP
    cases d.terminal_injective (ha'.trans hb'.symm)
    rfl
  have heq : (fun a : d.options.Choice => decide (d.options.uses a z)) =
      (fun a => p a || q a) := by
    funext a
    change decide (d.center a.1 a.2 = z ∨ d.terminal a.1 a.2 = z) = _
    simp [p,q]
  rw [heq]
  have h := count_union_le (d.options.choicesAt x) p q
  omega

/-- Every released vertex color occurs at most once in a target row. -/
theorem color_count_le [DecidableEq C] (x : Fin n) (c : C) :
    ((d.options.choicesAt x).filter (fun a => decide (d.options.color a.1 a.2 = c))).length ≤ 1 := by
  apply length_at_most_one (List.filter_sublist.nodup (d.options.choicesAt_nodup x))
  intro a ha b hb
  obtain ⟨ha, haP⟩ := List.mem_filter.mp ha
  obtain ⟨hb, hbP⟩ := List.mem_filter.mp hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  have ha' : d.options.color x i = c := of_decide_eq_true haP
  have hb' : d.options.color x j = c := of_decide_eq_true hbP
  cases d.color_injective (ha'.trans hb'.symm)
  rfl

/-- The test A_z covers its neighboring targets and all reserve targets
with an option using z as an extra-color endpoint. -/
structure TestRows (R : Nat) where
  member : V → Fin n → Bool
  count_le : ∀ z, ((List.finRange n).filter (member z)).length ≤ R
  cover_adjacent : ∀ x y, G.Adj (d.target x) (d.target y) → member (d.target x) y = true
  cover_endpoint : ∀ z x (i : Fin (d.count x)), d.options.uses ⟨x,i⟩ z → member z x = true

/-- The geometric and test-row data supply every local count used by
the reserve-option instance of the local lemma. -/
theorem localBounds [DecidableEq V] [DecidableEq C] {R : Nat} (tests : d.TestRows R) :
    d.options.LocalBounds R where
  endpointTargets := by
    intro z
    apply Nat.le_trans ((List.filter_sublist.nodup (List.nodup_finRange n)).length_le_of_subset ?_)
      (tests.count_le z)
    intro x hx
    obtain ⟨hmem, hs⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi⟩ := of_decide_eq_true hs
    exact List.mem_filter.mpr ⟨hmem, tests.cover_endpoint z x i hi⟩
  choicesPerEndpoint := d.endpoint_count_le
  adjacentTargets := by
    intro x
    apply Nat.le_trans ((List.filter_sublist.nodup (List.nodup_finRange n)).length_le_of_subset ?_)
      (tests.count_le (d.target x))
    intro y hy
    obtain ⟨hmem, hAdj⟩ := List.mem_filter.mp hy
    exact List.mem_filter.mpr ⟨hmem, tests.cover_adjacent x y hAdj⟩
  choicesPerColor := d.color_count_le

end ReserveGeometry

end WeakTotalColoring
