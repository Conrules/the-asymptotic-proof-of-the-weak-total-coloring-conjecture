import WeakTotalColoring.ReserveGeometry
import WeakTotalColoringMathlib.StarMaskScopes

namespace WeakTotalColoring

universe u v

noncomputable section
open scoped Classical
open StarTrialLayout

namespace ReserveGeometry

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
    {n m : ℕ} (d : ReserveGeometry old missing n)

theorem center_ne_terminal (o : d.options.Choice) : d.center o.1 o.2 ≠ d.terminal o.1 o.2 :=
  G.adj_ne (d.terminal_adj o.1 o.2)

theorem center_ne_target (o : d.options.Choice) : d.center o.1 o.2 ≠ d.target o.1 :=
  G.adj_ne (d.target_adj o.1 o.2)

theorem reserve_target_ne_terminal
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) (o : d.options.Choice) :
    d.target o.1 ≠ d.terminal o.1 o.2 := by
  intro he
  have ha := d.terminal_adj o.1 o.2
  apply absent _ _ (G.adj_symm ha)
  rw [← old.symm _ _ ha, d.shifted o.1 o.2, he]

private def legalitySitesArray (index : V ≃ Fin m) (o : d.options.Choice) : Fin 6 → Fin (size m) :=
  let c := index (d.center o.1 o.2)
  let t := index (d.terminal o.1 o.2)
  let x := index (d.target o.1)
  ![role m c, role m t, mark m c, mark m t, orientation c x, orientation c t]

def legalityValues (index : V ≃ Fin m) (o : d.options.Choice) : Fin 6 → Bool :=
  let c := index (d.center o.1 o.2)
  let t := index (d.terminal o.1 o.2)
  let x := index (d.target o.1)
  ![true, true, true, true, direction c x, direction c t]

theorem six_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases h with h | h | h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (.inl (Fin.ext h))))
  · exact .inr (.inr (.inr (.inr (.inl (Fin.ext h)))))
  · exact .inr (.inr (.inr (.inr (.inr (Fin.ext h)))))

def legalitySites (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) : Fin 6 ↪ Fin (size m) where
  toFun := d.legalitySitesArray index o
  inj' := by
    let c := index (d.center o.1 o.2)
    let t := index (d.terminal o.1 o.2)
    let x := index (d.target o.1)
    have hct : c ≠ t := fun he => d.center_ne_terminal o (index.injective he)
    have hxt : x ≠ t := fun he => d.reserve_target_ne_terminal absent o (index.injective he)
    have hRole : role m c ≠ role m t := fun he => hct (role_injective m he)
    have hMark : mark m c ≠ mark m t := fun he => hct (mark_injective m he)
    have hEdge : orientation c x ≠ orientation c t := by
      intro he
      rcases edgePair_eq_of_same (edge_injective m he) with same | swapped
      · exact hxt same.2
      · exact hct swapped.1
    intro i j he
    rcases six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases six_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
    all_goals
      first
      | exact (hRole he).elim
      | exact (hRole he.symm).elim
      | exact (hMark he).elim
      | exact (hMark he.symm).elim
      | exact (hEdge he).elim
      | exact (hEdge he.symm).elim
      | exact (role_ne_mark _ _ he).elim
      | exact (role_ne_mark _ _ he.symm).elim
      | exact (role_ne_edge _ _ he).elim
      | exact (role_ne_edge _ _ he.symm).elim
      | exact (mark_ne_edge _ _ he).elim
      | exact (mark_ne_edge _ _ he.symm).elim

def legalityMask (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) : PermissionMask.Mask (size m) :=
  fun k => if h : ∃ j, d.legalitySites index o absent j = k then some (d.legalityValues index o (Classical.choose h))
    else none

@[simp] theorem legalityMask_at (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) (j : Fin 6) :
    d.legalityMask index o absent (d.legalitySites index o absent j) = some (d.legalityValues index o j) := by
  let h : ∃ k, d.legalitySites index o absent k = d.legalitySites index o absent j := ⟨j, rfl⟩
  have he := (d.legalitySites index o absent).injective (Classical.choose_spec h)
  rw [legalityMask, dif_pos h, he]

theorem legalityMask_eq_none (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) {k : Fin (size m)} :
    d.legalityMask index o absent k = none ↔ ∀ j, d.legalitySites index o absent j ≠ k := by
  by_cases h : ∃ j, d.legalitySites index o absent j = k
  · obtain ⟨j, hj⟩ := h
    rw [← hj, d.legalityMask_at]
    exact ⟨(fun bad => nomatch bad), fun notAt => (notAt j rfl).elim⟩
  · simp [legalityMask, not_exists.mp h]

theorem legalityMask_reads (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) :
    PermissionMask.reads (d.legalityMask index o absent) = Finset.univ.map (d.legalitySites index o absent) := by
  ext k
  simp [PermissionMask.reads, d.legalityMask_eq_none, Finset.mem_map]

theorem legalityMask_testsUsed (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) :
    PermissionMask.testsUsed (d.legalityMask index o absent) = 6 := by
  rw [← PermissionMask.reads_card_eq_testsUsed, d.legalityMask_reads, Finset.card_map]
  simp

theorem legality_iff (index : V ≃ Fin m) (o : d.options.Choice)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a) (bits : Bits m) :
    let c := index (d.center o.1 o.2)
    let t := index (d.terminal o.1 o.2)
    let x := index (d.target o.1)
    PermissionMask.event (d.legalityMask index o absent) bits = true ↔
      bits (role m c) = true ∧ bits (role m t) = true ∧
      bits (mark m c) = true ∧ bits (mark m t) = true ∧
      bits (orientation c x) = direction c x ∧ bits (orientation c t) = direction c t := by
  dsimp only
  rw [PermissionMask.event_eq_true]
  constructor
  · intro h
    exact ⟨h _ _ (d.legalityMask_at index o absent 0), h _ _ (d.legalityMask_at index o absent 1),
      h _ _ (d.legalityMask_at index o absent 2), h _ _ (d.legalityMask_at index o absent 3),
      h _ _ (d.legalityMask_at index o absent 4), h _ _ (d.legalityMask_at index o absent 5)⟩
  · rintro ⟨hc, ht, hcm, htm, hex, het⟩ k b hb
    have hRead : k ∈ PermissionMask.reads (d.legalityMask index o absent) := by
      simp [PermissionMask.reads, hb]
    rw [d.legalityMask_reads] at hRead
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hRead
    rw [d.legalityMask_at] at hb
    rw [← Option.some.inj hb]
    rcases six_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc
    · exact ht
    · exact hcm
    · exact htm
    · exact hex
    · exact het

end ReserveGeometry
end
end WeakTotalColoring
