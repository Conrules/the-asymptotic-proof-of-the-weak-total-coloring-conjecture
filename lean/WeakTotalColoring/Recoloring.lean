import WeakTotalColoring.Basic

namespace WeakTotalColoring

universe u v

variable {V : Type u} {C : Type v} {G : Graph V}

/-- An oriented description of the chosen star operations in Lemma 10.1.
For a center v and leaf x, some none assigns the extra color to vx,
while some (some z) moves the old color of vz to vx. The outer
none indicates that there is no operation directed from v to x. -/
structure RecoloringPlan (old : EdgeColoring G C) (missing : V → C) where
  move : V → V → Option (Option V)
  move_adj : ∀ {v x a}, move v x = some a → G.Adj v x
  reverse_unused : ∀ {v x a}, move v x = some a → move x v = none
  source_moved : ∀ {v x z}, move v x = some (some z) → ∃ a, move v z = some a
  source_unique : ∀ {v x y z}, move v x = some (some z) →
    move v y = some (some z) → x = y
  targetCenter : V → V
  target_moved : ∀ x, ∃ a, move (targetCenter x) x = some a
  internal_target : ∀ {v x z}, move v x = some (some z) → targetCenter x = v
  leaf_color : ∀ {v x z}, move v x = some (some z) → ∀ (hz : G.Adj v z),
    old.color v z hz = missing x
  extra_unique : ∀ {v x y},
    (move v x = some none ∨ move x v = some none) →
    (move v y = some none ∨ move y v = some none) → x = y

namespace RecoloringPlan

variable {old : EdgeColoring G C} {missing : V → C} (p : RecoloringPlan old missing)

theorem source_adj {v x z : V} (h : p.move v x = some (some z)) : G.Adj v z := by
  obtain ⟨_, hm⟩ := p.source_moved h
  exact p.move_adj hm

theorem target_adj (x : V) : G.Adj x (p.targetCenter x) := by
  obtain ⟨_, hm⟩ := p.target_moved x
  exact G.adj_symm (p.move_adj hm)

def targetColor (x : V) : C :=
  old.color x (p.targetCenter x) (p.target_adj x)

private def oldColorAt (old : EdgeColoring G C) (x z : V) : Option C :=
  if h : G.Adj x z then some (old.color x z h) else none

/-- The extra color is none; old colors are embedded by some. -/
def newColor (x y : V) (h : G.Adj x y) : Option C :=
  match p.move x y with
  | some none => none
  | some (some z) => oldColorAt old x z
  | none =>
    match p.move y x with
    | some none => none
    | some (some z) => oldColorAt old y z
    | none => some (old.color x y h)

private theorem newColor_symm (x y : V) (h : G.Adj x y) :
    p.newColor x y h = p.newColor y x (G.adj_symm h) := by
  cases hm : p.move x y with
  | none =>
    cases hr : p.move y x with
    | none => simp [newColor, hm, hr, old.symm x y h]
    | some a => cases a <;> simp [newColor, hm, hr]
  | some a =>
    have hr := p.reverse_unused hm
    cases a <;> simp [newColor, hm, hr]

private theorem newColor_eq_none {x y : V} (h : G.Adj x y) :
    p.newColor x y h = none ↔ p.move x y = some none ∨ p.move y x = some none := by
  cases hm : p.move x y with
  | none =>
    cases hr : p.move y x with
    | none => simp [newColor, hm, hr]
    | some a =>
      cases a with
      | none => simp [newColor, hm, hr]
      | some z => simp [newColor, hm, hr, oldColorAt, p.source_adj hr]
  | some a =>
    have hr := p.reverse_unused hm
    cases a with
    | none => simp [newColor, hm]
    | some z => simp [newColor, hm, hr, oldColorAt, p.source_adj hm]

/-- The provenance of an old color on an incident edge after recoloring. -/
private inductive OldColorUse (p : RecoloringPlan old missing) (x y : V) (c : C) : Prop
  | unchanged (h : G.Adj x y) (forward : p.move x y = none)
      (reverse : p.move y x = none) (hc : old.color x y h = c) : OldColorUse p x y c
  | atCenter {z : V} (hm : p.move x y = some (some z))
      (hc : old.color x z (p.source_adj hm) = c) : OldColorUse p x y c
  | atLeaf {z : V} (hm : p.move y x = some (some z))
      (hc : missing x = c) : OldColorUse p x y c

private theorem oldColorUse {x y : V} (hy : G.Adj x y) {c : C}
    (h : p.newColor x y hy = some c) : OldColorUse p x y c := by
  cases hm : p.move x y with
  | none =>
    cases hr : p.move y x with
    | none =>
      have hc : old.color x y hy = c := by simpa [newColor, hm, hr] using h
      exact .unchanged hy hm hr hc
    | some a =>
      cases a with
      | none => simp [newColor, hm, hr] at h
      | some z =>
        have hc : missing x = c := by
          simpa [newColor, hm, hr, oldColorAt, p.source_adj hr,
            p.leaf_color hr (p.source_adj hr)] using h
        exact .atLeaf hr hc
  | some a =>
    cases a with
    | none => simp [newColor, hm] at h
    | some z =>
      have hc : old.color x z (p.source_adj hm) = c := by
        simpa [newColor, hm, oldColorAt, p.source_adj hm] using h
      exact .atCenter hm hc

private theorem old_neighbor_unique {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z)
    (h : old.color x y hy = old.color x z hz) : y = z := by
  classical
  by_cases hyz : y = z
  · exact hyz
  · exact False.elim (old.proper x y z hy hz hyz h)

variable (absent : ∀ x y (h : G.Adj x y), old.color x y h ≠ missing x)

include absent

private theorem oldColorUse_unique {x y z : V} {c : C}
    (hy : OldColorUse p x y c) (hz : OldColorUse p x z c) : y = z := by
  cases hy with
  | unchanged hy hf hr hc =>
    cases hz with
    | unchanged hz _ _ hd => exact old_neighbor_unique hy hz (hc.trans hd.symm)
    | atCenter hm hd =>
      have same := old_neighbor_unique hy (p.source_adj hm) (hc.trans hd.symm)
      obtain ⟨_, hs⟩ := p.source_moved hm
      rw [← same, hf] at hs
      contradiction
    | atLeaf _ hd => exact False.elim (absent x y hy (hc.trans hd.symm))
  | atCenter hm hc =>
    cases hz with
    | unchanged hz hf hr hd =>
      have same := old_neighbor_unique hz (p.source_adj hm) (hd.trans hc.symm)
      obtain ⟨_, hs⟩ := p.source_moved hm
      rw [← same, hf] at hs
      contradiction
    | atCenter hn hd =>
      have same := old_neighbor_unique (p.source_adj hm) (p.source_adj hn) (hc.trans hd.symm)
      cases same
      exact p.source_unique hm hn
    | atLeaf _ hd => exact False.elim (absent x _ (p.source_adj hm) (hc.trans hd.symm))
  | atLeaf hm hc =>
    cases hz with
    | unchanged hz _ _ hd => exact False.elim (absent x z hz (hd.trans hc.symm))
    | atCenter hn hd => exact False.elim (absent x _ (p.source_adj hn) (hd.trans hc.symm))
    | atLeaf hn _ => exact (p.internal_target hm).symm.trans (p.internal_target hn)

private theorem oldColorUse_avoids_target {x y : V}
    (hy : OldColorUse p x y (p.targetColor x)) : False := by
  cases hy with
  | unchanged hy hf hr hc =>
    have same := old_neighbor_unique (p.target_adj x) hy hc.symm
    obtain ⟨_, hm⟩ := p.target_moved x
    rw [same, hr] at hm
    contradiction
  | atCenter hn hc =>
    have same := old_neighbor_unique (p.target_adj x) (p.source_adj hn) hc.symm
    obtain ⟨_, hm⟩ := p.target_moved x
    obtain ⟨_, hs⟩ := p.source_moved hn
    rw [← same, p.reverse_unused hm] at hs
    contradiction
  | atLeaf _ hc => exact absent x _ (p.target_adj x) hc.symm

/-- Deterministic simultaneous recoloring, Lemma 10.1 of the manuscript.
The vertex-color hypothesis checks the old edge colors released at targets.
The resulting palette has one new color in addition to the old palette. -/
def totalColoring (targetProper : ∀ x y, G.Adj x y → p.targetColor x ≠ p.targetColor y) :
    TotalColoring G (Option C) where
  vertex := {
    color := fun x => some (p.targetColor x)
    proper := fun x y h hc => targetProper x y h (Option.some.inj hc) }
  edge := {
    color := p.newColor
    symm := p.newColor_symm
    proper := by
      intro x y z hy hz hyz heq
      cases hc : p.newColor x y hy with
      | none =>
        have hcz : p.newColor x z hz = none := heq.symm.trans hc
        exact hyz (p.extra_unique ((p.newColor_eq_none hy).mp hc) ((p.newColor_eq_none hz).mp hcz))
      | some c =>
        have hcz : p.newColor x z hz = some c := heq.symm.trans hc
        exact hyz (p.oldColorUse_unique absent (p.oldColorUse hy hc) (p.oldColorUse hz hcz)) }
  incident := by
    intro x y hy hc
    exact p.oldColorUse_avoids_target absent (p.oldColorUse hy hc)

end RecoloringPlan

universe w

/-- A selected star operation. Its injective partial successor is the shift
along a path or cycle. A position with no successor receives the extra color. -/
structure StarOperation (old : EdgeColoring G C) (missing : V → C) where
  center : V
  size : Nat
  leaf : Fin size → V
  leaf_adj : ∀ i, G.Adj center (leaf i)
  leaf_injective : ∀ {i j}, leaf i = leaf j → i = j
  next : Fin size → Option (Fin size)
  next_injective : ∀ {i j k}, next i = some k → next j = some k → i = j
  isTarget : Fin size → Prop
  internal_target : ∀ {i j}, next i = some j → isTarget i
  shifted_color : ∀ {i j}, next i = some j →
    old.color center (leaf j) (leaf_adj j) = missing (leaf i)

namespace StarOperation

variable {old : EdgeColoring G C} {missing : V → C} {I : Type w}

/-- An identified operation together with one of its leaves. -/
structure Position (ops : I → StarOperation old missing) where
  operation : I
  index : Fin (ops operation).size

namespace Position

variable {ops : I → StarOperation old missing}

def center (p : Position ops) : V := (ops p.operation).center

def leaf (p : Position ops) : V := (ops p.operation).leaf p.index

def nextLeaf (p : Position ops) : Option V :=
  ((ops p.operation).next p.index).map (ops p.operation).leaf

def IsTarget (p : Position ops) : Prop := (ops p.operation).isTarget p.index

theorem adj (p : Position ops) : G.Adj p.center p.leaf :=
  (ops p.operation).leaf_adj p.index

private theorem successor {p : Position ops} {z : V} (h : p.nextLeaf = some z) :
    ∃ j : Fin (ops p.operation).size,
     (ops p.operation).next p.index = some j ∧ (ops p.operation).leaf j = z := by
  cases hn : (ops p.operation).next p.index with
  | none => simp [nextLeaf, hn] at h
  | some j => exact ⟨j, rfl, by simpa [nextLeaf, hn] using h⟩

private theorem eq_of_same_successor {p q : Position ops} {z : V}
    (ho : p.operation = q.operation) (hp : p.nextLeaf = some z) (hq : q.nextLeaf = some z) :
    p = q := by
  cases p with
  | mk po pi =>
    cases q with
    | mk qo qi =>
      simp only at ho
      subst qo
      obtain ⟨a, ha, hza⟩ := successor hp
      obtain ⟨b, hb, hzb⟩ := successor hq
      have hab := (ops po).leaf_injective (hza.trans hzb.symm)
      subst b
      have hij := (ops po).next_injective ha hb
      cases hij
      rfl

end Position
end StarOperation

/-- A collection satisfying the global combinatorial conditions of Lemma 10.1.
The edge uniqueness condition applies to both orders of its endpoints. -/
structure StarSelection (old : EdgeColoring G C) (missing : V → C) (I : Type w) where
  ops : I → StarOperation old missing
  target : V → StarOperation.Position ops
  target_leaf : ∀ x, (target x).leaf = x
  target_valid : ∀ x, (target x).IsTarget
  target_unique : ∀ p : StarOperation.Position ops, p.IsTarget → target p.leaf = p
  edge_unique : ∀ p q : StarOperation.Position ops,
    (p.center = q.center ∧ p.leaf = q.leaf) ∨ (p.center = q.leaf ∧ p.leaf = q.center) → p = q
  extra_unique : ∀ (p q : StarOperation.Position ops) (x : V),
    p.nextLeaf = none → q.nextLeaf = none →
    (x = p.center ∨ x = p.leaf) → (x = q.center ∨ x = q.leaf) → p = q

namespace StarSelection

variable {old : EdgeColoring G C} {missing : V → C} {I : Type w}
    (s : StarSelection old missing I)

private noncomputable def move (x y : V) : Option (Option V) :=
  open Classical in
  if h : ∃ p : StarOperation.Position s.ops, p.center = x ∧ p.leaf = y
  then some (Classical.choose h).nextLeaf
  else none

private theorem move_spec {x y : V} {a : Option V} (hm : s.move x y = some a) :
    ∃ p : StarOperation.Position s.ops, p.center = x ∧ p.leaf = y ∧ p.nextLeaf = a := by
  unfold move at hm
  split at hm
  next h =>
    obtain ⟨hx, hy⟩ := Classical.choose_spec h
    exact ⟨Classical.choose h, hx, hy, Option.some.inj hm⟩
  next => contradiction

private theorem move_of_position (p : StarOperation.Position s.ops) :
    s.move p.center p.leaf = some p.nextLeaf := by
  have hex : ∃ q : StarOperation.Position s.ops, q.center = p.center ∧ q.leaf = p.leaf :=
    ⟨p, rfl, rfl⟩
  have hEq := s.edge_unique (Classical.choose hex) p (.inl (Classical.choose_spec hex))
  unfold move
  rw [dif_pos hex, hEq]

private theorem extra_spec {x y : V}
    (h : s.move x y = some none ∨ s.move y x = some none) :
    ∃ p : StarOperation.Position s.ops, p.nextLeaf = none ∧
      ((p.center = x ∧ p.leaf = y) ∨ (p.leaf = x ∧ p.center = y)) := by
  rcases h with h | h
  · obtain ⟨p, hc, hl, hn⟩ := s.move_spec h
    exact ⟨p, hn, .inl ⟨hc, hl⟩⟩
  · obtain ⟨p, hc, hl, hn⟩ := s.move_spec h
    exact ⟨p, hn, .inr ⟨hl, hc⟩⟩

/-- Erase operation indices after verifying that the transports of old
colors, the assignment of extra colors, and the targets are well-defined. -/
noncomputable def toPlan : RecoloringPlan old missing where
  move := s.move
  move_adj := by
    intro x y a hm
    obtain ⟨p, rfl, rfl, _⟩ := s.move_spec hm
    exact p.adj
  reverse_unused := by
    intro x y a hm
    cases hr : s.move y x with
    | none => rfl
    | some b =>
      obtain ⟨p, hp, hpl, _⟩ := s.move_spec hm
      obtain ⟨q, hq, hql, _⟩ := s.move_spec hr
      have same := s.edge_unique p q (.inr ⟨hp.trans hql.symm, hpl.trans hq.symm⟩)
      exact False.elim (G.adj_ne p.adj (hp.trans (hql.symm.trans (congrArg
        StarOperation.Position.leaf same).symm)))
  source_moved := by
    intro x y z hm
    obtain ⟨p, rfl, rfl, hn⟩ := s.move_spec hm
    obtain ⟨j, _, hleaf⟩ := StarOperation.Position.successor hn
    let q : StarOperation.Position s.ops := ⟨p.operation, j⟩
    exact ⟨q.nextLeaf, hleaf ▸ s.move_of_position q⟩
  source_unique := by
    intro x y z t hm hn
    obtain ⟨p, hpc, hpl, hpn⟩ := s.move_spec hm
    obtain ⟨q, hqc, hql, hqn⟩ := s.move_spec hn
    obtain ⟨i, _, hi⟩ := StarOperation.Position.successor hpn
    obtain ⟨j, _, hj⟩ := StarOperation.Position.successor hqn
    let a : StarOperation.Position s.ops := ⟨p.operation, i⟩
    let b : StarOperation.Position s.ops := ⟨q.operation, j⟩
    have hSame := s.edge_unique a b (.inl ⟨hpc.trans hqc.symm, hi.trans hj.symm⟩)
    have hOp := congrArg (fun r : StarOperation.Position s.ops => r.operation) hSame
    have hpq := StarOperation.Position.eq_of_same_successor (p := p) (q := q) hOp hpn hqn
    exact hpl.symm.trans ((congrArg StarOperation.Position.leaf hpq).trans hql)
  targetCenter x := (s.target x).center
  target_moved := by
    intro x
    exact ⟨(s.target x).nextLeaf, calc
      s.move (s.target x).center x = s.move (s.target x).center (s.target x).leaf :=
        congrArg (s.move (s.target x).center) (s.target_leaf x).symm
      _ = some (s.target x).nextLeaf := s.move_of_position (s.target x)⟩
  internal_target := by
    intro x y z hm
    obtain ⟨p, rfl, rfl, hn⟩ := s.move_spec hm
    obtain ⟨j, hj, _⟩ := StarOperation.Position.successor hn
    have hTarget := s.target_unique p ((s.ops p.operation).internal_target hj)
    exact congrArg StarOperation.Position.center hTarget
  leaf_color := by
    intro x y z hm hz
    obtain ⟨p, rfl, rfl, hn⟩ := s.move_spec hm
    obtain ⟨j, hj, rfl⟩ := StarOperation.Position.successor hn
    exact (s.ops p.operation).shifted_color hj
  extra_unique := by
    intro x y z hy hz
    obtain ⟨p, hpn, hp⟩ := s.extra_spec hy
    obtain ⟨q, hqn, hq⟩ := s.extra_spec hz
    have hp' : x = p.center ∨ x = p.leaf :=
      hp.elim (fun h => .inl h.1.symm) (fun h => .inr h.1.symm)
    have hq' : x = q.center ∨ x = q.leaf :=
      hq.elim (fun h => .inl h.1.symm) (fun h => .inr h.1.symm)
    have hpq := s.extra_unique p q x hpn hqn hp' hq'
    subst q
    rcases hp with ⟨hpx, hpy⟩ | ⟨hpx, hpy⟩ <;> rcases hq with ⟨hqx, hqz⟩ | ⟨hqx, hqz⟩
    · exact hpy.symm.trans hqz
    · exact False.elim (G.adj_ne p.adj (hpx.trans hqx.symm))
    · exact False.elim (G.adj_ne p.adj (hqx.trans hpx.symm))
    · exact hpy.symm.trans hqz


/-- The vertex color released by the selected target operation. -/
noncomputable def targetColor (x : V) : C := s.toPlan.targetColor x

/-- Lemma 10.1 applied to a compatible collection of selected star operations. -/
noncomputable def simultaneousRecoloring
    (absent : ∀ x y (h : G.Adj x y), old.color x y h ≠ missing x)
    (targetProper : ∀ x y, G.Adj x y → s.targetColor x ≠ s.targetColor y) :
    TotalColoring G (Option C) :=
  s.toPlan.totalColoring absent targetProper

private def addOneColor {k : Nat} : Option (Fin k) → Fin (k + 1)
  | none => Fin.last k
  | some c => c.castSucc

private theorem addOneColor_injective {k : Nat} {a b : Option (Fin k)}
    (h : addOneColor a = addOneColor b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some c =>
      have hc : k = c.val := congrArg Fin.val h
      exact False.elim (Nat.ne_of_lt c.isLt hc.symm)
  | some c =>
    cases b with
    | none =>
      have hc : c.val = k := congrArg Fin.val h
      exact False.elim (Nat.ne_of_lt c.isLt hc)
    | some d =>
      exact congrArg some (Fin.castSucc_inj.mp h)

/-- The numerical consequence of Lemma 10.1 for an old palette of size k. -/
theorem totalColorable {k : Nat} {edge : EdgeColoring G (Fin k)}
    {miss : V → Fin k} (selection : StarSelection edge miss I)
    (absent : ∀ x y (h : G.Adj x y), edge.color x y h ≠ miss x)
    (targetProper : ∀ x y, G.Adj x y → selection.targetColor x ≠ selection.targetColor y) :
    TotalColorable G (k + 1) :=
  ⟨(selection.simultaneousRecoloring absent targetProper).map addOneColor addOneColor_injective⟩

end StarSelection

end WeakTotalColoring
