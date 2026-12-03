import WeakTotalColoring.Recoloring
import WeakTotalColoring.ReserveChoice

namespace WeakTotalColoring

universe u v w

variable {V : Type u} {C : Type v} {G : Graph V}
variable {old : EdgeColoring G C} {missing : V → C} {I : Type w}

namespace StarOperation.Position

variable {ops : I → StarOperation old missing}

def releasedColor (p : Position ops) : C := old.color p.center p.leaf p.adj

theorem eq_of_same_leaf {p q : Position ops} (hop : p.operation = q.operation)
    (hl : p.leaf = q.leaf) : p = q := by
  cases p with
  | mk i a =>
    cases q with
    | mk j b =>
      change i = j at hop
      subst j
      have hab := (ops i).leaf_injective hl
      cases hab
      rfl

theorem released_eq_of_same_edge {p q : Position ops}
    (hc : p.center = q.center) (hl : p.leaf = q.leaf) :
    p.releasedColor = q.releasedColor := by
  unfold releasedColor
  congr

theorem released_ne_of_same_operation {p q : Position ops}
    (hop : p.operation = q.operation) (hne : p.leaf ≠ q.leaf) :
    p.releasedColor ≠ q.releasedColor := by
  cases p with
  | mk i a =>
    cases q with
    | mk j b =>
      change i = j at hop
      subst j
      exact old.proper _ _ _ _ _ hne

end StarOperation.Position

/-- The public slots of the main hypergraph used in Sections 11 and 12.
Private padding slots are irrelevant to the deterministic decoding. -/
inductive OperationSlot (V : Type u)
  | target (x : V)
  | shared (x : V)

/-- The deterministic input to Lemma 12.1 after a matching of main
operations and one reserve option at each uncovered target have been chosen.
The predicate usesSlot denotes incidence of public slots in the main items. -/
structure MainReserveInput (old : EdgeColoring G C) (missing : V → C) (I : Type w) where
  ops : I → StarOperation old missing
  reserve : I → Prop
  cycle : I → Prop
  marked : V → Prop
  ordinary : C → Prop
  forward : V → V → Prop
  orientation : ∀ {x y}, forward x y → ¬ forward y x
  directed : ∀ p : StarOperation.Position ops, forward p.center p.leaf
  usesSlot : I → OperationSlot V → Prop
  gammaSlot : V → OperationSlot V
  mainMatching : ∀ {i j s}, ¬ reserve i → ¬ reserve j →
    usesSlot i s → usesSlot j s → i = j
  mainTargetSlot : ∀ p : StarOperation.Position ops, ¬ reserve p.operation →
    p.IsTarget → usesSlot p.operation (.target p.leaf)
  mainCenterSlot : ∀ p : StarOperation.Position ops, ¬ reserve p.operation →
    ¬ cycle p.operation → usesSlot p.operation (.shared p.center)
  mainGammaSlot : ∀ (p : StarOperation.Position ops) (x : V), ¬ reserve p.operation →
    p.nextLeaf = none → (x = p.center ∨ x = p.leaf) → usesSlot p.operation (gammaSlot x)
  mainGammaUnmarked : ∀ (p : StarOperation.Position ops) (x : V), ¬ reserve p.operation →
    p.nextLeaf = none → (x = p.center ∨ x = p.leaf) → ¬ marked x
  reserveGammaMarked : ∀ (p : StarOperation.Position ops) (x : V), reserve p.operation →
    p.nextLeaf = none → (x = p.center ∨ x = p.leaf) → marked x
  reserveHasTerminal : ∀ i, reserve i →
    ∃ p : StarOperation.Position ops, p.operation = i ∧ p.nextLeaf = none
  uniqueTerminal : ∀ p q : StarOperation.Position ops, p.operation = q.operation →
    p.nextLeaf = none → q.nextLeaf = none → p = q
  mainCenterUnmarked : ∀ p : StarOperation.Position ops, ¬ reserve p.operation → ¬ marked p.center
  cycleOrdinary : ∀ p : StarOperation.Position ops, ¬ reserve p.operation →
    cycle p.operation → ordinary p.releasedColor
  ordinaryMainTarget : ∀ p : StarOperation.Position ops, ¬ reserve p.operation →
    (ordinary p.releasedColor ↔ p.IsTarget)
  reserveTargetColor : ∀ p : StarOperation.Position ops, reserve p.operation →
    p.IsTarget → ¬ ordinary p.releasedColor
  covered : ∀ x, ∃ p : StarOperation.Position ops, p.leaf = x ∧ p.IsTarget
  reserveTarget : V → Option I
  reserveTargetLookup : ∀ p : StarOperation.Position ops, reserve p.operation →
    p.IsTarget → reserveTarget p.leaf = some p.operation
  reserveUsesUncovered : ∀ p : StarOperation.Position ops, ¬ reserve p.operation →
    p.IsTarget → reserveTarget p.leaf = none
  mainColorCompatible : ∀ p q : StarOperation.Position ops,
    ¬ reserve p.operation → ¬ reserve q.operation → p.operation ≠ q.operation →
    p.IsTarget → q.IsTarget → G.Adj p.leaf q.leaf → p.releasedColor ≠ q.releasedColor

/-- The main and reserve operations after excluding all forbidden reserve pairs. -/
structure MainReserveSelection (old : EdgeColoring G C) (missing : V → C) (I : Type w)
    extends MainReserveInput old missing I where
  reserveGammaCompatible : ∀ (p q : StarOperation.Position ops) (x : V),
    reserve p.operation → reserve q.operation → p.nextLeaf = none → q.nextLeaf = none →
    (x = p.center ∨ x = p.leaf) → (x = q.center ∨ x = q.leaf) → p.operation = q.operation
  reserveColorCompatible : ∀ p q : StarOperation.Position ops,
    reserve p.operation → reserve q.operation → p.IsTarget → q.IsTarget →
    G.Adj p.leaf q.leaf → p.releasedColor ≠ q.releasedColor

namespace MainReserveSelection

variable (d : MainReserveSelection old missing I)

private theorem targets_unique {p q : StarOperation.Position d.ops}
    (hp : p.IsTarget) (hq : q.IsTarget) (h : p.leaf = q.leaf) : p = q := by
  classical
  apply StarOperation.Position.eq_of_same_leaf _ h
  by_cases hpr : d.reserve p.operation
  · have hLookup := d.reserveTargetLookup p hpr hp
    rw [h] at hLookup
    by_cases hqr : d.reserve q.operation
    · exact Option.some.inj (hLookup.symm.trans (d.reserveTargetLookup q hqr hq))
    · rw [d.reserveUsesUncovered q hqr hq] at hLookup
      contradiction
  · have hSlot := d.mainTargetSlot p hpr hp
    rw [h] at hSlot
    by_cases hqr : d.reserve q.operation
    · have hLookup := d.reserveUsesUncovered p hpr hp
      rw [h, d.reserveTargetLookup q hqr hq] at hLookup
      contradiction
    · exact d.mainMatching hpr hqr hSlot (d.mainTargetSlot q hqr hq)

private theorem reserve_center_marked (p : StarOperation.Position d.ops)
    (h : d.reserve p.operation) : d.marked p.center := by
  obtain ⟨q, hq, ht⟩ := d.reserveHasTerminal p.operation h
  have hc : q.center = p.center := congrArg (fun i => (d.ops i).center) hq
  exact d.reserveGammaMarked q _ (hq.symm ▸ h) ht (.inl hc.symm)

private theorem main_edges_unique {p q : StarOperation.Position d.ops}
    (hp : ¬ d.reserve p.operation) (hq : ¬ d.reserve q.operation)
    (hc : p.center = q.center) (hl : p.leaf = q.leaf) :
    p.operation = q.operation := by
  classical
  by_cases hpCycle : d.cycle p.operation
  · have hpOld := d.cycleOrdinary p hp hpCycle
    have hsame := StarOperation.Position.released_eq_of_same_edge hc hl
    exact congrArg StarOperation.Position.operation (d.targets_unique
      ((d.ordinaryMainTarget p hp).mp hpOld) ((d.ordinaryMainTarget q hq).mp (hsame ▸ hpOld)) hl)
  · by_cases hqCycle : d.cycle q.operation
    · have hqOld := d.cycleOrdinary q hq hqCycle
      have hsame := StarOperation.Position.released_eq_of_same_edge hc hl
      exact congrArg StarOperation.Position.operation (d.targets_unique
        ((d.ordinaryMainTarget p hp).mp (hsame.symm ▸ hqOld)) ((d.ordinaryMainTarget q hq).mp hqOld) hl)
    · have hpSlot := d.mainCenterSlot p hp hpCycle
      rw [hc] at hpSlot
      exact d.mainMatching hp hq hpSlot (d.mainCenterSlot q hq hqCycle)

private theorem edges_unique (p q : StarOperation.Position d.ops)
    (h : (p.center = q.center ∧ p.leaf = q.leaf) ∨
      (p.center = q.leaf ∧ p.leaf = q.center)) : p = q := by
  classical
  rcases h with ⟨hc, hl⟩ | ⟨hc, hl⟩
  · apply StarOperation.Position.eq_of_same_leaf _ hl
    by_cases hp : d.reserve p.operation
    · by_cases hq : d.reserve q.operation
      · obtain ⟨a, ha, hat⟩ := d.reserveHasTerminal p.operation hp
        obtain ⟨b, hb, hbt⟩ := d.reserveHasTerminal q.operation hq
        have hca : a.center = p.center := congrArg (fun x => (d.ops x).center) ha
        have hcb : b.center = q.center := congrArg (fun x => (d.ops x).center) hb
        have hSame := d.reserveGammaCompatible a b p.center (ha.symm ▸ hp) (hb.symm ▸ hq) hat hbt
          (.inl hca.symm) (.inl (hc.trans hcb.symm))
        exact ha.symm.trans (hSame.trans hb)
      · exact False.elim (d.mainCenterUnmarked q hq (hc ▸ d.reserve_center_marked p hp))
    · by_cases hq : d.reserve q.operation
      · exact False.elim (d.mainCenterUnmarked p hp (hc.symm ▸ d.reserve_center_marked q hq))
      · exact d.main_edges_unique hp hq hc hl
  · have hRev : d.forward p.leaf p.center := hc.symm ▸ (hl.symm ▸ d.directed q)
    exact False.elim (d.orientation (d.directed p) hRev)

private theorem extra_unique (p q : StarOperation.Position d.ops) (x : V)
    (hpt : p.nextLeaf = none) (hqt : q.nextLeaf = none)
    (hp : x = p.center ∨ x = p.leaf) (hq : x = q.center ∨ x = q.leaf) : p = q := by
  classical
  apply d.uniqueTerminal p q _ hpt hqt
  by_cases hpr : d.reserve p.operation
  · by_cases hqr : d.reserve q.operation
    · exact d.reserveGammaCompatible p q x hpr hqr hpt hqt hp hq
    · exact False.elim (d.mainGammaUnmarked q x hqr hqt hq (d.reserveGammaMarked p x hpr hpt hp))
  · by_cases hqr : d.reserve q.operation
    · exact False.elim (d.mainGammaUnmarked p x hpr hpt hp (d.reserveGammaMarked q x hqr hqt hq))
    · exact d.mainMatching hpr hqr (d.mainGammaSlot p x hpr hpt hp) (d.mainGammaSlot q x hqr hqt hq)

/-- Recover the compatibility hypotheses of Lemma 10.1 from the chosen
main matching and reserve operations. -/
noncomputable def toStarSelection : StarSelection old missing I where
  ops := d.ops
  target x := Classical.choose (d.covered x)
  target_leaf x := (Classical.choose_spec (d.covered x)).1
  target_valid x := (Classical.choose_spec (d.covered x)).2
  target_unique p h := d.targets_unique (Classical.choose_spec (d.covered p.leaf)).2 h
      (Classical.choose_spec (d.covered p.leaf)).1
  edge_unique := d.edges_unique
  extra_unique := d.extra_unique

private theorem colors_proper {p q : StarOperation.Position d.ops}
    (hp : p.IsTarget) (hq : q.IsTarget) (h : G.Adj p.leaf q.leaf) :
    p.releasedColor ≠ q.releasedColor := by
  classical
  by_cases hpr : d.reserve p.operation
  · by_cases hqr : d.reserve q.operation
    · exact d.reserveColorCompatible p q hpr hqr hp hq h
    · intro he
      exact d.reserveTargetColor p hpr hp (he.symm ▸ (d.ordinaryMainTarget q hqr).mpr hq)
  · by_cases hqr : d.reserve q.operation
    · intro he
      exact d.reserveTargetColor q hqr hq (he ▸ (d.ordinaryMainTarget p hpr).mpr hp)
    · by_cases hop : p.operation = q.operation
      · exact StarOperation.Position.released_ne_of_same_operation hop (G.adj_ne h)
      · exact d.mainColorCompatible p q hpr hqr hop hp hq h

private theorem flipped_color {x y z : V} (h : G.Adj y z) (hx : G.Adj x y)
    (heq : z = x) : old.color x y hx = old.color y z h := by
  cases heq
  exact (old.symm y x h).symm

private theorem targetColor_eq (x : V) :
    d.toStarSelection.targetColor x = (d.toStarSelection.target x).releasedColor := by
  let s := d.toStarSelection
  let p := s.target x
  have hl : p.leaf = x := s.target_leaf x
  change old.color x p.center (s.toPlan.target_adj x) = old.color p.center p.leaf p.adj
  exact flipped_color p.adj (s.toPlan.target_adj x) hl

/-- The deterministic conclusion of Lemma 12.1. The reserve family is an
input whose existence the manuscript proves using the local lemma. -/
theorem totalColorable {k : Nat} {edge : EdgeColoring G (Fin k)}
    {miss : V → Fin k} (selection : MainReserveSelection edge miss I)
    (absent : ∀ x y (h : G.Adj x y), edge.color x y h ≠ miss x) :
    TotalColorable G (k + 1) := by
  apply selection.toStarSelection.totalColorable absent
  intro x y h
  rw [selection.targetColor_eq x, selection.targetColor_eq y]
  apply selection.colors_proper (selection.toStarSelection.target_valid x)
    (selection.toStarSelection.target_valid y)
  change G.Adj (Classical.choose (selection.covered x)).leaf
    (Classical.choose (selection.covered y)).leaf
  rw [(Classical.choose_spec (selection.covered x)).1,
    (Classical.choose_spec (selection.covered y)).1]
  exact h

end MainReserveSelection


/-- The links from legal reserve options to the corresponding two-edge
star operations. The chosen index identifies the operation at each
uncovered target. -/
structure ReserveRealization {n : Nat} (pool : ReserveOptions G C n)
    (chosen : pool.Outcome) (input : MainReserveInput old missing I) where
  index : Fin n → I
  indexed : ∀ i, input.reserve i → ∃ x, index x = i
  matchesTarget : ∀ (x : Fin n) (p : StarOperation.Position input.ops),
    p.operation = index x → p.IsTarget →
    p.leaf = pool.target x ∧ p.releasedColor = pool.color x (chosen x)
  matchesEndpoint : ∀ (x : Fin n) (p : StarOperation.Position input.ops) (z : V),
    p.operation = index x → p.nextLeaf = none → (z = p.center ∨ z = p.leaf) →
    pool.uses ⟨x, chosen x⟩ z

namespace ReserveRealization

variable {n : Nat} {pool : ReserveOptions G C n} {chosen : pool.Outcome}
variable {input : MainReserveInput old missing I} (r : ReserveRealization pool chosen input)

/-- The absence of forbidden option pairs supplies both compatibility laws
used by the deterministic decoding. -/
def toSelection (compatible : pool.Compatible chosen) : MainReserveSelection old missing I where
  toMainReserveInput := input
  reserveGammaCompatible := by
    intro p q z hp hq hpt hqt hpz hqz
    obtain ⟨x, hx⟩ := r.indexed p.operation hp
    obtain ⟨y, hy⟩ := r.indexed q.operation hq
    classical
    by_cases hs : x = y
    · exact hx.symm.trans ((congrArg r.index hs).trans hy)
    · have hu := r.matchesEndpoint x p z hx.symm hpt hpz
      have hv := r.matchesEndpoint y q z hy.symm hqt hqz
      apply False.elim (compatible x y ⟨hs, ?_⟩)
      rcases hu with he | he
      · exact .inl (he.symm ▸ hv)
      · exact .inr (.inl (he.symm ▸ hv))
  reserveColorCompatible := by
    intro p q hp hq hpt hqt hadj he
    obtain ⟨x, hx⟩ := r.indexed p.operation hp
    obtain ⟨y, hy⟩ := r.indexed q.operation hq
    obtain ⟨hpx, hpc⟩ := r.matchesTarget x p hx.symm hpt
    obtain ⟨hqy, hqc⟩ := r.matchesTarget y q hy.symm hqt
    have hAdj : G.Adj (pool.target x) (pool.target y) := hpx ▸ (hqy ▸ hadj)
    have hne : x ≠ y := fun h => G.adj_ne hAdj (congrArg pool.target h)
    exact compatible x y ⟨hne, .inr (.inr ⟨hAdj, hpc.symm.trans (he.trans hqc)⟩)⟩

end ReserveRealization

/-- Lemma 12.1 once the main matching, local reserve counts, and conversion
of each legal option into its reserve star are provided. -/
theorem ReserveOptions.totalColorable_after_main_matching {n k D R L : Nat}
    {edge : EdgeColoring G (Fin k)} {miss : V → Fin k}
    (pool : ReserveOptions G (Fin k) n) [DecidableEq V]
    (absent : ∀ x y (h : G.Adj x y), edge.color x y h ≠ miss x)
    (large : 10 ^ 40 ≤ D) (thin : R * 10 ^ 40 ≤ D)
    (many : D ≤ L * 2500000000000000)
    (lower : ∀ x, L ≤ pool.count x) (upper : ∀ x, pool.count x ≤ D)
    (localBounds : pool.LocalBounds R)
    (realize : ∀ chosen : pool.Outcome, ∃ input : MainReserveInput edge miss I,
      Nonempty (ReserveRealization pool chosen input)) :
    TotalColorable G (k + 1) := by
  obtain ⟨chosen, hchosen⟩ :=
    pool.exists_compatible_paper_constants large thin many lower upper localBounds
  obtain ⟨input, ⟨r⟩⟩ := realize chosen
  exact (r.toSelection hchosen).totalColorable absent

end WeakTotalColoring
