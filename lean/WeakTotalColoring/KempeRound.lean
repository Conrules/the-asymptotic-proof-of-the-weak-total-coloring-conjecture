import WeakTotalColoring.KempeComponents
import WeakTotalColoring.ModularPairing
import WeakTotalColoring.RandomCut

namespace WeakTotalColoring.KempeRound

open FiniteProbability

universe u

variable {V : Type u} {G : Graph V} {q : Nat}

/-- The smaller palette index in a one- or two-element orbit. -/
def representative (partner : Fin q → Fin q) (c : Fin q) : Fin q :=
  if c ≤ partner c then c else partner c

theorem representative_cases (partner : Fin q → Fin q) (c : Fin q) :
    representative partner c = c ∨ representative partner c = partner c := by
  unfold representative
  split
  · exact .inl rfl
  · exact .inr rfl

theorem representative_partner (partner : Fin q → Fin q) (involutive : ∀ c, partner (partner c) = c)
    (c : Fin q) : representative partner (partner c) = representative partner c := by
  simp only [representative, involutive]
  split <;> split <;> first | rfl | (apply Fin.ext; omega) | omega

theorem representative_eq_iff (partner : Fin q → Fin q) (involutive : ∀ c, partner (partner c) = c)
    {c d : Fin q} : representative partner c = representative partner d ↔ c = d ∨ c = partner d := by
  constructor
  · intro h
    rcases representative_cases partner c with hc | hc <;>
      rcases representative_cases partner d with hd | hd
    · exact .inl (hc.symm.trans (h.trans hd))
    · exact .inr (hc.symm.trans (h.trans hd))
    · have eq := congrArg partner (hc.symm.trans (h.trans hd))
      exact .inr (by simpa only [involutive] using eq)
    · have eq := congrArg partner (hc.symm.trans (h.trans hd))
      exact .inl (by simpa only [involutive] using eq)
  · rintro (rfl | h)
    · rfl
    · rw [h, representative_partner partner involutive]

theorem representative_idempotent (partner : Fin q → Fin q)
    (involutive : ∀ c, partner (partner c) = c) (c : Fin q) :
    representative partner (representative partner c) = representative partner c :=
  (representative_eq_iff partner involutive).mpr (representative_cases partner c)

section FiniteReachability

variable [DecidableEq V]

private def reachableWithin (G : Graph V) (step : V → V → Bool) : Nat → V → V → Bool
  | 0, x, y => decide (x = y)
  | r + 1, x, y => decide (x = y) || G.vertices.any (fun z => step x z && reachableWithin G step r z y)

private theorem reachableWithin_spec (R : V → V → Prop) (step : V → V → Bool)
    (decides : ∀ x y, step x y = true ↔ R x y) (r : Nat) (x y : V) :
    reachableWithin G step r x y = true ↔ ∃ j, j ≤ r ∧ Nonempty (Walk R x y j) := by
  induction r generalizing x with
  | zero =>
    constructor
    · intro h
      have hxy : x = y := of_decide_eq_true h
      subst y
      exact ⟨0, Nat.le_refl _, ⟨.nil _⟩⟩
    · rintro ⟨j, le, ⟨w⟩⟩
      have : j = 0 := by omega
      subst j
      cases w
      exact decide_eq_true rfl
  | succ r ih =>
    simp only [reachableWithin, Bool.or_eq_true_iff, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true_iff]
    constructor
    · rintro (rfl | ⟨z, _, edge, reach⟩)
      · exact ⟨0, Nat.zero_le _, ⟨.nil _⟩⟩
      · obtain ⟨j, le, ⟨w⟩⟩ := (ih z).mp reach
        exact ⟨j + 1, Nat.succ_le_succ le, ⟨.cons ((decides _ _).mp edge) w⟩⟩
    · rintro ⟨j, le, ⟨w⟩⟩
      cases w with
      | nil => exact .inl rfl
      | @cons x z y j edge tail =>
        exact .inr ⟨z, G.mem_vertices z, (decides _ _).mpr edge, (ih z).mpr ⟨j, by omega, ⟨tail⟩⟩⟩

omit [DecidableEq V] in
private theorem fullVertices_length {R : V → V → Prop} {x y : V} {n : Nat} (w : Walk R x y n) :
    w.fullVertices.length = n + 1 := by
  induction w with
  | nil => rfl
  | cons edge tail ih => simp [ih]

private theorem reachableWithin_complete (R : V → V → Prop) (step : V → V → Bool)
    (decides : ∀ x y, step x y = true ↔ R x y) (x y : V) :
    reachableWithin G step G.vertices.length x y = true ↔ Walk.Reachable R x y := by
  rw [reachableWithin_spec R step decides]
  constructor
  · rintro ⟨j, _, w⟩
    exact ⟨j, w⟩
  · intro h
    obtain ⟨j, w, simple⟩ := Walk.exists_simple_of_reachable h
    have bound := simple.length_le_of_subset (fun z _ => G.mem_vertices z)
    rw [fullVertices_length] at bound
    exact ⟨j, by omega, ⟨w⟩⟩

variable (old : EdgeColoring G (Fin q)) (partner : Fin q → Fin q)

private def pairAdjacent (c : Fin q) (x y : V) : Bool :=
  if adj : G.Adj x y then decide (old.color x y adj = c ∨ old.color x y adj = partner c) else false

omit [DecidableEq V] in
private theorem pairAdjacent_spec (c : Fin q) (x y : V) :
    pairAdjacent old partner c x y = true ↔ Kempe.UsesPair old c (partner c) x y := by
  unfold pairAdjacent Kempe.UsesPair
  split
  · rename_i adj
    exact ⟨fun h => ⟨adj, of_decide_eq_true h⟩, fun ⟨_, h⟩ => decide_eq_true h⟩
  · rename_i noAdj
    exact ⟨fun h => by contradiction, fun ⟨adj, _⟩ => False.elim (noAdj adj)⟩

private def pairReachable (c : Fin q) (x y : V) : Bool :=
  reachableWithin G (pairAdjacent old partner c) G.vertices.length x y

theorem pairReachable_spec (c : Fin q) (x y : V) :
    pairReachable old partner c x y = true ↔ Walk.Reachable (Kempe.UsesPair old c (partner c)) x y :=
  reachableWithin_complete _ _ (pairAdjacent_spec old partner c) x y

/-- Index of the first listed vertex in the given two-color component. -/
def componentIndex (c : Fin q) (x : V) : Fin G.vertices.length :=
  ⟨G.vertices.findIdx (fun z => pairReachable old partner c z x),
    List.findIdx_lt_length_of_exists ⟨x, G.mem_vertices x,
      (pairReachable_spec old partner c x x).mpr ⟨0, ⟨.nil _⟩⟩⟩⟩

theorem componentIndex_reaches (c : Fin q) (x : V) :
    Walk.Reachable (Kempe.UsesPair old c (partner c))
      G.vertices[(componentIndex old partner c x).val] x := by
  apply (pairReachable_spec old partner c _ _).mp
  exact List.findIdx_getElem (p := fun z => pairReachable old partner c z x)

theorem componentIndex_eq_of_edge (c : Fin q) {x y : V}
    (edge : Kempe.UsesPair old c (partner c) x y) :
    componentIndex old partner c x = componentIndex old partner c y := by
  have hBool (z : V) : pairReachable old partner c z x = pairReachable old partner c z y := by
    apply Bool.eq_iff_iff.mpr
    rw [pairReachable_spec, pairReachable_spec]
    constructor
    · rintro ⟨j, ⟨w⟩⟩
      exact ⟨1 + j, ⟨w.append (.single edge)⟩⟩
    · rintro ⟨j, ⟨w⟩⟩
      exact ⟨1 + j, ⟨w.append (.single (Kempe.usesPair_symm old c (partner c) edge))⟩⟩
  apply Fin.ext
  exact congrArg G.vertices.findIdx (funext hBool)

theorem componentIndex_eq_iff_reachable (c : Fin q) {x y : V} :
    componentIndex old partner c x = componentIndex old partner c y ↔
      Walk.Reachable (Kempe.UsesPair old c (partner c)) x y := by
  constructor
  · intro same
    have rx := componentIndex_reaches old partner c x
    have ry := componentIndex_reaches old partner c y
    change Walk.Reachable (Kempe.UsesPair old c (partner c))
      (G.vertices.get (componentIndex old partner c x)) x at rx
    change Walk.Reachable (Kempe.UsesPair old c (partner c))
      (G.vertices.get (componentIndex old partner c y)) y at ry
    rw [same] at rx
    obtain ⟨i, ⟨toX⟩⟩ := rx
    obtain ⟨j, ⟨toY⟩⟩ := ry
    exact ⟨j + i, ⟨(toX.reverse (fun _ _ h => Kempe.usesPair_symm old c (partner c) h)).append toY⟩⟩
  · rintro ⟨length, ⟨path⟩⟩
    induction path with
    | nil => rfl
    | cons edge tail ih => exact (componentIndex_eq_of_edge old partner c edge).trans ih

end FiniteReachability

private def packIndex {n : Nat} (c : Fin q) (v : Fin n) : Fin (q * n) :=
  ⟨v.val + n * c.val, by
    have h := Nat.mul_le_mul_left n (Nat.succ_le_of_lt c.isLt)
    rw [Nat.mul_succ] at h
    rw [Nat.mul_comm q n]
    have hv := v.isLt
    omega⟩

private theorem packIndex_eq {n : Nat} {c d : Fin q} {v w : Fin n}
    (h : packIndex c v = packIndex d w) : c = d ∧ v = w := by
  have hval := congrArg Fin.val h
  change v.val + n * c.val = w.val + n * d.val at hval
  have hv : v.val = w.val := by
    have hm := congrArg (fun k : Nat => k % n) hval
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] using hm
  have hc : c.val = d.val := by
    have hd := congrArg (fun k : Nat => k / n) hval
    simpa only [Nat.add_mul_div_left _ _ v.pos, Nat.div_eq_of_lt v.isLt, Nat.div_eq_of_lt w.isLt,
      Nat.zero_add] using hd
  exact ⟨Fin.ext hc, Fin.ext hv⟩

section ApplyRound

variable [DecidableEq V]
variable (old : EdgeColoring G (Fin q)) (partner : Fin q → Fin q)

/-- The coin for a palette orbit and one of its components. Every vertex in that
component has the same index for both colors of the orbit. -/
def coinIndex (x : V) (c : Fin q) : Fin (q * G.vertices.length) :=
  let a := representative partner c
  packIndex a (componentIndex old partner a x)

theorem coinIndex_partner (involutive : ∀ c, partner (partner c) = c) (x : V) (c : Fin q) :
    coinIndex old partner x (partner c) = coinIndex old partner x c := by
  simp only [coinIndex, representative_partner partner involutive]

theorem coinIndex_eq_of_edge (involutive : ∀ c, partner (partner c) = c) {x y : V} (adj : G.Adj x y) :
    coinIndex old partner x (old.color x y adj) = coinIndex old partner y (old.color x y adj) := by
  let c := old.color x y adj
  let a := representative partner c
  have orbit : c = a ∨ c = partner a := (representative_eq_iff partner involutive).mp
    ((representative_idempotent partner involutive c).symm)
  exact congrArg (packIndex a) (componentIndex_eq_of_edge old partner a ⟨adj, orbit⟩)

theorem coinIndex_eq_implies_component {x y : V} {c d : Fin q}
    (equal : coinIndex old partner x c = coinIndex old partner y d) :
    representative partner c = representative partner d ∧
      componentIndex old partner (representative partner c) x =
        componentIndex old partner (representative partner d) y := by
  obtain ⟨same, comp⟩ := packIndex_eq equal
  exact ⟨same, comp⟩

/-- Two locations use the same coin exactly when their palette orbit and
two-color component coincide. -/
theorem coinIndex_eq_iff {x y : V} {c d : Fin q} :
    coinIndex old partner x c = coinIndex old partner y d ↔
      representative partner c = representative partner d ∧
        Walk.Reachable (Kempe.UsesPair old (representative partner c)
          (partner (representative partner c))) x y := by
  constructor
  · intro equal
    obtain ⟨same, component⟩ := coinIndex_eq_implies_component old partner equal
    refine ⟨same, (componentIndex_eq_iff_reachable old partner (representative partner c)).mp ?_⟩
    simpa only [same] using component
  · rintro ⟨same, reach⟩
    have component := (componentIndex_eq_iff_reachable old partner (representative partner c)).mpr reach
    simp only [coinIndex]
    rw [component, same]

/-- The random effect at vertex `x` on palette entry `c` is exactly one bit. -/
def applyColor (bits : Fin (q * G.vertices.length) → Bool) (x : V) (c : Fin q) : Fin q :=
  if bits (coinIndex old partner x c) then partner c else c

theorem applyColor_involutive (involutive : ∀ c, partner (partner c) = c)
    (bits : Fin (q * G.vertices.length) → Bool) (x : V) (c : Fin q) :
    applyColor old partner bits x (applyColor old partner bits x c) = c := by
  unfold applyColor
  split
  · rename_i h
    simp only [coinIndex_partner old partner involutive, if_pos h, involutive]
  · rfl

/-- Swap every selected component simultaneously. Local permutations preserve
properness, and both endpoints of every edge use the same component bit. -/
def recolor (involutive : ∀ c, partner (partner c) = c)
    (bits : Fin (q * G.vertices.length) → Bool) : EdgeColoring G (Fin q) where
  color x y adj := applyColor old partner bits x (old.color x y adj)
  symm x y adj := by
    rw [← old.symm x y adj]
    simp only [applyColor, coinIndex_eq_of_edge old partner involutive adj]
  proper x y z hy hz ne eq := by
    apply old.proper x y z hy hz ne
    have same := congrArg (applyColor old partner bits x) eq
    simpa only [applyColor_involutive old partner involutive] using same

end ApplyRound

/-- Sample all component coins as independent fair bits. -/
def law (G : Graph V) (q : Nat) : FiniteProbability (Fin (q * G.vertices.length) → Bool) :=
  RandomCut.law (q * G.vertices.length)

section MissingColors

variable [DecidableEq V] {D : Nat}
variable (old : EdgeColoring G (Fin (D + 1))) (partner : Fin (D + 1) → Fin (D + 1))

/-- The unique missing color follows the same one-bit permutation at its vertex. -/
theorem recolor_missingColor (involutive : ∀ c, partner (partner c) = c)
    (bits : Fin ((D + 1) * G.vertices.length) → Bool) (regular : G.Regular D) (x : V) :
    (recolor old partner involutive bits).missingColor regular x =
      applyColor old partner bits x (old.missingColor regular x) := by
  symm
  apply (recolor old partner involutive bits).eq_missingColor_of_isMissing regular
  intro y adj eq
  apply old.missingColor_isMissing regular x y adj
  have same := congrArg (applyColor old partner bits x) eq
  simpa only [recolor, applyColor_involutive old partner involutive] using same

/-- Each component coin controls the missing color of at most two vertices. -/
theorem coin_affects_at_most_two (involutive : ∀ c, partner (partner c) = c)
    (regular : G.Regular D) (coin : Fin ((D + 1) * G.vertices.length)) :
    ∃ affected : List V, affected.Nodup ∧ affected.length ≤ 2 ∧
      ∀ x, coinIndex old partner x (old.missingColor regular x) = coin →
        partner (old.missingColor regular x) ≠ old.missingColor regular x → x ∈ affected := by
  classical
  let missing := old.missingColor regular
  by_cases used : ∃ x, coinIndex old partner x (missing x) = coin ∧ partner (missing x) ≠ missing x
  · obtain ⟨x₀, h₀, _⟩ := used
    let c := representative partner (missing x₀)
    let root := G.vertices.get (componentIndex old partner c x₀)
    obtain ⟨affected, nodup, size, covers⟩ :=
      Kempe.interchangeAt_changes_at_most_two old c (partner c) regular root
    refine ⟨affected, nodup, size, ?_⟩
    intro x hx moved
    change coinIndex old partner x (missing x) = coin at hx
    obtain ⟨same, sameComponent⟩ := coinIndex_eq_implies_component old partner (hx.trans h₀.symm)
    change representative partner (missing x) = c at same
    change componentIndex old partner (representative partner (missing x)) x =
      componentIndex old partner c x₀ at sameComponent
    have reaches := componentIndex_reaches old partner (representative partner (missing x)) x
    rw [same] at reaches sameComponent
    change Walk.Reachable (Kempe.UsesPair old c (partner c))
      (G.vertices.get (componentIndex old partner c x)) x at reaches
    rw [sameComponent] at reaches
    have sameOrbit : missing x = c ∨ missing x = partner c := by
      apply (representative_eq_iff partner involutive).mp
      exact same.trans (representative_idempotent partner involutive (missing x₀)).symm
    have sameSwap : Kempe.swap c (partner c) (missing x) = partner (missing x) := by
      rcases sameOrbit with h | h
      · rw [h, Kempe.swap_left]
      · rw [h, Kempe.swap_right, involutive]
    apply covers x
    rw [Kempe.interchangeAt_missingColor_of_reachable old c (partner c) regular reaches]
    rw [show old.missingColor regular x = missing x from rfl, sameSwap]
    exact moved
  · exact ⟨[], List.nodup_nil, by simp, fun x h moved => False.elim (used ⟨x, h, moved⟩)⟩

/-- Two recolorings whose coin assignments differ only at one coordinate can
give different missing colors at at most two vertices. -/
theorem recolor_coin_changes_at_most_two (involutive : ∀ c, partner (partner c) = c)
    (regular : G.Regular D) (coin : Fin ((D + 1) * G.vertices.length))
    (first second : Fin ((D + 1) * G.vertices.length) → Bool)
    (agree : ∀ i, i ≠ coin → first i = second i) :
    ∃ affected : List V, affected.Nodup ∧ affected.length ≤ 2 ∧
      ∀ x, (recolor old partner involutive first).missingColor regular x ≠
        (recolor old partner involutive second).missingColor regular x → x ∈ affected := by
  obtain ⟨affected, nodup, size, covers⟩ := coin_affects_at_most_two old partner involutive regular coin
  refine ⟨affected, nodup, size, ?_⟩
  intro x different
  simp only [recolor_missingColor, applyColor] at different
  apply covers x
  · apply Classical.byContradiction
    intro h
    rw [agree _ h] at different
    exact different rfl
  · intro h
    rw [h, ite_self, ite_self] at different
    exact different rfl

/-- The one-vertex transition averages the current color and its paired color. -/
theorem recolor_missingColor_mass (involutive : ∀ c, partner (partner c) = c)
    (regular : G.Regular D) (x : V) (test : Fin (D + 1) → Bool) :
    (law G (D + 1)).mass (fun bits => test ((recolor old partner involutive bits).missingColor regular x)) =
      (1 / 2 : Rat) * ((if test (old.missingColor regular x) then 1 else 0) +
        (if test (partner (old.missingColor regular x)) then 1 else 0)) := by
  let c := old.missingColor regular x
  let choice : Bool → Bool := fun bit => test (if bit then partner c else c)
  have event : (fun bits => test ((recolor old partner involutive bits).missingColor regular x)) =
      (fun bits => choice (bits (coinIndex old partner x c))) := by
    funext bits
    rw [recolor_missingColor]
    rfl
  rw [event, law, RandomCut.law, mass_coordinate]
  unfold RandomCut.fairBit FiniteProbability.mass
  rw [expectation_bernoulli, show 1 - (1 / 2 : Rat) = 1 / 2 by grind [Rat.div_def]]
  simp [choice, c, Rat.mul_add, Rat.add_comm]

/-- Distinct component bits give independent missing-color outcomes, even if
the two vertices use the same palette pair. -/
theorem recolor_missingColors_independent (involutive : ∀ c, partner (partner c) = c)
    (regular : G.Regular D) (x y : V)
    (distinct : coinIndex old partner x (old.missingColor regular x) ≠
      coinIndex old partner y (old.missingColor regular y)) (a b : Fin (D + 1) → Bool) :
    (law G (D + 1)).mass (fun bits => a ((recolor old partner involutive bits).missingColor regular x) &&
      b ((recolor old partner involutive bits).missingColor regular y)) =
      (law G (D + 1)).mass (fun bits => a ((recolor old partner involutive bits).missingColor regular x)) *
      (law G (D + 1)).mass (fun bits => b ((recolor old partner involutive bits).missingColor regular y)) := by
  let cx := old.missingColor regular x
  let cy := old.missingColor regular y
  let left : Bool → Bool := fun bit => a (if bit then partner cx else cx)
  let right : Bool → Bool := fun bit => b (if bit then partner cy else cy)
  simp only [recolor_missingColor]
  change (law G (D + 1)).mass (fun bits =>
    left (bits (coinIndex old partner x cx)) && right (bits (coinIndex old partner y cy))) =
    (law G (D + 1)).mass (fun bits => left (bits (coinIndex old partner x cx))) *
      (law G (D + 1)).mass (fun bits => right (bits (coinIndex old partner y cy)))
  unfold law RandomCut.law
  rw [mass_two_coordinates (fun _ => RandomCut.fairBit) distinct left right, mass_coordinate, mass_coordinate]

end MissingColors

section Modular

variable [DecidableEq V]

/-- One round for the pairing at the indicated modular shift. -/
def recolorAtShift (old : EdgeColoring G (Fin q)) (shift : Fin q)
    (bits : Fin (q * G.vertices.length) → Bool) : EdgeColoring G (Fin q) :=
  recolor old (ModularPairing.partner shift) (ModularPairing.partner_involution shift) bits

end Modular

end WeakTotalColoring.KempeRound
