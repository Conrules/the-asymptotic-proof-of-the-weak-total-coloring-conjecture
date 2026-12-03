import WeakTotalColoring.ReserveGeometry

namespace WeakTotalColoring

universe u v w

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
variable {I : Type w}

/-- The stars selected by the main hypergraph matching. Public-slot
incidence and the conflict graph give the two compatibility laws. -/
structure MainMatchingData (old : EdgeColoring G C) (missing : V → C) (I : Type w) where
  ops : I → StarOperation old missing
  cycle : I → Prop
  marked : V → Prop
  ordinary : C → Prop
  forward : V → V → Prop
  orientation : ∀ {x y}, forward x y → ¬ forward y x
  directed : ∀ p : StarOperation.Position ops, forward p.center p.leaf
  usesSlot : I → OperationSlot V → Prop
  gammaSlot : V → OperationSlot V
  matching : ∀ {i j s}, usesSlot i s → usesSlot j s → i = j
  target_slot : ∀ i x, usesSlot i (.target x) ↔
    ∃ p : StarOperation.Position ops, p.operation = i ∧ p.leaf = x ∧ p.IsTarget
  center_slot : ∀ p : StarOperation.Position ops, ¬ cycle p.operation → usesSlot p.operation (.shared p.center)
  gamma_slot : ∀ (p : StarOperation.Position ops) (x : V), p.nextLeaf = none →
    (x = p.center ∨ x = p.leaf) → usesSlot p.operation (gammaSlot x)
  gamma_unmarked : ∀ (p : StarOperation.Position ops) (x : V), p.nextLeaf = none →
    (x = p.center ∨ x = p.leaf) → ¬ marked x
  unique_terminal : ∀ i a b, (ops i).next a = none → (ops i).next b = none → a = b
  center_unmarked : ∀ p : StarOperation.Position ops, ¬ marked p.center
  cycle_ordinary : ∀ p : StarOperation.Position ops, cycle p.operation → ordinary p.releasedColor
  ordinary_target : ∀ p : StarOperation.Position ops, ordinary p.releasedColor ↔ p.IsTarget
  color_compatible : ∀ p q : StarOperation.Position ops, p.operation ≠ q.operation →
    p.IsTarget → q.IsTarget → G.Adj p.leaf q.leaf → p.releasedColor ≠ q.releasedColor

def MainMatchingData.Targeted (main : MainMatchingData old missing I) (x : V) : Prop :=
  ∃ p : StarOperation.Position main.ops, p.leaf = x ∧ p.IsTarget

theorem MainMatchingData.targeted_iff_covered_slot (main : MainMatchingData old missing I) (x : V) :
    main.Targeted x ↔ ∃ i, main.usesSlot i (.target x) := by
  constructor
  · rintro ⟨p, hx, ht⟩
    exact ⟨p.operation, (main.target_slot p.operation x).mpr ⟨p, rfl, hx, ht⟩⟩
  · rintro ⟨i, covered⟩
    obtain ⟨p, _, hx, ht⟩ := (main.target_slot i x).mp covered
    exact ⟨p, hx, ht⟩

/-- Each uncovered target has one reserve row, and every option
in that row is legal for the orientation, marks and palette in use. -/
structure ReservePlacement (main : MainMatchingData old missing I)
    {n : Nat} (pool : ReserveGeometry old missing n) : Prop where
  target_injective : ∀ {x y}, pool.target x = pool.target y → x = y
  targets_exact : ∀ z, (∃ x, pool.target x = z) ↔ ¬ main.Targeted z
  center_marked : ∀ x i, main.marked (pool.center x i)
  terminal_marked : ∀ x i, main.marked (pool.terminal x i)
  target_directed : ∀ x i, main.forward (pool.center x i) (pool.target x)
  terminal_directed : ∀ x i, main.forward (pool.center x i) (pool.terminal x i)
  reserve_color : ∀ x i, ¬ main.ordinary (pool.options.color x i)

namespace ReservePlacement

variable {main : MainMatchingData old missing I} {n : Nat} {pool : ReserveGeometry old missing n}
variable (placement : ReservePlacement main pool)
variable (chosen : pool.options.Outcome)
variable (absent : ∀ x y (h : G.Adj x y), old.color x y h ≠ missing x)

private def unifiedOperations : I ⊕ Fin n → StarOperation old missing :=
  Sum.elim main.ops (fun x => pool.reserveStar x (chosen x) absent)

private def selectedReserve : I ⊕ Fin n → Prop
  | .inl _ => False
  | .inr _ => True

private theorem finTwo (j : Fin 2) : j = 0 ∨ j = 1 := by
  have h : j.val = 0 ∨ j.val = 1 := by omega
  exact h.imp Fin.ext Fin.ext

private theorem next_none_of_nextLeaf_none {J : Type _} {ops : J → StarOperation old missing}
    (p : StarOperation.Position ops) (ht : p.nextLeaf = none) :
    (ops p.operation).next p.index = none := by
  cases he : (ops p.operation).next p.index <;> simp [StarOperation.Position.nextLeaf, he] at *

private theorem reserve_end_index (x : Fin n)
    (j : Fin ((pool.reserveStar x (chosen x) absent).size))
    (ht : (pool.reserveStar x (chosen x) absent).next j = none) :
    j = (1 : Fin 2) := by
  rcases finTwo j with rfl | rfl
  · change (some (1 : Fin 2) : Option (Fin 2)) = none at ht
    cases ht
  · rfl

private noncomputable def reserveLookup (z : V) : Option (I ⊕ Fin n) :=
  open Classical in
    if h : ∃ x, pool.target x = z then some (.inr (Classical.choose h)) else none

include placement in
private theorem reserveLookup_at (x : Fin n) :
    reserveLookup (I := I) (pool := pool) (pool.target x) = some (.inr x) := by
  let selected : ∃ y, pool.target y = pool.target x := ⟨x, rfl⟩
  unfold reserveLookup
  rw [dif_pos selected, placement.target_injective (Classical.choose_spec selected)]

/-- For every reserve selection, combine the actual selected main
stars with the selected two-edge stars at the uncovered vertices. -/
noncomputable def toInput : MainReserveInput old missing (I ⊕ Fin n) where
  ops := unifiedOperations (main := main) chosen absent
  reserve := selectedReserve
  cycle := Sum.elim main.cycle (fun _ => False)
  marked := main.marked
  ordinary := main.ordinary
  forward := main.forward
  orientation := main.orientation
  directed := by
    rintro ⟨i, j⟩
    cases i with
    | inl i => exact main.directed ⟨i, j⟩
    | inr x =>
      rcases finTwo j with rfl | rfl
      · exact placement.target_directed x (chosen x)
      · exact placement.terminal_directed x (chosen x)
  usesSlot := Sum.elim main.usesSlot (fun _ _ => False)
  gammaSlot := main.gammaSlot
  mainMatching := by
    rintro (i|x) (j|y) s hi hj atI atJ
    · exact congrArg Sum.inl (main.matching atI atJ)
    · exact (hj trivial).elim
    · exact (hi trivial).elim
    · exact (hi trivial).elim
  mainTargetSlot := by
    rintro ⟨i,j⟩ hmain target
    cases i with
    | inl i => exact (main.target_slot i ((main.ops i).leaf j)).mpr ⟨⟨i,j⟩, rfl, rfl, target⟩
    | inr x => exact (hmain trivial).elim
  mainCenterSlot := by
    rintro ⟨i,j⟩ hmain hpath
    cases i with
    | inl i => exact main.center_slot ⟨i,j⟩ hpath
    | inr x => exact (hmain trivial).elim
  mainGammaSlot := by
    rintro ⟨i,j⟩ x hmain ht endAt
    cases i with
    | inl i => exact main.gamma_slot ⟨i,j⟩ x ht endAt
    | inr y => exact (hmain trivial).elim
  mainGammaUnmarked := by
    rintro ⟨i,j⟩ x hmain ht endAt
    cases i with
    | inl i => exact main.gamma_unmarked ⟨i,j⟩ x ht endAt
    | inr y => exact (hmain trivial).elim
  reserveGammaMarked := by
    rintro ⟨i,j⟩ z reserve ht atEnd
    cases i with
    | inl i => exact reserve.elim
    | inr x =>
      have index := reserve_end_index chosen absent x j
        (next_none_of_nextLeaf_none (ops := unifiedOperations (main := main) chosen absent) ⟨.inr x,j⟩ ht)
      subst j
      rcases atEnd with eq | eq
      · exact eq.symm ▸ placement.center_marked x (chosen x)
      · exact eq.symm ▸ placement.terminal_marked x (chosen x)
  reserveHasTerminal := by
    rintro (i|x) reserve
    · exact reserve.elim
    · exact ⟨⟨.inr x,(1 : Fin 2)⟩, rfl, rfl⟩
  uniqueTerminal := by
    rintro ⟨i,j⟩ ⟨q,k⟩ he ht hk
    change i = q at he
    subst q
    cases i with
    | inl i =>
      have h := main.unique_terminal i j k
        (next_none_of_nextLeaf_none (ops := unifiedOperations (main := main) chosen absent) ⟨.inl i,j⟩ ht)
        (next_none_of_nextLeaf_none (ops := unifiedOperations (main := main) chosen absent) ⟨.inl i,k⟩ hk)
      cases h
      rfl
    | inr x =>
      have jOne := reserve_end_index chosen absent x j
        (next_none_of_nextLeaf_none (ops := unifiedOperations (main := main) chosen absent) ⟨.inr x,j⟩ ht)
      have kOne := reserve_end_index chosen absent x k
        (next_none_of_nextLeaf_none (ops := unifiedOperations (main := main) chosen absent) ⟨.inr x,k⟩ hk)
      rw [jOne,kOne]
  mainCenterUnmarked := by
    rintro ⟨i,j⟩ hmain
    cases i with
    | inl i => exact main.center_unmarked ⟨i,j⟩
    | inr x => exact (hmain trivial).elim
  cycleOrdinary := by
    rintro ⟨i,j⟩ hmain hcycle
    cases i with
    | inl i => exact main.cycle_ordinary ⟨i,j⟩ hcycle
    | inr x => exact (hmain trivial).elim
  ordinaryMainTarget := by
    rintro ⟨i,j⟩ hmain
    cases i with
    | inl i => exact main.ordinary_target ⟨i,j⟩
    | inr x => exact (hmain trivial).elim
  reserveTargetColor := by
    rintro ⟨i,j⟩ reserve target
    cases i with
    | inl i => exact reserve.elim
    | inr x =>
      change j = (0 : Fin 2) at target
      subst j
      exact placement.reserve_color x (chosen x)
  covered := by
    classical
    intro z
    by_cases covered : main.Targeted z
    · obtain ⟨⟨i,j⟩, hz, ht⟩ := covered
      exact ⟨⟨.inl i,j⟩, hz, ht⟩
    · obtain ⟨x, hx⟩ := (placement.targets_exact z).mpr covered
      exact ⟨⟨.inr x,(0 : Fin 2)⟩, hx, rfl⟩
  reserveTarget := reserveLookup (pool := pool)
  reserveTargetLookup := by
    rintro ⟨i,j⟩ reserve target
    cases i with
    | inl i => exact reserve.elim
    | inr x =>
      change j = (0 : Fin 2) at target
      subst j
      exact reserveLookup_at placement x
  reserveUsesUncovered := by
    rintro ⟨i,j⟩ hmain target
    cases i with
    | inl i =>
      change reserveLookup (I := I) (pool := pool) ((main.ops i).leaf j) = none
      have used : main.Targeted ((main.ops i).leaf j) := ⟨⟨i,j⟩, rfl, target⟩
      unfold reserveLookup
      rw [dif_neg (fun h => (placement.targets_exact _).mp h used)]
    | inr x => exact (hmain trivial).elim
  mainColorCompatible := by
    rintro ⟨i,j⟩ ⟨q,k⟩ hmain hmain' different target target' adjacent
    cases i with
    | inl i =>
      cases q with
      | inl q =>
        exact main.color_compatible ⟨i,j⟩ ⟨q,k⟩ (fun h => different (congrArg Sum.inl h))
          target target' adjacent
      | inr x => exact (hmain' trivial).elim
    | inr x => exact (hmain trivial).elim

/-- The corresponding reserve geometry supplies precisely the links
from selected options to their positions in the combined family. -/
noncomputable def realization :
    ReserveRealization pool.options chosen (placement.toInput chosen absent) where
  index := Sum.inr
  indexed := by
    rintro (i|x) reserve
    · exact reserve.elim
    · exact ⟨x, rfl⟩
  matchesTarget := by
    rintro x ⟨i,j⟩ eq target
    change i = .inr x at eq
    subst i
    change j = (0 : Fin 2) at target
    subst j
    exact ⟨rfl, rfl⟩
  matchesEndpoint := by
    rintro x ⟨i,j⟩ z eq ht atEnd
    change i = .inr x at eq
    subst i
    have index := reserve_end_index chosen absent x j
      (next_none_of_nextLeaf_none (ops := unifiedOperations (main := main) chosen absent) ⟨.inr x,j⟩ ht)
    subst j
    exact atEnd.imp Eq.symm Eq.symm

/-- Lemma 12.1 with the accepted main matching and the legal
uncovered reserve rows as its inputs. -/
theorem totalColorable {k n D R L : Nat} {edge : EdgeColoring G (Fin k)} {miss : V → Fin k}
    {main : MainMatchingData edge miss I} {pool : ReserveGeometry edge miss n}
    (placement : ReservePlacement main pool) [DecidableEq V]
    (absent : ∀ x y (h : G.Adj x y), edge.color x y h ≠ miss x)
    (large : 10 ^ 40 ≤ D) (thin : R * 10 ^ 40 ≤ D) (many : D ≤ L * 2500000000000000)
    (lower : ∀ x, L ≤ pool.count x) (upper : ∀ x, pool.count x ≤ D)
    (tests : pool.TestRows R) :
    TotalColorable G (k + 1) := by
  apply pool.options.totalColorable_after_main_matching absent large thin many lower upper (pool.localBounds tests)
  intro chosen
  exact ⟨placement.toInput chosen absent, ⟨placement.realization chosen absent⟩⟩

end ReservePlacement

end WeakTotalColoring
