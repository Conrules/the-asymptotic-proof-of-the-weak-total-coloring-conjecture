import WeakTotalColoring.ReserveCompletion
import WeakTotalColoring.ReserveTargetTests
import WeakTotalColoring.CoverageRows

namespace WeakTotalColoring

universe u v w s a

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
variable {I : Type w} {n : Nat} {main : MainMatchingData old missing I} {base : ReserveGeometry old missing n}

/-- The legal reserve options supplied by the fixed roles, marks,
orientation and the reserve palette. -/
structure ReserveEligibility (main : MainMatchingData old missing I) (base : ReserveGeometry old missing n) where
  legal : ∀ x, Fin (base.count x) → Bool
  center_marked : ∀ x i, legal x i = true → main.marked (base.center x i)
  terminal_marked : ∀ x i, legal x i = true → main.marked (base.terminal x i)
  target_directed : ∀ x i, legal x i = true → main.forward (base.center x i) (base.target x)
  terminal_directed : ∀ x i, legal x i = true → main.forward (base.center x i) (base.terminal x i)
  reserve_color : ∀ x i, legal x i = true → ¬ main.ordinary (base.options.color x i)

namespace ReserveEligibility

variable (eligibility : ReserveEligibility main base)

noncomputable def uncoveredIndices (main : MainMatchingData old missing I)
    (base : ReserveGeometry old missing n) : List (Fin n) :=
  open Classical in (List.finRange n).filter (fun x => decide (¬ main.Targeted (base.target x)))

noncomputable def uncoveredAt (main : MainMatchingData old missing I) (base : ReserveGeometry old missing n)
    (x : Fin (uncoveredIndices main base).length) : Fin n := (uncoveredIndices main base).get x

theorem uncoveredAt_injective (main : MainMatchingData old missing I) (base : ReserveGeometry old missing n) :
    ∀ {x y}, uncoveredAt main base x = uncoveredAt main base y → x = y := by
  intro x y eq
  have nodup : (uncoveredIndices main base).Nodup := (List.nodup_finRange n).filter _
  exact Fin.ext ((List.getElem_inj nodup).mp eq)

theorem uncoveredAt_not_targeted (main : MainMatchingData old missing I) (base : ReserveGeometry old missing n)
    (x : Fin (uncoveredIndices main base).length) :
    ¬ main.Targeted (base.target (uncoveredAt main base x)) := by
  classical
  have listed := List.get_mem (uncoveredIndices main base) x
  exact of_decide_eq_true (List.mem_filter.mp listed).2

def legalIndices (x : Fin n) : List (Fin (base.count x)) :=
  (List.finRange (base.count x)).filter (eligibility.legal x)

def legalAt (x : Fin n) (i : Fin (eligibility.legalIndices x).length) : Fin (base.count x) :=
  (eligibility.legalIndices x).get i

theorem legalAt_legal (x : Fin n) (i : Fin (eligibility.legalIndices x).length) :
    eligibility.legal x (eligibility.legalAt x i) = true :=
  (List.mem_filter.mp (List.get_mem (eligibility.legalIndices x) i)).2

theorem legalAt_injective (x : Fin n) :
    ∀ {i j}, eligibility.legalAt x i = eligibility.legalAt x j → i = j := by
  intro i j eq
  have nodup : (eligibility.legalIndices x).Nodup := (List.nodup_finRange _).filter _
  exact Fin.ext ((List.getElem_inj nodup).mp eq)

theorem legalIndices_length_le (x : Fin n) : (eligibility.legalIndices x).length ≤ base.count x := by
  unfold legalIndices
  simpa only [List.length_finRange] using List.length_filter_le (eligibility.legal x) (List.finRange _)

/-- Delete all covered rows and all ineligible choices, with the
remaining finite indices retaining their original geometry. -/
noncomputable def restricted : ReserveGeometry old missing (uncoveredIndices main base).length where
  count x := (eligibility.legalIndices (uncoveredAt main base x)).length
  target x := base.target (uncoveredAt main base x)
  center x i := base.center (uncoveredAt main base x) (eligibility.legalAt (uncoveredAt main base x) i)
  terminal x i := base.terminal (uncoveredAt main base x) (eligibility.legalAt (uncoveredAt main base x) i)
  target_adj x i := base.target_adj (uncoveredAt main base x) (eligibility.legalAt (uncoveredAt main base x) i)
  terminal_adj x i := base.terminal_adj (uncoveredAt main base x) (eligibility.legalAt (uncoveredAt main base x) i)
  shifted x i := base.shifted (uncoveredAt main base x) (eligibility.legalAt (uncoveredAt main base x) i)
  center_injective := fun eq => eligibility.legalAt_injective _ (base.center_injective eq)

theorem restricted_target_injective
    (sites : ∀ {x y}, base.target x = base.target y → x = y) :
    ∀ {x y}, eligibility.restricted.target x = eligibility.restricted.target y → x = y :=
  fun eq => uncoveredAt_injective main base (sites eq)

theorem restricted_targets_exact (exhaustive : ∀ z, ∃ x, base.target x = z) (z : V) :
    (∃ x, eligibility.restricted.target x = z) ↔ ¬ main.Targeted z := by
  classical
  constructor
  · rintro ⟨x, hx⟩ used
    exact uncoveredAt_not_targeted main base x (hx.symm ▸ used)
  · intro missed
    obtain ⟨x, hx⟩ := exhaustive z
    have listed : x ∈ uncoveredIndices main base := by
      unfold uncoveredIndices
      exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true (hx.symm ▸ missed)⟩
    obtain ⟨i, hi⟩ := List.get_of_mem listed
    exact ⟨i, (congrArg base.target hi).trans hx⟩

theorem placement (sites : ∀ {x y}, base.target x = base.target y → x = y)
    (exhaustive : ∀ z, ∃ x, base.target x = z) :
    ReservePlacement main eligibility.restricted where
  target_injective := eligibility.restricted_target_injective sites
  targets_exact := eligibility.restricted_targets_exact exhaustive
  center_marked x i := eligibility.center_marked _ _ (eligibility.legalAt_legal (uncoveredAt main base x) i)
  terminal_marked x i := eligibility.terminal_marked _ _ (eligibility.legalAt_legal (uncoveredAt main base x) i)
  target_directed x i := eligibility.target_directed _ _ (eligibility.legalAt_legal (uncoveredAt main base x) i)
  terminal_directed x i := eligibility.terminal_directed _ _ (eligibility.legalAt_legal (uncoveredAt main base x) i)
  reserve_color x i := eligibility.reserve_color _ _ (eligibility.legalAt_legal (uncoveredAt main base x) i)

/-- The explicit A_z rows restrict to the targets left by the main
matching and meet all the local-lemma counting hypotheses. -/
noncomputable def restrictedTests {R : Nat} (cap : Nat)
    (sites : ∀ {x y}, base.target x = base.target y → x = y)
    (absent : ∀ x y (h : G.Adj x y), old.color x y h ≠ missing x)
    (small : ∀ x i, eligibility.legal x i = true →
      (ReserveTargetTests.missingRow (G := G) missing (base.center x i) (missing (base.target x))).length ≤ cap)
    (leftover : ∀ z, ((ReserveTargetTests.row missing old cap z).filter
      (fun x => open Classical in decide (¬ main.Targeted x))).length ≤ R) :
    eligibility.restricted.TestRows R := by
  classical
  let member (z : V) (x : Fin (uncoveredIndices main base).length) : Bool :=
    decide (eligibility.restricted.target x ∈ ReserveTargetTests.row missing old cap z)
  refine ⟨member, ?_, ?_, ?_⟩
  · intro z
    let chosen := (List.finRange (uncoveredIndices main base).length).filter (member z)
    let targets := chosen.map eligibility.restricted.target
    have distinct : targets.Nodup := by
      apply List.pairwise_map.mpr
      apply ((List.nodup_finRange _).filter _).imp
      intro x y different eq
      exact different (eligibility.restricted_target_injective sites eq)
    have sub : targets ⊆ (ReserveTargetTests.row missing old cap z).filter
        (fun x => decide (¬ main.Targeted x)) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have onTest : eligibility.restricted.target j ∈ ReserveTargetTests.row missing old cap z :=
        of_decide_eq_true (List.mem_filter.mp hj).2
      exact List.mem_filter.mpr ⟨onTest, decide_eq_true (uncoveredAt_not_targeted main base j)⟩
    have count := Nat.le_trans (distinct.length_le_of_subset sub) (leftover z)
    simpa only [targets, List.length_map] using count
  · intro x y adj
    exact decide_eq_true (ReserveTargetTests.adjacent_mem_row missing cap adj)
  · intro z x i used
    apply decide_eq_true
    exact ReserveTargetTests.reserve_target_mem_of_endpoint missing eligibility.restricted cap absent x i
      (small _ _ (eligibility.legalAt_legal _ i)) used

end ReserveEligibility

variable {S : Type s} {J : Type a}

theorem MainMatchingData.host_covered_iff_targeted (main : MainMatchingData old missing I)
    (host : MultiHypergraph S J) (chosen : List J) (targetSlot : V → S) (selectedItem : I → J)
    (exhaustive : ∀ j, j ∈ chosen ↔ ∃ i, selectedItem i = j)
    (incidence : ∀ i x, host.contains (selectedItem i) (targetSlot x) = true ↔ main.usesSlot i (.target x))
    (x : V) : host.Covers chosen (targetSlot x) ↔ main.Targeted x := by
  rw [main.targeted_iff_covered_slot]
  constructor
  · rintro ⟨j, hj, hit⟩
    obtain ⟨i, rfl⟩ := (exhaustive j).mp hj
    exact ⟨i, (incidence i x).mp hit⟩
  · rintro ⟨i, hit⟩
    exact ⟨selectedItem i, (exhaustive _).mpr ⟨i, rfl⟩, (incidence i x).mpr hit⟩

/-- Transfer the uncovered-slot bound of the hypergraph matching
back to the corresponding vertex test row. -/
theorem MainMatchingData.leftover_test_eq_uncovered (main : MainMatchingData old missing I)
    (host : MultiHypergraph S J) (chosen : List J) (targetSlot : V → S)
    (represents : ∀ x, host.Covers chosen (targetSlot x) ↔ main.Targeted x) (row : List V) :
    (row.filter (fun x => open Classical in decide (¬ main.Targeted x))).length =
      host.uncoveredIn chosen (row.map targetSlot) := by
  classical
  unfold MultiHypergraph.uncoveredIn
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  exact decide_eq_decide.mpr (not_congr (represents x)).symm

namespace ReserveEligibility

/-- The main matching under the explicit target tests A_z extends to
a total coloring when the legal reserve rows have the stated sizes. -/
theorem totalColorable_from_tested_main {k n D R L : Nat}
    {edge : EdgeColoring G (Fin k)} {miss : V → Fin k}
    {main : MainMatchingData edge miss I} {base : ReserveGeometry edge miss n}
    (eligibility : ReserveEligibility main base) [DecidableEq V]
    (sites : ∀ {x y}, base.target x = base.target y → x = y)
    (exhaustive : ∀ z, ∃ x, base.target x = z)
    (absent : ∀ x y (h : G.Adj x y), edge.color x y h ≠ miss x)
    (cap : Nat)
    (small : ∀ x i, eligibility.legal x i = true →
      (ReserveTargetTests.missingRow (G := G) miss (base.center x i) (miss (base.target x))).length ≤ cap)
    (large : 10 ^ 40 ≤ D) (thin : R * 10 ^ 40 ≤ D) (many : D ≤ L * 2500000000000000)
    (lower : ∀ x, L ≤ (eligibility.legalIndices x).length) (upper : ∀ x, base.count x ≤ D)
    (host : MultiHypergraph S J) (chosen : List J) (targetSlot : V → S)
    (represents : ∀ x, host.Covers chosen (targetSlot x) ↔ main.Targeted x)
    (tests : ∀ z, host.uncoveredIn chosen (ReserveTargetTests.slotRow miss edge cap targetSlot z) ≤ R) :
    TotalColorable G (k+1) := by
  apply (eligibility.placement sites exhaustive).totalColorable absent large thin many
    (fun x => lower (uncoveredAt main base x))
    (fun x => Nat.le_trans (eligibility.legalIndices_length_le (uncoveredAt main base x)) (upper _))
  apply eligibility.restrictedTests cap sites absent small
  intro z
  rw [main.leftover_test_eq_uncovered host chosen targetSlot represents]
  exact tests z

end ReserveEligibility

end WeakTotalColoring
