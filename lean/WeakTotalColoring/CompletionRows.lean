import WeakTotalColoring.LabelledCompletion
import WeakTotalColoring.CleanupTests

namespace WeakTotalColoring.DegreeCompletion

universe u v w

variable {S : Type u} {I : Type v} {T : Type w}
variable (H : MultiHypergraph S I)

def nontargetDeficit (target : S → Bool) (minimum : Nat) (s : S) : Nat :=
  if target s then 0 else minimum - H.degree s

theorem nontargetDeficit_le (target : S → Bool) (minimum : Nat) (s : S) :
    nontargetDeficit H target minimum s ≤ minimum := by
  unfold nontargetDeficit
  split <;> omega

theorem nontargetDeficit_zero_of_target (target : S → Bool) (minimum : Nat) {s : S}
    (marked : target s = true) : nontargetDeficit H target minimum s = 0 := by
  simp [nontargetDeficit, marked]

theorem completed_nontarget_degree {k : Nat} (zero : Fin k) (target : S → Bool)
    (minimum : Nat) (x : CopiedSlot S k minimum) (outside : target x.1 = false) :
    (completed (zero := zero) (nontargetDeficit_le H target minimum) H).degree x =
      max (H.degree x.1) minimum := by
  rw [completed_degree]
  simp only [nontargetDeficit, outside, Bool.false_eq_true, if_false]
  omega

theorem completed_target_degree {k : Nat} (zero : Fin k) (target : S → Bool)
    (minimum : Nat) (x : CopiedSlot S k minimum) (inside : target x.1 = true) :
    (completed (zero := zero) (nontargetDeficit_le H target minimum) H).degree x = H.degree x.1 := by
  rw [completed_degree, nontargetDeficit_zero_of_target H target minimum inside, Nat.add_zero]

/-- The test in a copied layer consists of the original row's slots in
that same layer. -/
def copiedRow {W : Type _} (row : T → List S) (test : T × W) : List (S × W) :=
  (row test.1).map (fun slot => (slot, test.2))

theorem copiedRow_length {W : Type _} (row : T → List S) (test : T × W) :
    (copiedRow row test).length = (row test.1).length :=
  List.length_map _

theorem copiedRow_nodup {W : Type _} (row : T → List S) (test : T × W)
    (distinct : (row test.1).Nodup) : (copiedRow row test).Nodup := by
  unfold copiedRow
  apply List.pairwise_map.mpr
  apply distinct.imp
  intro a b ne eq
  exact ne (congrArg Prod.fst eq)

theorem mem_copiedRow {W : Type _} (row : T → List S) (test : T × W) (slot : S × W) :
    slot ∈ copiedRow row test ↔ slot.1 ∈ row test.1 ∧ slot.2 = test.2 := by
  cases test with
  | mk t w =>
    cases slot with
    | mk s w' =>
      simp [copiedRow, Prod.mk.injEq, eq_comm (a := w) (b := w')]
      constructor
      · rintro ⟨a, listed, rfl, same⟩
        exact ⟨listed, same⟩
      · rintro ⟨listed, same⟩
        exact ⟨s, listed, rfl, same⟩

theorem copied_test_multiplicity {W : Type _} (tests : List T) (distinct : tests.Nodup)
    (copies : List W) (copyDistinct : copies.Nodup) (complete : ∀ w, w ∈ copies)
    (row : T → List S) (slot : S × W) :
    (ConflictCleanup.testsAtSlot (cartesian tests copies) (copiedRow row) slot).length =
      (ConflictCleanup.testsAtSlot tests row slot.1).length := by
  classical
  let first := ConflictCleanup.testsAtSlot (cartesian tests copies) (copiedRow row) slot
  let base := ConflictCleanup.testsAtSlot tests row slot.1
  let embed := fun t : T => (t, slot.2)
  have mapped : (base.map embed).Nodup := by
    apply List.pairwise_map.mpr
    apply (distinct.filter _).imp
    intro a b ne eq
    exact ne (congrArg Prod.fst eq)
  have perm : first.Perm (base.map embed) := by
    apply (List.perm_ext_iff_of_nodup ((cartesian_nodup distinct copyDistinct).filter _) mapped).mpr
    rintro ⟨t, w⟩
    constructor
    · intro item
      obtain ⟨listed, hit⟩ := List.mem_filter.mp item
      have contains : slot ∈ copiedRow row (t, w) := by simpa only [decide_eq_true_iff] using hit
      obtain ⟨atRow, same⟩ := (mem_copiedRow row (t, w) slot).mp contains
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨(mem_cartesian.mp listed).1,
        decide_eq_true atRow⟩, congrArg (fun index => (t, index)) same⟩
    · intro item
      obtain ⟨t', listed, eq⟩ := List.mem_map.mp item
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨inTests, hit⟩ := List.mem_filter.mp listed
      refine List.mem_filter.mpr ⟨mem_cartesian.mpr ⟨inTests, complete _⟩, ?_⟩
      simp only [decide_eq_true_iff]
      exact (mem_copiedRow row _ slot).mpr ⟨of_decide_eq_true hit, rfl⟩
  exact perm.length_eq.trans (List.length_map _)

end WeakTotalColoring.DegreeCompletion
