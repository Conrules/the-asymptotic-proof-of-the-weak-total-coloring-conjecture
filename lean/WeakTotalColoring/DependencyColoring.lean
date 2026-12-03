import WeakTotalColoring.Basic

namespace WeakTotalColoring.DependencyColoring

universe u v

variable {I : Type u} {K : Type v}

/-- Tests overlap if they read at least one common coordinate. -/
def Overlap (reads : I → K → Prop) (a b : I) : Prop :=
  ∃ k, reads a k ∧ reads b k

theorem Overlap.symm {reads : I → K → Prop} {a b : I} (overlap : Overlap reads a b) :
    Overlap reads b a := by
  obtain ⟨k, h₁, h₂⟩ := overlap
  exact ⟨k, h₂, h₁⟩

noncomputable def adjacent (reads : I → K → Prop) (a b : I) : Bool :=
  open Classical in decide (b ≠ a ∧ Overlap reads a b)

theorem adjacent_iff (reads : I → K → Prop) (a b : I) :
    adjacent reads a b = true ↔ b ≠ a ∧ Overlap reads a b := by
  classical
  exact decide_eq_true_iff

private theorem available_color {d : Nat} (forbidden : List (Fin (d + 1)))
    (cap : forbidden.length ≤ d) : ∃ c, c ∉ forbidden := by
  classical
  by_cases available : ∃ c, c ∉ forbidden
  · exact available
  · have listed : List.finRange (d + 1) ⊆ forbidden := by
      intro c _
      exact Classical.byContradiction (fun unlisted => available ⟨c, unlisted⟩)
    have short := (List.nodup_finRange _).length_le_of_subset listed
    rw [List.length_finRange] at short
    omega

/-- Greedy coloring of a finite coordinate-overlap graph with at most
`d + 1` classes when each test has at most `d` overlapping neighbors. -/
theorem exists_assign_classes (reads : I → K → Prop) (tests : List I) (d : Nat)
    (cap : ∀ i ∈ tests, (tests.filter (adjacent reads i)).length ≤ d) :
    ∃ assign : I → Fin (d + 1), ∀ a ∈ tests, ∀ b ∈ tests,
      a ≠ b → Overlap reads a b → assign a ≠ assign b := by
  classical
  induction tests with
  | nil =>
    exact ⟨fun _ => 0, fun a h => False.elim (List.not_mem_nil h)⟩
  | cons head tail ih =>
    have tailCap (a : I) (ha : a ∈ tail) :
        (tail.filter (adjacent reads a)).length ≤ d := by
      apply Nat.le_trans _ (cap a (List.mem_cons_of_mem _ ha))
      exact ((List.Sublist.cons head (List.Sublist.refl tail)).filter _).length_le
    obtain ⟨old, proper⟩ := ih tailCap
    let forbidden := (tail.filter (adjacent reads head)).map old
    have len : forbidden.length ≤ d := by
      unfold forbidden
      rw [List.length_map]
      apply Nat.le_trans _ (cap head List.mem_cons_self)
      exact ((List.Sublist.cons head (List.Sublist.refl tail)).filter _).length_le
    obtain ⟨chosen, free⟩ := available_color forbidden len
    have headProper {b : I} (hb : b ∈ tail) (ne : b ≠ head)
        (conflict : Overlap reads head b) : chosen ≠ old b := by
      intro same
      apply free
      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, (adjacent_iff reads _ _).mpr ⟨ne, conflict⟩⟩,
        same.symm⟩
    refine ⟨fun i => if i = head then chosen else old i, ?_⟩
    intro a ha b hb ne same
    by_cases aHead : a = head
    · subst a
      have bNot : b ≠ head := Ne.symm ne
      have bTail := (List.mem_cons.mp hb).resolve_left bNot
      simpa [bNot] using headProper bTail bNot same
    · have aTail := (List.mem_cons.mp ha).resolve_left aHead
      by_cases bHead : b = head
      · subst b
        simpa [aHead] using Ne.symm (headProper aTail aHead same.symm)
      · have bTail := (List.mem_cons.mp hb).resolve_left bHead
        simpa [aHead, bHead] using proper a aTail b bTail ne same

def classFor {r : Nat} (assign : I → Fin r) (tests : List I) (j : Fin r) : List I :=
  tests.filter (fun i => decide (assign i = j))

theorem mem_classFor {r : Nat} (assign : I → Fin r) (tests : List I) (j : Fin r) (i : I) :
    i ∈ classFor assign tests j ↔ i ∈ tests ∧ assign i = j := by
  simp [classFor]

theorem classFor_pairwise_disjoint {r : Nat} (reads : I → K → Prop) (tests : List I)
    (nd : tests.Nodup) (assign : I → Fin r)
    (proper : ∀ a ∈ tests, ∀ b ∈ tests, a ≠ b → Overlap reads a b → assign a ≠ assign b)
    (j : Fin r) :
    (classFor assign tests j).Pairwise (fun a b => ∀ k, reads a k → ¬ reads b k) := by
  apply List.Pairwise.imp_of_mem _ (List.filter_sublist.nodup nd)
  intro a b ha hb ne k ak bk
  obtain ⟨haTest, haClass⟩ := (mem_classFor assign tests j a).mp ha
  obtain ⟨hbTest, hbClass⟩ := (mem_classFor assign tests j b).mp hb
  exact proper a haTest b hbTest ne ⟨k, ak, bk⟩ (haClass.trans hbClass.symm)

end WeakTotalColoring.DependencyColoring
