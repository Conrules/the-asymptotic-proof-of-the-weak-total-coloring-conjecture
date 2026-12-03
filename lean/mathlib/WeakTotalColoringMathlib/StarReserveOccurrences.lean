import WeakTotalColoring.ReserveTargetTests
import WeakTotalColoringMathlib.StarMainOccurrences

namespace WeakTotalColoring.ReserveGeometry

universe u v

noncomputable section
open scoped Classical BigOperators
open StarTrialLayout StarCandidateSlots WeightedStars

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C} {missing : V → C}
    {n m : ℕ} (reserves : ReserveGeometry old missing n)

section Scopes

variable (index : V ≃ Fin m)
    (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)

theorem role_read_endpoints (o : reserves.options.Choice) (x : V)
    (h : role m (index x) ∈ PermissionMask.reads (reserves.legalityMask index o absent)) :
    reserves.center o.1 o.2 = x ∨ reserves.terminal o.1 o.2 = x := by
  rw [reserves.legalityMask_reads] at h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  rcases six_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (index.injective (role_injective m hj))
  · exact Or.inr (index.injective (role_injective m hj))
  · exact (role_ne_mark _ _ hj.symm).elim
  · exact (role_ne_mark _ _ hj.symm).elim
  · exact (role_ne_edge _ _ hj.symm).elim
  · exact (role_ne_edge _ _ hj.symm).elim

theorem mark_read_endpoints (o : reserves.options.Choice) (x : V)
    (h : mark m (index x) ∈ PermissionMask.reads (reserves.legalityMask index o absent)) :
    reserves.center o.1 o.2 = x ∨ reserves.terminal o.1 o.2 = x := by
  rw [reserves.legalityMask_reads] at h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  rcases six_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (role_ne_mark _ _ hj).elim
  · exact (role_ne_mark _ _ hj).elim
  · exact Or.inl (index.injective (mark_injective m hj))
  · exact Or.inr (index.injective (mark_injective m hj))
  · exact (mark_ne_edge _ _ hj.symm).elim
  · exact (mark_ne_edge _ _ hj.symm).elim

theorem edge_read_endpoints (o : reserves.options.Choice) (e : Fin (m * m))
    (h : edge m e ∈ PermissionMask.reads (reserves.legalityMask index o absent)) :
    edgePair (index (reserves.center o.1 o.2)) (index (reserves.target o.1)) = e ∨
    edgePair (index (reserves.center o.1 o.2)) (index (reserves.terminal o.1 o.2)) = e := by
  rw [reserves.legalityMask_reads] at h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  rcases six_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (role_ne_edge _ _ hj).elim
  · exact (role_ne_edge _ _ hj).elim
  · exact (mark_ne_edge _ _ hj).elim
  · exact (mark_ne_edge _ _ hj).elim
  · exact Or.inl (edge_injective m hj)
  · exact Or.inr (edge_injective m hj)

def optionsReading (k : Fin (size m)) : Finset reserves.options.Choice :=
  Finset.univ.filter (fun o => k ∈ PermissionMask.reads (reserves.legalityMask index o absent))

end Scopes

def atCenter (x : V) : Finset reserves.options.Choice :=
  Finset.univ.filter (fun o => reserves.center o.1 o.2 = x)

def atTerminal (x : V) : Finset reserves.options.Choice :=
  Finset.univ.filter (fun o => reserves.terminal o.1 o.2 = x)

def targetEdge (v x : V) : Finset reserves.options.Choice :=
  Finset.univ.filter (fun o => reserves.center o.1 o.2 = v ∧ reserves.target o.1 = x)

def shiftedEdge (v y : V) : Finset reserves.options.Choice :=
  Finset.univ.filter (fun o => reserves.center o.1 o.2 = v ∧ reserves.terminal o.1 o.2 = y)

variable (index : V ≃ Fin m)
  (absent : ∀ a b (h : G.Adj a b), old.color a b h ≠ missing a)

theorem row_reading_le (t : Fin n) (k : Fin (size m)) :
    ((reserves.optionsReading index absent k).filter (fun o => o.1 = t)).card ≤ 2 := by
  have hFiber (test : reserves.options.Choice → Prop) (inj : ∀ (o p : reserves.options.Choice),
      o.1 = t → p.1 = t → test o → test p → o = p) :
      ((Finset.univ : Finset reserves.options.Choice).filter (fun o => o.1 = t ∧ test o)).card ≤ 1 := by
    classical
    rw [Finset.card_le_one]
    intro o ho p hp
    obtain ⟨_, ht, hd⟩ := Finset.mem_filter.mp ho
    obtain ⟨_, ht', hd'⟩ := Finset.mem_filter.mp hp
    exact inj o p ht ht' hd hd'
  have hCenter (x : V) : ∀ (o p : reserves.options.Choice), o.1 = t → p.1 = t →
      reserves.center o.1 o.2 = x → reserves.center p.1 p.2 = x → o = p := by
    rintro ⟨u, i⟩ ⟨v, j⟩ hu hv
    change u = t at hu
    change v = t at hv
    subst u v
    intro hI hJ
    have he : i = j := reserves.center_injective (hI.trans hJ.symm)
    subst j
    rfl
  have hTerminal (x : V) : ∀ (o p : reserves.options.Choice), o.1 = t → p.1 = t →
      reserves.terminal o.1 o.2 = x → reserves.terminal p.1 p.2 = x → o = p := by
    rintro ⟨u, i⟩ ⟨v, j⟩ hu hv
    change u = t at hu
    change v = t at hv
    subst u v
    intro hI hJ
    have he : i = j := reserves.terminal_injective (hI.trans hJ.symm)
    subst j
    rfl
  have hBound (k : Fin (size m)) (P Q : reserves.options.Choice → Prop)
      (hP : ∀ (o p : reserves.options.Choice), o.1 = t → p.1 = t → P o → P p → o = p)
      (hQ : ∀ (o p : reserves.options.Choice), o.1 = t → p.1 = t → Q o → Q p → o = p)
      (scope : ∀ (o : reserves.options.Choice), k ∈ PermissionMask.reads (reserves.legalityMask index o absent) → P o ∨ Q o) :
      ((reserves.optionsReading index absent k).filter (fun o => o.1 = t)).card ≤ 2 := by
    let A := (Finset.univ : Finset reserves.options.Choice).filter (fun o => o.1 = t ∧ P o)
    let B := (Finset.univ : Finset reserves.options.Choice).filter (fun o => o.1 = t ∧ Q o)
    have hCover : (reserves.optionsReading index absent k).filter (fun o => o.1 = t) ⊆ A ∪ B := by
      intro o ho
      obtain ⟨hO, ht⟩ := Finset.mem_filter.mp ho
      rcases scope o (Finset.mem_filter.mp hO).2 with left | right
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, left⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, right⟩)
    exact ((Finset.card_le_card hCover).trans (Finset.card_union_le A B)).trans
      (Nat.add_le_add (hFiber P hP) (hFiber Q hQ))
  refine Fin.addCases (fun c => ?_) (fun e => Fin.addCases (fun c => ?_) (fun j => ?_) e) k
  · change ((reserves.optionsReading index absent (role m c)).filter (fun o => o.1 = t)).card ≤ 2
    rw [← index.apply_symm_apply c]
    exact hBound _ _ _ (hCenter _) (hTerminal _) (fun o => reserves.role_read_endpoints index absent o _)
  · change ((reserves.optionsReading index absent (mark m c)).filter (fun o => o.1 = t)).card ≤ 2
    rw [← index.apply_symm_apply c]
    exact hBound _ _ _ (hCenter _) (hTerminal _) (fun o => reserves.mark_read_endpoints index absent o _)
  · by_cases hUse : ∃ x y : V, edgePair (index x) (index y) = j
    · obtain ⟨x, y, hPair⟩ := hUse
      change ((reserves.optionsReading index absent (edge m j)).filter (fun o => o.1 = t)).card ≤ 2
      apply hBound _ _ _ (hCenter x) (hCenter y)
      intro o h
      rcases reserves.edge_read_endpoints index absent o j h with h | h
      all_goals
        exact (edgePair_eq_of_same (h.trans hPair.symm)).imp
          (fun he => index.injective he.1) (fun he => index.injective he.1)
    · have hEmpty : reserves.optionsReading index absent (edge m j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro o ho
        rcases reserves.edge_read_endpoints index absent o j (Finset.mem_filter.mp ho).2 with h | h
        · exact hUse ⟨reserves.center o.1 o.2, reserves.target o.1, h⟩
        · exact hUse ⟨reserves.center o.1 o.2, reserves.terminal o.1 o.2, h⟩
      change ((reserves.optionsReading index absent (edge m j)).filter (fun o => o.1 = t)).card ≤ 2
      simp [hEmpty]

theorem count_le_degree (t : Fin n) : reserves.count t ≤ G.degree (reserves.target t) := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (reserves.count t))))
    (t := neighbors G (reserves.target t)) (reserves.center t)
    (fun i _ => (mem_neighbors G _ _).mpr (G.adj_symm (reserves.target_adj t i)))
    (fun _ _ _ _ eq => reserves.center_injective eq)
  rwa [Finset.card_univ, Fintype.card_fin, neighbors_card] at h

theorem targetEdge_le_one (target_inj : Function.Injective reserves.target) (v x : V) :
    (reserves.targetEdge v x).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  rintro ⟨s, i⟩ hi ⟨t, j⟩ hj
  obtain ⟨_, hI, hS⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hJ, hT⟩ := Finset.mem_filter.mp hj
  change reserves.target s = x at hS
  change reserves.target t = x at hT
  have ht := target_inj (hS.trans hT.symm)
  subst t
  have he : i = j := reserves.center_injective (hI.trans hJ.symm)
  subst j
  rfl

theorem atCenter_card_le (target_inj : Function.Injective reserves.target) (v : V) :
    (reserves.atCenter v).card ≤ G.degree v := by
  rw [← neighbors_card]
  refine Finset.card_le_card_of_injOn (fun o => reserves.target o.1) ?_ ?_
  · intro o ho
    have h : reserves.center o.1 o.2 = v := (Finset.mem_filter.mp ho).2
    apply (mem_neighbors G _ _).mpr
    exact h ▸ reserves.target_adj o.1 o.2
  · intro o ho p hp ht
    have hc : reserves.center o.1 o.2 = v := (Finset.mem_filter.mp ho).2
    have hc' : reserves.center p.1 p.2 = v := (Finset.mem_filter.mp hp).2
    have b := (Finset.card_le_one.mp (reserves.targetEdge_le_one target_inj v (reserves.target o.1)))
    apply b
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', ht.symm⟩

variable (L₁ : ℕ)
variable (smallMissing : ∀ o : reserves.options.Choice,
  (ReserveTargetTests.missingRow (G := G) missing (reserves.center o.1 o.2) (missing (reserves.target o.1))).length ≤ L₁)
include smallMissing

theorem shiftedEdge_card_le (target_inj : Function.Injective reserves.target) (v y : V) :
    (reserves.shiftedEdge v y).card ≤ L₁ := by
  classical
  let S := reserves.shiftedEdge v y
  have hShift (o : reserves.options.Choice) (ho : o ∈ S) :
      reserves.center o.1 o.2 = v ∧ reserves.terminal o.1 o.2 = y := (Finset.mem_filter.mp ho).2
  have hOptionColor (hvy : G.Adj v y) (o : reserves.options.Choice) (ho : o ∈ S) :
      missing (reserves.target o.1) = old.color v y hvy := by
    have hSame {u w a b : V} (hu : u = a) (hw : w = b) (huw : G.Adj u w) (hab : G.Adj a b) :
        old.color u w huw = old.color a b hab := by
      subst a b
      rfl
    exact (reserves.shifted o.1 o.2).symm.trans
      (hSame (hShift o ho).1 (hShift o ho).2 (reserves.terminal_adj o.1 o.2) hvy)
  by_cases hempty : S = ∅
  · simp [S] at hempty ⊢
    simp [hempty]
  · obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have ha : G.Adj v y := (hShift o ho).1 ▸ (hShift o ho).2 ▸ reserves.terminal_adj o.1 o.2
    let row := ReserveTargetTests.missingRow (G := G) missing v (old.color v y ha)
    have hSubset : S.card ≤ row.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => reserves.target p.1) ?_ ?_
      · intro p hp
        apply List.mem_toFinset.mpr
        apply (ReserveTargetTests.mem_missingRow missing _ _ _).mpr
        exact ⟨(hShift p hp).1 ▸ reserves.target_adj p.1 p.2, hOptionColor ha p hp⟩
      · intro p hp q hq ht
        apply (Finset.card_le_one.mp (reserves.targetEdge_le_one target_inj v (reserves.target p.1)))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hShift p hp).1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hShift q hq).1, ht.symm⟩
    have hBound : row.length ≤ L₁ := by
      have h := smallMissing o
      rw [(hShift o ho).1, hOptionColor ha o ho] at h
      exact h
    exact hSubset.trans ((List.toFinset_card_le _).trans hBound)

theorem atTerminal_card_le (target_inj : Function.Injective reserves.target) (y : V) :
    (reserves.atTerminal y).card ≤ G.degree y * L₁ := by
  let A := (neighbors G y).biUnion (fun v => reserves.shiftedEdge v y)
  have hCover : reserves.atTerminal y ⊆ A := by
    intro o ho
    have ht : reserves.terminal o.1 o.2 = y := (Finset.mem_filter.mp ho).2
    have hadj : G.Adj y (reserves.center o.1 o.2) := ht ▸ G.adj_symm (reserves.terminal_adj o.1 o.2)
    exact Finset.mem_biUnion.mpr ⟨reserves.center o.1 o.2, (mem_neighbors G _ _).mpr hadj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ht⟩⟩
  calc
    _ ≤ A.card := Finset.card_le_card hCover
    _ ≤ ∑ v ∈ neighbors G y, (reserves.shiftedEdge v y).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ neighbors G y, L₁ := Finset.sum_le_sum (fun v _ => reserves.shiftedEdge_card_le L₁ smallMissing target_inj v y)
    _ = _ := by simp [Finset.sum_const, neighbors_card]

theorem optionsReading_edge_le (target_inj : Function.Injective reserves.target) (e : Fin (m * m)) :
    (reserves.optionsReading index absent (edge m e)).card ≤ 2 * (L₁ + 1) := by
  by_cases hUse : ∃ x y : V, edgePair (index x) (index y) = e
  · obtain ⟨x, y, hPair⟩ := hUse
    let A := reserves.targetEdge x y ∪ reserves.shiftedEdge x y
    let B := reserves.targetEdge y x ∪ reserves.shiftedEdge y x
    have hSub : reserves.optionsReading index absent (edge m e) ⊆ A ∪ B := by
      intro o ho
      rcases reserves.edge_read_endpoints index absent o e (Finset.mem_filter.mp ho).2 with h | h
      · rcases edgePair_eq_of_same (h.trans hPair.symm) with h | h
        · exact Finset.mem_union_left B (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, index.injective h.1, index.injective h.2⟩))
        · exact Finset.mem_union_right A (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, index.injective h.1, index.injective h.2⟩))
      · rcases edgePair_eq_of_same (h.trans hPair.symm) with h | h
        · exact Finset.mem_union_left B (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, index.injective h.1, index.injective h.2⟩))
        · exact Finset.mem_union_right A (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, index.injective h.1, index.injective h.2⟩))
    have hA : A.card ≤ 1 + L₁ := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (reserves.targetEdge_le_one target_inj x y)
        (reserves.shiftedEdge_card_le L₁ smallMissing target_inj x y))
    have hB : B.card ≤ 1 + L₁ := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (reserves.targetEdge_le_one target_inj y x)
        (reserves.shiftedEdge_card_le L₁ smallMissing target_inj y x))
    have h := ((Finset.card_le_card hSub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hA hB)
    omega
  · have hEmpty : reserves.optionsReading index absent (edge m e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro o ho
      rcases reserves.edge_read_endpoints index absent o e (Finset.mem_filter.mp ho).2 with h | h
      · exact hUse ⟨reserves.center o.1 o.2, reserves.target o.1, h⟩
      · exact hUse ⟨reserves.center o.1 o.2, reserves.terminal o.1 o.2, h⟩
    simp [hEmpty]

/-- The global reserve-coordinate count follows from the center count,
the matching of each missing color, and the eligibility cap on its targets. -/
theorem optionsReading_card_le (target_inj : Function.Injective reserves.target)
    (D : ℕ) (positive : 1 ≤ D) (hDegree : ∀ x, G.degree x ≤ D) (k : Fin (size m)) :
    (reserves.optionsReading index absent k).card ≤ 2 * (L₁ + 1) * D := by
  have hVertex (k : Fin (size m)) (x : V) (scope : ∀ o : reserves.options.Choice,
      k ∈ PermissionMask.reads (reserves.legalityMask index o absent) →
        reserves.center o.1 o.2 = x ∨ reserves.terminal o.1 o.2 = x) :
      (reserves.optionsReading index absent k).card ≤ 2 * (L₁ + 1) * D := by
    have hSub : reserves.optionsReading index absent k ⊆ reserves.atCenter x ∪ reserves.atTerminal x := by
      intro o ho
      rcases scope o (Finset.mem_filter.mp ho).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hCenter := (reserves.atCenter_card_le target_inj x).trans (hDegree x)
    have hTerm := (reserves.atTerminal_card_le L₁ smallMissing target_inj x).trans (Nat.mul_le_mul_right _ (hDegree x))
    calc
      _ ≤ (reserves.atCenter x ∪ reserves.atTerminal x).card := Finset.card_le_card hSub
      _ ≤ (reserves.atCenter x).card + (reserves.atTerminal x).card := Finset.card_union_le _ _
      _ ≤ D + D * L₁ := Nat.add_le_add hCenter hTerm
      _ = (L₁ + 1) * D := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  refine Fin.addCases (fun c => ?_) (fun e => Fin.addCases (fun c => ?_) (fun j => ?_) e) k
  · change (reserves.optionsReading index absent (role m c)).card ≤ _
    rw [← index.apply_symm_apply c]
    exact hVertex _ _ (fun o => reserves.role_read_endpoints index absent o _)
  · change (reserves.optionsReading index absent (mark m c)).card ≤ _
    rw [← index.apply_symm_apply c]
    exact hVertex _ _ (fun o => reserves.mark_read_endpoints index absent o _)
  · exact (reserves.optionsReading_edge_le index absent L₁ smallMissing target_inj j).trans
      (Nat.le_mul_of_pos_right _ positive)

end
end WeakTotalColoring.ReserveGeometry
