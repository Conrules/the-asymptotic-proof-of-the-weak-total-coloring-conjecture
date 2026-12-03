import WeakTotalColoringMathlib.OptionRoundCoordinates
import WeakTotalColoringMathlib.OptionScopeGeometry

namespace WeakTotalColoring.OptionTable

open FiniteProbability GraphFinsets Nibble
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)
variable (J : Graph (Fin n))

def narrowingScope (t : NarrowingTest n q) : Finset (Fin ((A.coinCount+n)+(A.coinCount+n))) :=
  (((A.acceptanceRead J (A.testedAcceptances J t)).image A.proposalSite ∪
    (A.testedAcceptances J t).image A.acceptSite) ∪
    (A.testedHeads J t).image A.headSite) ∪
    (A.testedColors J t).image A.colorSite

theorem narrowingScope_near (t : NarrowingTest n q) (i : Fin ((A.coinCount+n)+(A.coinCount+n)))
    (mem : i ∈ A.narrowingScope J t) : (optionRelations G J).Within 5 t.root (A.coordinateVertex i) := by
  let R := optionRelations G J
  rcases Finset.mem_union.mp mem with left | colors
  · rcases Finset.mem_union.mp left with earlier | heads
    · rcases Finset.mem_union.mp earlier with props | accepts
      · obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp props
        rw [A.coordinateVertex_proposal]
        exact A.near_testedProposalSite J t x xm
      · obtain ⟨e,em,rfl⟩ := Finset.mem_image.mp accepts
        rw [A.coordinateVertex_accept]
        exact R.within_join (A.near_testedAcceptance J t e em) (R.within_self 2 (A.source e))
    · obtain ⟨y,ym,rfl⟩ := Finset.mem_image.mp heads
      rw [A.coordinateVertex_head]
      exact R.within_join (A.near_testedHeadSite J t y ym) (R.within_self 3 y)
  · obtain ⟨e,em,rfl⟩ := Finset.mem_image.mp colors
    rw [A.coordinateVertex_color]
    exact R.within_join (A.near_testedColorSite J t e em) (R.within_self 4 (A.source e))

theorem coordinate_statistic_agrees (t : NarrowingTest n q) (a b : A.RoundCoordinates)
    (agree : ∀ i ∈ A.narrowingScope J t, a i = b i) :
    A.statistic J (A.readNarrowingDraw a) t = A.statistic J (A.readNarrowingDraw b) t := by
  apply A.statistic_agrees J t
  · intro x mem
    have h : A.proposalSite x ∈ A.narrowingScope J t := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,mem,rfl⟩)))
    rw [A.read_proposal, A.read_proposal, agree _ h]
  · intro e mem
    have h : A.acceptSite e ∈ A.narrowingScope J t := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,mem,rfl⟩)))
    rw [A.read_acceptance, A.read_acceptance, agree _ h]
  · intro y mem
    have h : A.headSite y ∈ A.narrowingScope J t :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,mem,rfl⟩))
    rw [A.read_head, A.read_head, agree _ h]
  · intro e mem
    have h : A.colorSite e ∈ A.narrowingScope J t := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,mem,rfl⟩)
    rw [A.read_color, A.read_color, agree _ h]

def narrowingTestsAt (x : Fin n) : List (NarrowingTest n q) :=
  [.source x, .head x] ++ (List.finRange q).map (NarrowingTest.color x)

def allNarrowingTests (n q : Nat) : Finset (NarrowingTest n q) :=
  ((List.finRange n).flatMap narrowingTestsAt).toFinset

theorem narrowingTestsAt_length (x : Fin n) : (narrowingTestsAt (q := q) x).length = q+2 := by
  simp [narrowingTestsAt, Nat.add_comm]
  omega

theorem narrowingTest_mem_root (t : NarrowingTest n q) : t ∈ narrowingTestsAt t.root := by
  cases t <;> simp [narrowingTestsAt, NarrowingTest.root]

theorem narrowingTest_mem_all (t : NarrowingTest n q) : t ∈ allNarrowingTests n q := by
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t.root,List.mem_finRange _,narrowingTest_mem_root t⟩)

def narrowingDependencyCap (D q : Nat) : Nat := (2*D+1)^10*(q+2)

/-- The symmetric local lemma applies to the actual three statistic
families. Their dependency bound is polynomial in the two graph
degrees and the palette size. -/
theorem exists_avoiding_narrowing_stats
    (trials : ∀ i, FiniteProbability (A.roundDomain i))
    (bad : NarrowingTest n q → ℚ → Bool) (failure : ℚ) {D : Nat}
    (dG : ∀ x, G.degree x ≤ D) (dJ : ∀ x, J.degree x ≤ D)
    (small : 4*failure*((narrowingDependencyCap D q : ℚ)+1) ≤ 1)
    (tail : ∀ t, (independentTrials trials).mass
      (fun ω => bad t (A.statistic J (A.readNarrowingDraw ω) t)) ≤ failure) :
    ∃ ω : A.RoundCoordinates, ∀ t, bad t (A.statistic J (A.readNarrowingDraw ω) t) = false := by
  let S := (allNarrowingTests n q).toList
  let R := optionRelations G J
  let N := optionNeighborList G J
  let near := fun t s : NarrowingTest n q => decide (s.root ∈ ballList N 10 t.root)
  let badDraw := fun t ω => bad t (A.statistic J (A.readNarrowingDraw ω) t)
  have degree (t : NarrowingTest n q) (_ : t ∈ S) :
      (S.filter (near t)).length ≤ narrowingDependencyCap D q := by
    have contained : S.filter (near t) ⊆ (ballList N 10 t.root).flatMap (narrowingTestsAt (q := q)) := by
      intro s hm
      have close : s.root ∈ ballList N 10 t.root := of_decide_eq_true (List.mem_filter.mp hm).2
      exact List.mem_flatMap.mpr ⟨s.root, close, narrowingTest_mem_root s⟩
    calc
      _ ≤ ((ballList N 10 t.root).flatMap (narrowingTestsAt (q := q))).length :=
        List.Nodup.length_le_of_subset ((Finset.nodup_toList _).filter _) contained
      _ ≤ (ballList N 10 t.root).length*(q+2) :=
        Nibble.flatMap_length_le _ _ _ (fun x _ => (narrowingTestsAt_length (q := q) x).le)
      _ ≤ narrowingDependencyCap D q :=
        Nat.mul_le_mul_right (q+2) (ballList_length_le N (2*D+1)
          (fun x => optionNeighborList_length_le G J x dG dJ) 10 t.root)
  have sep (t : NarrowingTest n q) (_ : t ∈ S) (s : NarrowingTest n q) (_ : s ∈ S) (_ : s ≠ t)
      (nonadj : near t s = false) (i : Fin ((A.coinCount+n)+(A.coinCount+n)))
      (mt : i ∈ A.narrowingScope J t) : i ∉ A.narrowingScope J s := by
    intro ms
    have left := A.narrowingScope_near J t i mt
    have right := A.narrowingScope_near J s i ms
    have path : R.Within 10 t.root s.root := R.within_join left (R.within_symm right)
    have hit : s.root ∈ ballList N 10 t.root :=
      (mem_ballList_iff R N (optionNeighborList_iff G J) 10 _ _).mpr path
    exact Bool.false_ne_true (nonadj.symm.trans (decide_eq_true hit))
  obtain ⟨ω, ok⟩ := exists_avoiding_of_bounded_local_dependencies trials badDraw S near
    (fun t i => i ∈ A.narrowingScope J t) failure (narrowingDependencyCap D q)
    (Finset.nodup_toList _) small degree
    (fun t _ a b agree => congrArg (bad t) (A.coordinate_statistic_agrees J t a b agree))
    sep (fun t _ => tail t)
  exact ⟨ω, fun t => ok t (Finset.mem_toList.mpr (narrowingTest_mem_all t))⟩

end

end WeakTotalColoring.OptionTable

