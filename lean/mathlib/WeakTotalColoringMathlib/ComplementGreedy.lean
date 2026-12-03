import WeakTotalColoringMathlib.ComplementGoodRows

namespace WeakTotalColoring.DenseAssignments.ComplementMatching

open scoped Classical
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {T : Finset V}

/-- Greedily match all high vertices to low nonneighbors, using a
fresh low endpoint at each step. -/
theorem exists_high_pairing (high : Finset V) (inside : high ⊆ T)
    (pool : ∀ x ∈ high, 2*high.card < (missingNeighbors G T x \ high).card) :
    ∃ pairs, Valid G T pairs ∧ pairs.card = high.card ∧ high ⊆ used pairs ∧
      ∀ e ∈ pairs, e.1 ∈ high ∧ e.2 ∉ high := by
  have step : ∀ assigned ⊆ high, ∃ pairs, Valid G T pairs ∧ pairs.card = assigned.card ∧
      assigned ⊆ used pairs ∧ ∀ e ∈ pairs, e.1 ∈ assigned ∧ e.2 ∉ high := by
    intro assigned
    induction assigned using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅,⟨by simp,by simp [DisjointEnds]⟩,rfl,by simp,by simp⟩
    | @insert x rest outside ih =>
      intro sub
      have xHigh : x ∈ high := sub (Finset.mem_insert_self _ _)
      have restHigh : rest ⊆ high := fun y hy => sub (Finset.mem_insert_of_mem hy)
      obtain ⟨pairs,valid,count,covers,sides⟩ := ih restHigh
      have xFree : x ∉ used pairs := by
        intro hx
        obtain ⟨e,he,one | other⟩ := (mem_used _ _).mp hx
        · exact outside (one.symm ▸ (sides e he).1)
        · exact (sides e he).2 (other ▸ xHigh)
      let available := missingNeighbors G T x \ high
      have remaining : ¬ available ⊆ used pairs := by
        intro consumed
        have few := Finset.card_le_card consumed
        rw [used_card valid,count] at few
        have maxRest := Finset.card_le_card restHigh
        have lower := pool x xHigh
        change 2*high.card < available.card at lower
        omega
      obtain ⟨y,hy,yFree⟩ := Finset.not_subset.mp remaining
      obtain ⟨yNonedge,yLow⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨yErase,nonedge⟩ := Finset.mem_filter.mp yNonedge
      obtain ⟨different,yIn⟩ := Finset.mem_erase.mp yErase
      have valid' := valid.extend x y (inside xHigh) yIn different.symm nonedge xFree yFree
      have fresh : (x,y) ∉ pairs := fun he => xFree ((mem_used _ _).mpr ⟨(x,y),he,.inl rfl⟩)
      refine ⟨insert (x,y) pairs,valid',?_,?_,?_⟩
      · rw [Finset.card_insert_of_notMem fresh,Finset.card_insert_of_notMem outside,count]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | old
        · exact (mem_used _ _).mpr ⟨(z,y),Finset.mem_insert_self _ _,.inl rfl⟩
        · obtain ⟨e,he,whereAt⟩ := (mem_used _ _).mp (covers old)
          exact (mem_used _ _).mpr ⟨e,Finset.mem_insert_of_mem he,whereAt⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | old
        · exact ⟨Finset.mem_insert_self _ _,yLow⟩
        · exact ⟨Finset.mem_insert_of_mem (sides e old).1,(sides e old).2⟩
  exact step high (fun _ h => h)

theorem union_valid {first other : Finset (V×V)} (one : Valid G T first) (two : Valid G T other)
    (disjoint : Disjoint (used first) (used other)) : Valid G T (first ∪ other) where
  inside e h := (Finset.mem_union.mp h).elim (one.inside e) (two.inside e)
  disjoint := by
    intro e he f hf v hv hv'
    rcases Finset.mem_union.mp he with h1 | h2 <;> rcases Finset.mem_union.mp hf with k1 | k2
    · exact one.disjoint e h1 f k1 v hv hv'
    · exact False.elim (Finset.disjoint_left.mp disjoint
        ((mem_used _ _).mpr ⟨e,h1,hv⟩) ((mem_used _ _).mpr ⟨f,k2,hv'⟩))
    · exact False.elim (Finset.disjoint_left.mp disjoint
        ((mem_used _ _).mpr ⟨f,k1,hv'⟩) ((mem_used _ _).mpr ⟨e,h2,hv⟩))
    · exact two.disjoint e h2 f k2 v hv hv'

theorem used_union (first other : Finset (V×V)) : used (first ∪ other) = used first ∪ used other := by
  ext x
  simp [mem_used,Finset.mem_union,or_and_right,exists_or]

private theorem pairs_meeting_card_le {pairs : Finset (V×V)} (valid : Valid G T pairs)
    (occupied : Finset V) :
    (pairs.filter (fun e => e.1 ∈ occupied ∨ e.2 ∈ occupied)).card ≤ occupied.card := by
  let meeting := pairs.filter (fun e => e.1 ∈ occupied ∨ e.2 ∈ occupied)
  let endIn (e : V×V) := if e.1 ∈ occupied then e.1 else e.2
  have imageInside (e : V×V) (he : e ∈ meeting) : endIn e ∈ occupied := by
    have hit := (Finset.mem_filter.mp he).2
    by_cases first : e.1 ∈ occupied
    · simp [endIn,first]
    · simpa [endIn,first] using hit.resolve_left first
  have isEnd (e : V×V) : IsEnd e (endIn e) := by
    by_cases first : e.1 ∈ occupied <;> simp [endIn,first,IsEnd]
  have injective : Set.InjOn endIn (↑meeting : Set (V×V)) := by
    intro e he f hf same
    exact valid.disjoint e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
      (endIn e) (isEnd e) (same.symm ▸ isEnd f)
  change meeting.card ≤ occupied.card
  rw [← Finset.card_image_of_injOn injective]
  apply Finset.card_le_card
  exact Finset.image_subset_iff.mpr imageInside

/-- Start with the high-to-low pairs, then extend using a given large
matching. At most one unit of the target is lost per high vertex. -/
theorem exists_capped_pairing (high : Finset V) (inside : high ⊆ T)
    (pool : ∀ x ∈ high, 2*high.card < (missingNeighbors G T x \ high).card)
    (original : Finset (V×V)) (valid : Valid G T original) (target : Nat)
    (enough : target ≤ original.card) (fewHigh : high.card ≤ target) :
    ∃ pairs, Valid G T pairs ∧ high ⊆ used pairs ∧
      (∀ e ∈ pairs, e.1 ∉ high ∨ e.2 ∉ high) ∧
      target ≤ pairs.card+high.card ∧ pairs.card ≤ target := by
  obtain ⟨initial,initialValid,initialSize,covered,sides⟩ := exists_high_pairing high inside pool
  let meeting := original.filter (fun e => e.1 ∈ used initial ∨ e.2 ∈ used initial)
  let separate := original \ meeting
  have included : meeting ⊆ original := Finset.filter_subset _ _
  have hitsBound : meeting.card ≤ 2*high.card := by
    have size := pairs_meeting_card_le valid (used initial)
    rw [used_card initialValid,initialSize] at size
    exact size
  have partition : separate.card+meeting.card = original.card := Finset.card_sdiff_add_card_eq_card included
  let count := min (target-high.card) separate.card
  obtain ⟨extra,extraIncluded,extraSize⟩ := Finset.exists_subset_card_eq (min_le_right (target-high.card) separate.card)
  change extra.card = count at extraSize
  have apart : Disjoint (used initial) (used extra) := by
    apply Finset.disjoint_left.mpr
    intro x hx hExtra
    obtain ⟨e,he,whereAt⟩ := (mem_used _ _).mp hExtra
    obtain ⟨hOriginal,notMeeting⟩ := Finset.mem_sdiff.mp (extraIncluded he)
    apply notMeeting
    apply Finset.mem_filter.mpr
    refine ⟨hOriginal, ?_⟩
    exact whereAt.elim (fun here => .inl (here ▸ hx)) (fun here => .inr (here ▸ hx))
  have pairsApart : Disjoint initial extra := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp apart ((mem_used _ _).mpr ⟨e,he,.inl rfl⟩)
      ((mem_used _ _).mpr ⟨e,he',.inl rfl⟩)
  have legal := union_valid initialValid
    (valid.restrict (fun e he => (Finset.mem_sdiff.mp (extraIncluded he)).1)) apart
  have total : (initial ∪ extra).card = high.card+count := by
    rw [Finset.card_union_of_disjoint pairsApart, initialSize, extraSize]
  have totalBound : target ≤ (initial ∪ extra).card+high.card ∧ (initial ∪ extra).card ≤ target := by
    rw [total]
    dsimp only [count]
    omega
  refine ⟨initial ∪ extra,legal,?_,?_,totalBound⟩
  · rw [used_union]
    exact fun _ hx => Finset.mem_union_left _ (covered hx)
  · intro e he
    rcases Finset.mem_union.mp he with old | new
    · exact .inr (sides e old).2
    · exact .inl (fun h => Finset.disjoint_left.mp apart (covered h)
        ((mem_used _ _).mpr ⟨e,new,.inl rfl⟩))

end
end WeakTotalColoring.DenseAssignments.ComplementMatching
