import WeakTotalColoringMathlib.VirtualQuietJoint
import WeakTotalColoringMathlib.PairedCoordinateCovariance

namespace WeakTotalColoring.VirtualColoring

open GraphFinsets RealFiniteProbability
open scoped Classical BigOperators
noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)

abbrev MarkedCell (n : Nat) := Fin n×Fin n

def quietCells (v : Fin n) (c : Fin (D+1)) : Finset (MarkedCell n) :=
  Finset.univ.filter (fun q => G.Adj v q.1 ∧ old.HeadCell q.1 c q.2)

theorem mem_quietCells (v : Fin n) (c : Fin (D+1)) (q : MarkedCell n) :
    q∈quietCells old v c ↔ G.Adj v q.1 ∧ old.HeadCell q.1 c q.2 := by simp [quietCells]

theorem quietCells_source_injective (v : Fin n) (c : Fin (D+1)) :
    (quietCells old v c : Set (MarkedCell n)).InjOn Prod.fst := by
  intro a pa b pb eq
  exact Prod.ext eq (old.headCell_unique_head
    (eq ▸ (mem_quietCells old v c a).mp pa |>.2) ((mem_quietCells old v c b).mp pb).2)

theorem quietCells_head_injective (v : Fin n) (c : Fin (D+1)) :
    (quietCells old v c : Set (MarkedCell n)).InjOn Prod.snd := by
  intro a pa b pb eq
  have aa := (mem_quietCells old v c a).mp pa
  have bb := (mem_quietCells old v c b).mp pb
  exact Prod.ext (old.headCell_unique_row (eq ▸ aa.2) bb.2) eq

theorem quietCells_card_le_degree (v : Fin n) (c : Fin (D+1)) :
    (quietCells old v c).card≤G.degree v := by
  rw [← neighbors_card]
  exact Finset.card_le_card_of_injOn Prod.fst
    (fun a ha => (mem_neighbors _ _ _).mpr ((mem_quietCells old v c a).mp ha).1)
    (quietCells_source_injective old v c)

abbrev QuietPairedDraw (G : Graph (Fin n)) (bits : Fin n → Bool) (M : Nat) :=
  PairedProfiles (RawDraw G bits M)

def pairHits {A : Type*} (event : A → Prop) (a : A×A) : Prop := event a.1 ∨ event a.2

theorem pairHits_of_component {A : Type*} {event : A → Prop} {p : A×A} {a : A}
    (source : a=p.1 ∨ a=p.2) (hit : event a) : pairHits event p := by
  rcases source with rfl | rfl
  · exact .inl hit
  · exact .inr hit

def quietMark (q : MarkedCell n) (c : Fin (D+1)) (a : QuietPairedDraw G bits M) : Prop :=
  pairHits (fun raw => drawnColor old bits q.1 raw=c) (a q.1)

def quietRequest (q : MarkedCell n) (c : Fin (D+1)) (i : Fin n) (raw : RawDraw G bits M i) : Prop :=
  (G.Adj q.1 i ∧ drawnColor old bits i raw=c) ∨ (G.Adj q.2 i ∧ drawnHead bits i raw=q.2)

def quietTouch (q : MarkedCell n) (c : Fin (D+1)) (i : Fin n) (a : QuietPairedDraw G bits M) : Prop :=
  quietMark old bits q c a ∧ (i=q.1 ∨ pairHits (quietRequest old bits q c i) (a i))

def quietInfluenced (v : Fin n) (c : Fin (D+1)) (i : Fin n) (a : QuietPairedDraw G bits M) : Prop :=
  ∃ q ∈ quietCells old v c, quietTouch old bits q c i a

theorem raw_quietRequest_of_interferes (c : Fin (D+1)) (q : MarkedCell n)
    (raw : Profiles (RawDraw G bits M)) (x : Fin n)
    (ownColor : drawnColor old bits q.1 (raw q.1)=c) (ownHead : drawnHead bits q.1 (raw q.1)=q.2)
    (conflict : (proposalsOf old bits raw).Interferes q.1 x) :
    quietRequest old bits q c x (raw x) := by
  rcases conflict with ⟨edge,eq⟩ | ⟨_,eq⟩
  · exact .inl ⟨edge,eq.symm.trans ownColor⟩
  · have hx : drawnHead bits x (raw x)=q.2 := eq.symm.trans ownHead
    have edge := ((mem_crossingHeads bits x _).mp (drawnHead_mem bits x (raw x))).1
    exact .inr ⟨G.adj_symm (hx ▸ edge),hx⟩

theorem quiet_preserved_if_no_touch (v : Fin n) (c : Fin (D+1)) (i : Fin n)
    (pairs : QuietPairedDraw G bits M) (a b : Profiles (RawDraw G bits M))
    (left : ∀ j, a j=(pairs j).1 ∨ a j=(pairs j).2)
    (right : ∀ j, b j=(pairs j).1 ∨ b j=(pairs j).2)
    (agree : ∀ j, j≠i → a j=b j)
    (uncertain : ¬quietInfluenced old bits v c i pairs) :
    neighborColorQuiet old bits v c a ↔ neighborColorQuiet old bits v c b := by
  have pass (p q : Profiles (RawDraw G bits M))
      (pLeft : ∀ j, p j=(pairs j).1 ∨ p j=(pairs j).2)
      (qRight : ∀ j, q j=(pairs j).1 ∨ q j=(pairs j).2)
      (holds : ∀ j, j≠i → p j=q j) :
      neighborColorQuiet old bits v c p → neighborColorQuiet old bits v c q := by
    intro quiet x neighbor kept label
    let cell : MarkedCell n := (x,drawnHead bits x (q x))
    have qIn : cell∈quietCells old v c :=
      (mem_quietCells old v c cell).mpr ⟨neighbor,label ▸ drawnCell old bits x (q x)⟩
    have mark : quietMark old bits cell c pairs := pairHits_of_component (qRight x) label
    have ne : x≠i := fun h => uncertain ⟨cell,qIn,mark,.inl h.symm⟩
    have same := holds x ne
    have pLabel : drawnColor old bits x (p x)=c := by rw [same]; exact label
    have pHead : drawnHead bits x (p x)=cell.2 := by rw [same]
    have live : retainedAt old bits p x := by
      intro j conflict preceding
      have jNe : j≠i := by
        intro eq
        subst j
        have query := raw_quietRequest_of_interferes old bits c cell p i pLabel pHead conflict
        exact uncertain ⟨cell,qIn,mark,.inr (pairHits_of_component (pLeft i) query)⟩
      have jsame := holds j jNe
      exact kept j (by simpa only [Proposals.Interferes,proposalsOf,same,jsame] using conflict)
        (by simpa only [same,jsame] using preceding)
    exact quiet x neighbor live pLabel
  exact ⟨pass a b left right agree,pass b a right left (fun j neq => (agree j neq).symm)⟩

theorem pairView_is_component (s : Finset (Fin n)) (a : QuietPairedDraw G bits M) (j : Fin n) :
    pairView s a j=(a j).1 ∨ pairView s a j=(a j).2 := by
  unfold pairView
  split <;> simp

theorem pairSwapView_is_component (s : Finset (Fin n)) (a : QuietPairedDraw G bits M) (i j : Fin n) :
    pairView s (pairSwap i a) j=(a j).1 ∨ pairView s (pairSwap i a) j=(a j).2 := by
  by_cases h : j=i
  · subst j
    by_cases present : i∈s <;> simp [pairView,pairSwap,present]
  · by_cases present : j∈s <;> simp [pairView,pairSwap,h,present]

theorem quiet_first_pair_influence (v : Fin n) (c : Fin (D+1)) (i : Fin n) (a : QuietPairedDraw G bits M)
    (change : ¬(neighborColorQuiet old bits v c (pairView Finset.univ a) ↔
      neighborColorQuiet old bits v c (pairView Finset.univ (pairSwap i a)))) :
    quietInfluenced old bits v c i a := by
  by_contra failed
  exact change (quiet_preserved_if_no_touch old bits v c i a _ _
    (pairView_is_component bits Finset.univ a) (pairSwapView_is_component bits Finset.univ a i)
    (fun j jne => by simp [pairView,pairSwap,jne]) failed)

theorem quiet_second_pair_influence (v : Fin n) (c : Fin (D+1)) (i : Fin n) (a : QuietPairedDraw G bits M)
    (s : Finset (Fin n))
    (change : ¬(neighborColorQuiet old bits v c (pairView (insert i s) a) ↔
      neighborColorQuiet old bits v c (pairView s a))) :
    quietInfluenced old bits v c i a := by
  by_contra failed
  exact change (quiet_preserved_if_no_touch old bits v c i a _ _
    (pairView_is_component bits _ a) (pairView_is_component bits s a)
    (fun j jne => by simp [pairView,jne]) failed)

end
end WeakTotalColoring.VirtualColoring
