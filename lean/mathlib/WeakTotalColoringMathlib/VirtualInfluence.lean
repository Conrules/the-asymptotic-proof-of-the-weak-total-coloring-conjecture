import WeakTotalColoringMathlib.VirtualExposureCore

namespace WeakTotalColoring.VirtualColoring

open AdaptiveExposure FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
variable (bits : Fin n → Bool) {domain : Fin n → Type u}
variable (raw : (i : Fin n) → domain i → RawDraw G bits M i)

abbrev ProposalKey (n D : Nat) := Fin (D+1) ⊕ Fin n

def proposalKeys (a : Outcome domain) (x : Fin n) : Finset (ProposalKey n D) :=
  {Sum.inl (drawnColor old bits x (raw x (a x))),Sum.inr (drawnHead bits x (raw x (a x)))}

theorem proposalKeys_card (a : Outcome domain) (x : Fin n) :
    (proposalKeys old bits raw a x).card ≤ 2 := by
  simp [proposalKeys]

def changedCoordinates (a b : Outcome domain) : Finset (Fin n) :=
  Finset.univ.filter fun x => a x ≠ b x

theorem mem_changedCoordinates (a b : Outcome domain) (x : Fin n) :
    x ∈ changedCoordinates a b ↔ a x ≠ b x := by
  simp [changedCoordinates]

def keyCandidates (sites : Finset (Fin n)) (a : Outcome domain) (k : ProposalKey n D) : Finset (Fin n) :=
  sites.filter fun x => k ∈ proposalKeys old bits raw a x

def readCandidatesFrom (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain) (y : Fin n) :
    Finset (Fin n) :=
  (proposalKeys old bits raw a y ∪ proposalKeys old bits raw b y).biUnion fun k =>
    keyCandidates old bits raw sitesA a k ∪ keyCandidates old bits raw sitesB b k

/-- Every changed retention record is either at a changed source or
uses a color or head that a changed coordinate could have blocked. -/
def affectedCandidates (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain) : Finset (Fin n) :=
  ((sitesA ∪ sitesB) ∩ changedCoordinates a b) ∪
    (changedCoordinates a b).biUnion (readCandidatesFrom old bits raw sitesA sitesB a b)

theorem affectedCandidates_card_le (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain) (K : Nat)
    (capA : ∀ k, (keyCandidates old bits raw sitesA a k).card ≤ K)
    (capB : ∀ k, (keyCandidates old bits raw sitesB b k).card ≤ K) :
    (affectedCandidates old bits raw sitesA sitesB a b).card ≤ (1+8*K)*(changedCoordinates a b).card := by
  let edits := changedCoordinates a b
  have one (y : Fin n) : (readCandidatesFrom old bits raw sitesA sitesB a b y).card ≤ 8*K := by
    apply (Finset.card_biUnion_le_card_mul _ _ (2*K) (fun k _ => ?_)).trans
    · have card := Finset.card_union_le (proposalKeys old bits raw a y) (proposalKeys old bits raw b y)
      have count : (proposalKeys old bits raw a y ∪ proposalKeys old bits raw b y).card ≤ 4 :=
        card.trans (by have ha := proposalKeys_card old bits raw a y; have hb := proposalKeys_card old bits raw b y; omega)
      exact (Nat.mul_le_mul_right _ count).trans (by omega)
    · exact (Finset.card_union_le _ _).trans (by have ha := capA k; have hb := capB k; omega)
  have perEdit := Finset.card_biUnion_le_card_mul edits
    (readCandidatesFrom old bits raw sitesA sitesB a b) (8*K) (fun y _ => one y)
  have direct : ((sitesA ∪ sitesB) ∩ edits).card ≤ edits.card :=
    Finset.card_le_card Finset.inter_subset_right
  calc
    _ ≤ edits.card + edits.card*(8*K) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add direct perEdit)
    _ = _ := by dsimp only [edits]; ring

theorem affected_mem_of_key (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain)
    (x y : Fin n) (different : a y ≠ b y) (k : ProposalKey n D)
    (atSource : k ∈ proposalKeys old bits raw a y ∪ proposalKeys old bits raw b y)
    (atCandidate : x ∈ keyCandidates old bits raw sitesA a k ∪ keyCandidates old bits raw sitesB b k) :
    x ∈ affectedCandidates old bits raw sitesA sitesB a b :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,different⟩,
      Finset.mem_biUnion.mpr ⟨k,atSource,atCandidate⟩⟩)

theorem raw_eq_of_not_affected (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain)
    (x : Fin n) (candidate : x ∈ sitesA ∪ sitesB)
    (outside : x ∉ affectedCandidates old bits raw sitesA sitesB a b) : a x=b x := by
  by_contra changes
  exact outside (Finset.mem_union_left _ (Finset.mem_inter.mpr
    ⟨candidate,Finset.mem_filter.mpr ⟨Finset.mem_univ _,changes⟩⟩))

theorem other_eq_of_shared_key (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain)
    (x : Fin n) (candidate : x ∈ sitesA ∪ sitesB)
    (outside : x ∉ affectedCandidates old bits raw sitesA sitesB a b) (y : Fin n) (k : ProposalKey n D)
    (one : k ∈ proposalKeys old bits raw a y ∪ proposalKeys old bits raw b y)
    (other : k ∈ proposalKeys old bits raw a x) : a y=b y := by
  have same := raw_eq_of_not_affected old bits raw sitesA sitesB a b x candidate outside
  have keys : proposalKeys old bits raw a x = proposalKeys old bits raw b x := by simp only [proposalKeys,same]
  by_contra different
  have atCandidate : x ∈ keyCandidates old bits raw sitesA a k ∪ keyCandidates old bits raw sitesB b k := by
    rcases Finset.mem_union.mp candidate with atA | atB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨atA,other⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨atB,keys ▸ other⟩)
  exact outside (affected_mem_of_key old bits raw sitesA sitesB a b x y different k one atCandidate)

theorem retention_eq_of_not_affected (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain)
    (x : Fin n) (candidate : x ∈ sitesA ∪ sitesB)
    (outside : x ∉ affectedCandidates old bits raw sitesA sitesB a b) :
    retainedAt old bits (fun i => raw i (a i)) x ↔ retainedAt old bits (fun i => raw i (b i)) x := by
  have same := raw_eq_of_not_affected old bits raw sitesA sitesB a b x candidate outside
  have keys : proposalKeys old bits raw a x = proposalKeys old bits raw b x := by simp only [proposalKeys,same]
  have noChange (y : Fin n) (k : ProposalKey n D)
      (one : k ∈ proposalKeys old bits raw a y ∪ proposalKeys old bits raw b y)
      (other : k ∈ proposalKeys old bits raw a x) : a y=b y :=
    other_eq_of_shared_key old bits raw sitesA sitesB a b x candidate outside y k one other
  have aBlock (y : Fin n) (conflicts : (proposalsOf old bits (fun i => raw i (a i))).Interferes x y) :
      a y=b y := by
    rcases conflicts with ⟨_,sameColor⟩ | ⟨_,sameHead⟩
    · let k : ProposalKey n D := .inl (drawnColor old bits y (raw y (a y)))
      apply noChange y k (Finset.mem_union_left _ (by simp [proposalKeys,k]))
      change drawnColor old bits x (raw x (a x)) = drawnColor old bits y (raw y (a y)) at sameColor
      simp [proposalKeys,k,sameColor]
    · let k : ProposalKey n D := .inr (drawnHead bits y (raw y (a y)))
      apply noChange y k (Finset.mem_union_left _ (by simp [proposalKeys,k]))
      change drawnHead bits x (raw x (a x)) = drawnHead bits y (raw y (a y)) at sameHead
      simp [proposalKeys,k,sameHead]
  have bBlock (y : Fin n) (conflicts : (proposalsOf old bits (fun i => raw i (b i))).Interferes x y) :
      a y=b y := by
    rcases conflicts with ⟨_,sameColor⟩ | ⟨_,sameHead⟩
    · let k : ProposalKey n D := .inl (drawnColor old bits y (raw y (b y)))
      apply noChange y k (Finset.mem_union_right _ (by simp [proposalKeys,k]))
      rw [keys]
      change drawnColor old bits x (raw x (b x)) = drawnColor old bits y (raw y (b y)) at sameColor
      simp [proposalKeys,k,sameColor]
    · let k : ProposalKey n D := .inr (drawnHead bits y (raw y (b y)))
      apply noChange y k (Finset.mem_union_right _ (by simp [proposalKeys,k]))
      rw [keys]
      change drawnHead bits x (raw x (b x)) = drawnHead bits y (raw y (b y)) at sameHead
      simp [proposalKeys,k,sameHead]
  constructor
  · intro kept y conflict earlier
    have rawY := bBlock y conflict
    exact kept y (by simpa only [Proposals.Interferes,proposalsOf,same,rawY] using conflict)
      (by simpa only [same,rawY] using earlier)
  · intro kept y conflict earlier
    have rawY := aBlock y conflict
    exact kept y (by simpa only [Proposals.Interferes,proposalsOf,← same,← rawY] using conflict)
      (by simpa only [← same,← rawY] using earlier)

def affectedKeys (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain) : Finset (ProposalKey n D) :=
  (affectedCandidates old bits raw sitesA sitesB a b).biUnion
    (fun x => proposalKeys old bits raw a x ∪ proposalKeys old bits raw b x)

theorem affectedKeys_card_le (sitesA sitesB : Finset (Fin n)) (a b : Outcome domain) :
    (affectedKeys old bits raw sitesA sitesB a b).card ≤
      4*(affectedCandidates old bits raw sitesA sitesB a b).card := by
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro x _
  exact (Finset.card_union_le _ _).trans (by
    have h₁ := proposalKeys_card old bits raw a x
    have h₂ := proposalKeys_card old bits raw b x
    omega)

theorem retainedWitness_eq_of_unaffected_key
    (design : ExposureDesign n D) (a b : Outcome domain) (k : ProposalKey n D)
    (unchanged : k ∉ affectedKeys old bits raw (design.candidates old bits raw a)
      (design.candidates old bits raw b) a b) (allowed : Fin n → Prop)
    (within : ∀ (ω : Outcome domain) x, allowed x → k ∈ proposalKeys old bits raw ω x →
      x ∈ design.candidates old bits raw ω) :
    (∃ x, allowed x ∧ k ∈ proposalKeys old bits raw a x ∧ retainedAt old bits (fun i => raw i (a i)) x) ↔
      (∃ x, allowed x ∧ k ∈ proposalKeys old bits raw b x ∧ retainedAt old bits (fun i => raw i (b i)) x) := by
  let sitesA := design.candidates old bits raw a
  let sitesB := design.candidates old bits raw b
  have clear (x : Fin n) (found : k ∈ proposalKeys old bits raw a x ∪ proposalKeys old bits raw b x) :
      x ∉ affectedCandidates old bits raw sitesA sitesB a b := by
    intro affected
    exact unchanged (Finset.mem_biUnion.mpr ⟨x,affected,found⟩)
  constructor
  · rintro ⟨x,good,key,retained⟩
    have inSites : x ∈ sitesA ∪ sitesB := Finset.mem_union_left _ (within a x good key)
    have stable := clear x (Finset.mem_union_left _ key)
    have eq := raw_eq_of_not_affected old bits raw sitesA sitesB a b x inSites stable
    refine ⟨x,good,?_,(retention_eq_of_not_affected old bits raw sitesA sitesB a b x inSites stable).mp retained⟩
    simpa only [proposalKeys,eq] using key
  · rintro ⟨x,good,key,retained⟩
    have inSites : x ∈ sitesA ∪ sitesB := Finset.mem_union_right _ (within b x good key)
    have stable := clear x (Finset.mem_union_right _ key)
    have eq := raw_eq_of_not_affected old bits raw sitesA sitesB a b x inSites stable
    refine ⟨x,good,?_,(retention_eq_of_not_affected old bits raw sitesA sitesB a b x inSites stable).mpr retained⟩
    simpa only [proposalKeys,← eq] using key

end
end WeakTotalColoring.VirtualColoring
