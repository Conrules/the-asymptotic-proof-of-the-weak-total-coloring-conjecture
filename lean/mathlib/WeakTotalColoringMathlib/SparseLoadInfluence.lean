import WeakTotalColoringMathlib.SparseLoadGeometry
import WeakTotalColoringMathlib.FiniteLipschitzExtension

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure FiniteProbability GraphFinsets VirtualColoring
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (design : ExposureDesign n D) (a b : OptionSample G bits D M P)

abbrev loadCandidates (ω : OptionSample G bits D M P) : Finset (Fin n) :=
  design.candidates old bits (optionRawProjection bits) ω

def loadAffected : Finset (Fin n) :=
  affectedCandidates old bits (optionRawProjection bits)
    (loadCandidates old bits design a) (loadCandidates old bits design b) a b

def loadAffectedKeys : Finset (ProposalKey n D) :=
  affectedKeys old bits (optionRawProjection bits)
    (loadCandidates old bits design a) (loadCandidates old bits design b) a b

def affectedPriorities : Finset (Fin n) :=
  changedCoordinates a b ∪ (changedCoordinates a b).biUnion (sameMissingSupport (G := G) missing)

theorem priority_card_le (K : Nat) (cap : ∀ x, (sameMissingSupport (G := G) missing x).card ≤ K) :
    (affectedPriorities missing bits a b).card ≤ (K+1)*(changedCoordinates a b).card := by
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ K (fun x _ => cap x)) _).trans_eq (by ring))

theorem unchanged_priority (x : Fin n) (clear : x ∉ affectedPriorities missing bits a b) :
    NeutralFirst (G := G) missing (fun y => (a y).2.1) x ↔
      NeutralFirst (G := G) missing (fun y => (b y).2.1) x := by
  have site : a x=b x := by
    by_contra different
    exact clear (Finset.mem_union_left _ ((mem_changedCoordinates a b x).mpr different))
  have close (y : Fin n) (adj : G.Adj x y) (label : missing x=missing y) : a y=b y := by
    by_contra different
    exact clear (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,
      (mem_changedCoordinates a b y).mpr different,
      Finset.mem_filter.mpr ⟨(mem_neighbors _ _ _).mpr (G.adj_symm adj),label.symm⟩⟩))
  constructor
  · intro first y adj label
    simpa only [site,close y adj label] using first y adj label
  · intro second y adj label
    simpa only [site,close y adj label] using second y adj label

theorem unchanged_retention (x : Fin n) (direct : x ∈ design.direct)
    (clear : x ∉ loadAffected old bits design a b) :
    retainedAt old bits (rawOf bits a) x ↔ retainedAt old bits (rawOf bits b) x :=
  retention_eq_of_not_affected old bits (optionRawProjection bits) _ _ a b x
    (Finset.mem_union_left _ ((design.mem_candidates old bits (optionRawProjection bits) a x).mpr (.inl direct))) clear

theorem unchanged_colorQuiet (x : Fin n) (c : Fin (D+1)) (tested : (x,c) ∈ design.colors)
    (clear : Sum.inl c ∉ loadAffectedKeys old bits design a b) :
    NoRetainedNeighbor old bits a x c ↔ NoRetainedNeighbor old bits b x c := by
  have exact := retainedWitness_eq_of_unaffected_key old bits (optionRawProjection bits) design a b
    (Sum.inl c) clear (G.Adj x) (by
      intro ω i adj label
      apply (design.mem_candidates old bits _ ω i).mpr
      exact .inr (.inr ⟨(x,c),tested,adj,(mem_proposalKeys_iff old bits (optionRawProjection bits) ω i _).mp label⟩))
  have eq : (∃ z, G.Adj x z ∧ drawnColor old bits z (rawOf bits a z)=c ∧ retainedAt old bits (rawOf bits a) z) ↔
      (∃ z, G.Adj x z ∧ drawnColor old bits z (rawOf bits b z)=c ∧ retainedAt old bits (rawOf bits b) z) := by
    simp only [mem_proposalKeys_iff,coordinateKey] at exact
    exact exact
  unfold NoRetainedNeighbor
  exact ⟨fun none z near kept label => (eq.mpr ⟨z,near,label,kept⟩).elim
    (fun w h => none w h.1 h.2.2 h.2.1),
    fun none z near kept label => (eq.mp ⟨z,near,label,kept⟩).elim
    (fun w h => none w h.1 h.2.2 h.2.1)⟩

theorem unchanged_headUsed (y : Fin n) (tested : y ∈ design.heads)
    (clear : Sum.inr y ∉ loadAffectedKeys old bits design a b) :
    headUsed old bits (rawOf bits a) y ↔ headUsed old bits (rawOf bits b) y := by
  have h := retainedWitness_eq_of_unaffected_key old bits (optionRawProjection bits) design a b
    (Sum.inr y) clear (fun _ => True) (by
      intro ω i _ label
      have eq := (mem_proposalKeys_iff old bits (optionRawProjection bits) ω i _).mp label
      change drawnHead bits i (rawOf bits ω i)=y at eq
      exact (design.mem_candidates old bits _ ω i).mpr (.inr (.inl (eq.symm ▸ tested))))
  simp only [mem_proposalKeys_iff,coordinateKey,true_and] at h
  exact h

theorem unchanged_neutral (x : Fin n) (source : x ∈ design.direct)
    (color : (x,missing x) ∈ design.colors)
    (clearSource : x ∉ loadAffected old bits design a b)
    (clearColor : Sum.inl (missing x) ∉ loadAffectedKeys old bits design a b)
    (clearPriority : x ∉ affectedPriorities missing bits a b) :
    assignedNeutral old R missing bits x a = assignedNeutral old R missing bits x b := by
  have candidate := (design.mem_candidates old bits (optionRawProjection bits) a x).mpr (.inl source)
  have sameX := raw_eq_of_not_affected old bits (optionRawProjection bits) _ _ a b x
    (Finset.mem_union_left _ candidate) clearSource
  have q := unchanged_colorQuiet old bits design a b x (missing x) color clearColor
  have r := unchanged_retention old bits design a b x source clearSource
  have p := unchanged_priority missing bits a b x clearPriority
  apply Bool.eq_iff_iff.mpr
  rw [assignedNeutral_eq_true,assignedNeutral_eq_true]
  change (x ∈ R.sparse ∧ R.heavyBlocks x=∅ ∧ ¬retainedAt old bits (rawOf bits a) x ∧
      NoRetainedNeighbor old bits a x (missing x)) ∧
      NeutralFirst (G := G) missing (fun y => (a y).2.1) x ∧ (a x).1.2=true ↔
    (x ∈ R.sparse ∧ R.heavyBlocks x=∅ ∧ ¬retainedAt old bits (rawOf bits b) x ∧
      NoRetainedNeighbor old bits b x (missing x)) ∧
      NeutralFirst (G := G) missing (fun y => (b y).2.1) x ∧ (b x).1.2=true
  rw [r,q,p,sameX]

theorem unchanged_discard (x : Fin n) (direct : x ∈ design.direct)
    (clear : x ∉ loadAffected old bits design a b) :
    DiscardedVirtual old R bits a x ↔ DiscardedVirtual old R bits b x := by
  let sitesA := loadCandidates old bits design a
  let sitesB := loadCandidates old bits design b
  have candidate : x ∈ sitesA ∪ sitesB :=
    Finset.mem_union_left _ ((design.mem_candidates old bits (optionRawProjection bits) a x).mpr (.inl direct))
  have same := raw_eq_of_not_affected old bits (optionRawProjection bits) sitesA sitesB a b x candidate clear
  have sameColor : drawnColor old bits x (rawOf bits a x) = drawnColor old bits x (rawOf bits b x) := by
    simp only [rawOf,same]
  have colorCollision (y : Fin n) :
      drawnColor old bits x (rawOf bits a x)=drawnColor old bits y (rawOf bits a y) ↔
        drawnColor old bits x (rawOf bits b x)=drawnColor old bits y (rawOf bits b y) := by
    constructor
    · intro matchA
      let key : ProposalKey n D := .inl (drawnColor old bits y (rawOf bits a y))
      have eq := other_eq_of_shared_key old bits (optionRawProjection bits) sitesA sitesB a b x candidate clear y key
        (Finset.mem_union_left _ (by simp [proposalKeys,key,rawOf,optionRawProjection]))
        ((mem_proposalKeys_iff old bits (optionRawProjection bits) a x key).mpr matchA)
      simpa only [rawOf,same,eq] using matchA
    · intro matchB
      let key : ProposalKey n D := .inl (drawnColor old bits y (rawOf bits b y))
      have eq := other_eq_of_shared_key old bits (optionRawProjection bits) sitesA sitesB a b x candidate clear y key
        (Finset.mem_union_right _ (by simp [proposalKeys,key,rawOf,optionRawProjection]))
        (by
          have h := sameColor.trans matchB
          simp only [mem_proposalKeys_iff,coordinateKey,key,optionRawProjection] 
          exact h)
      simpa only [rawOf,← same,← eq] using matchB
  have keep : R.KeepRaw old (proposalsOf old bits (rawOf bits a)) x ↔
      R.KeepRaw old (proposalsOf old bits (rawOf bits b)) x := by
    change (x ∈ R.sparse ∧ drawnColor old bits x (rawOf bits a x) ∉ R.forbidden x ∧ _) ↔
      (x ∈ R.sparse ∧ drawnColor old bits x (rawOf bits b x) ∉ R.forbidden x ∧ _)
    rw [sameColor]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun i => ⟨fun h edge hit => h edge ((colorCollision i).mpr hit),
        fun h edge hit => h edge ((colorCollision i).mp hit)⟩
  unfold DiscardedVirtual
  rw [unchanged_retention old bits design a b x direct clear,keep]

end
end WeakTotalColoring.SparseStartup
