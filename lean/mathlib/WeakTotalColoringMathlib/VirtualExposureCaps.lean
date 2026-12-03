import WeakTotalColoringMathlib.VirtualInfluence
import WeakTotalColoringMathlib.VirtualRetainedByHead
import WeakTotalColoringMathlib.IndependentWeightedTail

namespace WeakTotalColoring.VirtualColoring

open AdaptiveExposure GraphFinsets FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
variable (bits : Fin n → Bool) {domain : Fin n → Type u}
variable (raw : (i : Fin n) → domain i → RawDraw G bits M i)
variable (design : ExposureDesign n D)

def colorMultiplicity (c : Fin (D+1)) : Nat :=
  (design.colors.filter fun test => test.2=c).card

def colorHeadSites (c : Fin (D+1)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ y ∈ design.heads, old.HeadCell x c y

theorem colorHeadSites_card_le (c : Fin (D+1)) :
    (colorHeadSites old design c).card ≤ design.heads.card := by
  let S := colorHeadSites old design c
  have hit (x : ↥S) : ∃ y ∈ design.heads, old.HeadCell x.val c y :=
    (Finset.mem_filter.mp x.property).2
  let head (x : ↥S) := (hit x).choose
  have taken (x : ↥S) := (hit x).choose_spec
  have injective : Function.Injective head := by
    intro x y h
    apply Subtype.ext
    have here := old.headCell_symm (taken x).2
    have there := old.headCell_symm (taken y).2
    have same : (hit x).choose = (hit y).choose := h
    rw [same] at here
    exact old.headCell_unique_head here there
  have contained : S.attach.image head ⊆ design.heads :=
    Finset.image_subset_iff.mpr fun x _ => (taken x).1
  calc
    _ = (S.attach.image head).card := by rw [Finset.card_image_of_injective _ injective,Finset.card_attach]
    _ ≤ _ := Finset.card_le_card contained

def keyExposureSites (k : ProposalKey n D) : Finset (Fin n) :=
  match k with
  | .inl c => design.direct ∪ (colorHeadSites old design c ∪
      (design.colors.filter fun t => t.2=c).biUnion (fun t => neighbors G t.1))
  | .inr y => neighbors G y

theorem keyExposureSites_card_le (regular : G.Regular D) (k : ProposalKey n D) (multiplicity : Nat)
    (few : ∀ c, colorMultiplicity design c ≤ multiplicity) :
    (keyExposureSites old design k).card ≤ design.direct.card+design.heads.card+D*(multiplicity+1) := by
  cases k with
  | inr y =>
    change (neighbors G y).card ≤ _
    rw [neighbors_card, regular]
    have h : D ≤ D*(multiplicity+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (show 1 ≤ multiplicity+1 by omega)
    omega
  | inl c =>
    have footprint := Finset.card_biUnion_le_card_mul (design.colors.filter fun t => t.2=c)
      (fun t => neighbors G t.1) D (fun t _ => by rw [neighbors_card,regular])
    have cap : ((design.colors.filter fun t => t.2=c).biUnion (fun t => neighbors G t.1)).card ≤ D*multiplicity :=
      footprint.trans ((Nat.mul_le_mul_right _ (few c)).trans_eq (Nat.mul_comm _ _))
    unfold keyExposureSites
    calc
      _ ≤ design.direct.card+((colorHeadSites old design c).card+
        ((design.colors.filter fun t => t.2=c).biUnion (fun t => neighbors G t.1)).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ design.direct.card+(design.heads.card+D*multiplicity) :=
          Nat.add_le_add_left (Nat.add_le_add (colorHeadSites_card_le old design c) cap) _
      _ ≤ _ := by rw [Nat.mul_add]; omega

theorem keyCandidates_subset (ω : Outcome domain) (k : ProposalKey n D) :
    keyCandidates old bits raw (design.candidates old bits raw ω) ω k ⊆
      (keyExposureSites old design k).filter (fun x => k ∈ proposalKeys old bits raw ω x) := by
  intro x h
  obtain ⟨candidate,key⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_,key⟩
  cases k with
  | inl c =>
    have color : drawnColor old bits x (raw x (ω x))=c := by
      simpa [proposalKeys,eq_comm] using key
    have primary := (design.mem_candidates old bits raw ω x).mp candidate
    rcases primary with first | head | ⟨t,tFound,adj,label⟩
    · exact Finset.mem_union_left _ first
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,_,head,color ▸ drawnCell old bits x (raw x (ω x))⟩))
    · have same := label.symm.trans color
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨t,Finset.mem_filter.mpr ⟨tFound,same⟩,(mem_neighbors _ _ _).mpr adj⟩))
  | inr y =>
    have same : drawnHead bits x (raw x (ω x))=y := by
      simpa [proposalKeys,eq_comm] using key
    exact (mem_neighbors _ _ _).mpr (G.adj_symm (same ▸ (drawnCell old bits x (raw x (ω x))).1))

def potentialCandidates : Finset (Fin n) :=
  design.direct ∪ (design.heads.biUnion (neighbors G) ∪ design.colors.biUnion (fun t => neighbors G t.1))

def testedProposalKeys : Finset (ProposalKey n D) :=
  (Finset.univ : Finset (Fin (D+1))).image Sum.inl ∪
    ((potentialCandidates (G := G) design).biUnion (neighbors G)).image Sum.inr

theorem candidate_subset_potential (ω : Outcome domain) :
    design.candidates old bits raw ω ⊆ potentialCandidates (G := G) design := by
  intro x selected
  rcases (design.mem_candidates old bits raw ω x).mp selected with direct | head | ⟨c,chosen,adj,_⟩
  · exact Finset.mem_union_left _ direct
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_,head,(mem_neighbors _ _ _).mpr (G.adj_symm (drawnCell old bits x (raw x (ω x))).1)⟩))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨c,chosen,(mem_neighbors _ _ _).mpr adj⟩))

theorem keyCandidates_empty_of_untested (ω : Outcome domain) (k : ProposalKey n D)
    (outside : k ∉ testedProposalKeys (G := G) design) :
    keyCandidates old bits raw (design.candidates old bits raw ω) ω k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨reading,key⟩ := Finset.mem_filter.mp hx
  apply outside
  cases k with
  | inl c => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  | inr y =>
    have same : drawnHead bits x (raw x (ω x))=y := by simpa [proposalKeys,eq_comm] using key
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
      ⟨x,candidate_subset_potential old bits raw design ω reading,
        (mem_neighbors _ _ _).mpr (same ▸ (drawnCell old bits x (raw x (ω x))).1)⟩))

theorem potentialCandidates_card_le (regular : G.Regular D) :
    (potentialCandidates (G := G) design).card ≤ design.direct.card+D*(design.heads.card+design.colors.card) := by
  have byHead := Finset.card_biUnion_le_card_mul design.heads (neighbors G) D
    (fun x _ => by rw [neighbors_card,regular])
  have byColor := Finset.card_biUnion_le_card_mul design.colors (fun t => neighbors G t.1) D
    (fun t _ => by rw [neighbors_card,regular])
  unfold potentialCandidates
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add byHead byColor).trans_eq ?_)) _)
  ring

theorem testedProposalKeys_card_le (regular : G.Regular D) :
    (testedProposalKeys (G := G) design).card ≤ D+1+
      D*(design.direct.card+D*(design.heads.card+design.colors.card)) := by
  have images : (testedProposalKeys (G := G) design).card ≤ (Finset.univ : Finset (Fin (D+1))).card+
    ((potentialCandidates (G := G) design).biUnion (neighbors G)).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have headCap := Finset.card_biUnion_le_card_mul (potentialCandidates (G := G) design) (neighbors G) D
    (fun x _ => by rw [neighbors_card,regular])
  rw [Finset.card_univ,Fintype.card_fin] at images
  exact images.trans (Nat.add_le_add_left (headCap.trans
    ((Nat.mul_le_mul_right _ (potentialCandidates_card_le design regular)).trans_eq (Nat.mul_comm _ _))) _)

def coordinateKey (x : Fin n) (k : ProposalKey n D) (a : domain x) : Prop :=
  match k with
  | .inl c => drawnColor old bits x (raw x a)=c
  | .inr y => drawnHead bits x (raw x a)=y

theorem mem_proposalKeys_iff (ω : Outcome domain) (x : Fin n) (k : ProposalKey n D) :
    k ∈ proposalKeys old bits raw ω x ↔ coordinateKey old bits raw x k (ω x) := by
  cases k <;> simp [proposalKeys,coordinateKey,eq_comm]

variable (trials : (x : Fin n) → RealFiniteProbability (domain x))

theorem keyCount_tail (regular : G.Regular D) (multiplicity : Nat)
    (colorCap : ∀ c, colorMultiplicity design c ≤ multiplicity)
    (hitRate mean z : ℝ) (rateNonneg : 0 ≤ hitRate) (meanPos : 0 < mean) (zPos : 0 < z)
    (massRate : ∀ x k, (trials x).mass (coordinateKey old bits raw x k) ≤ hitRate)
    (room : ((design.direct.card+design.heads.card+D*(multiplicity+1):Nat):ℝ)*hitRate ≤ mean)
    (k : ProposalKey n D) :
    (RealFiniteProbability.independentTrials trials).mass (fun ω => mean+z ≤
      ((keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card:ℝ)) ≤
      Real.exp (-(z^2)/(2*(mean+z))) := by
  let sites := keyExposureSites old design k
  let value (x : Fin n) (v : domain x) : ℝ := if x ∈ sites ∧ coordinateKey old bits raw x k v then 1 else 0
  have localMean (x : Fin n) :
      (trials x).expectation (value x) ≤ if x ∈ sites then hitRate else 0 := by
    by_cases inside : x ∈ sites
    · rw [if_pos inside]
      have meanEq : (trials x).expectation (value x) = (trials x).mass (coordinateKey old bits raw x k) := by
        unfold RealFiniteProbability.mass
        apply congrArg (trials x).expectation
        funext v
        by_cases yes : coordinateKey old bits raw x k v <;> simp [value,inside,yes]
      exact meanEq.trans_le (massRate x k)
    · simp [value,inside,RealFiniteProbability.expectation_const]
  have total : (∑ i, (trials i).expectation (value i)) ≤ mean := by
    calc
      _ ≤ ∑ i : Fin n, if i ∈ sites then hitRate else 0 := Finset.sum_le_sum fun i _ => localMean i
      _ = (sites.card:ℝ)*hitRate := by rw [← Finset.sum_filter]; simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast keyExposureSites_card_le old design regular k multiplicity colorCap) rateNonneg).trans room
  have bounded (x : Fin n) : (trials x).AlmostSure (fun v => 0 ≤ value x v ∧ value x v ≤ 1) := by
    intro row _ _
    by_cases h : x ∈ sites ∧ coordinateKey old bits raw x k row.1 <;> simp [value,h]
  have tail := RealFiniteProbability.bounded_independent_sum_upper_tail trials value
    (by norm_num : (0:ℝ)<1) meanPos zPos bounded total
  refine ((RealFiniteProbability.independentTrials trials).mass_mono_of_event_imp (second := fun ω =>
    mean+z ≤ ∑ i, value i (ω i)) (fun ω h => h.trans ?_)).trans (by simpa only [one_mul] using tail)
  have lower := Finset.card_le_card (keyCandidates_subset old bits raw design ω k)
  have eq : (∑ i, value i (ω i)) = ((sites.filter fun x => k ∈ proposalKeys old bits raw ω x).card : ℝ) := by
    unfold value
    simp_rw [← mem_proposalKeys_iff old bits raw ω]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun selected : Finset (Fin n) => (selected.card:ℝ))
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [eq]
  exact_mod_cast lower

theorem keyCaps_failure_mass (regular : G.Regular D) (multiplicity K : Nat)
    (colorCap : ∀ c, colorMultiplicity design c ≤ multiplicity)
    (hitRate mean z : ℝ) (rateNonneg : 0 ≤ hitRate) (meanPos : 0 < mean) (zPos : 0 < z)
    (massRate : ∀ x k, (trials x).mass (coordinateKey old bits raw x k) ≤ hitRate)
    (room : ((design.direct.card+design.heads.card+D*(multiplicity+1):Nat):ℝ)*hitRate ≤ mean)
    (threshold : mean+z ≤ (K:ℝ)) :
    (RealFiniteProbability.independentTrials trials).mass (fun ω => ∃ k,
      K < (keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card) ≤
      ((testedProposalKeys (G := G) design).card:ℝ)*Real.exp (-(z^2)/(2*(mean+z))) := by
  let P := RealFiniteProbability.independentTrials trials
  let tested := testedProposalKeys (G := G) design
  let count (ω : Outcome domain) (k : ProposalKey n D) :=
    (keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card
  calc
    _ ≤ P.mass (fun ω => ∃ k ∈ tested, mean+z ≤ (count ω k:ℝ)) := by
      apply P.mass_mono_of_event_imp
      intro ω h
      obtain ⟨k,over⟩ := h
      have atKeys : k ∈ tested := by
        by_contra no
        have none := keyCandidates_empty_of_untested old bits raw design ω k no
        change K < (keyCandidates old bits raw (design.candidates old bits raw ω) ω k).card at over
        simp [none] at over
      exact ⟨k,atKeys,threshold.trans (by exact_mod_cast over.le)⟩
    _ ≤ ∑ k ∈ tested, P.mass (fun ω => mean+z ≤ (count ω k:ℝ)) :=
      RealFiniteProbability.mass_exists_finset_le P tested _
    _ ≤ ∑ k ∈ tested, Real.exp (-(z^2)/(2*(mean+z))) :=
      Finset.sum_le_sum fun k _ => keyCount_tail old bits raw design trials regular multiplicity
        colorCap hitRate mean z rateNonneg meanPos zPos massRate room k
    _ = _ := by simp [tested]

end
end WeakTotalColoring.VirtualColoring
