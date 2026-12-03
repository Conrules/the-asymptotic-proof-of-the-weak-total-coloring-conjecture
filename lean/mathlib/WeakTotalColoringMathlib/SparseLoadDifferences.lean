import WeakTotalColoringMathlib.SparseLoadInfluence

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure VirtualColoring
open scoped Classical BigOperators
noncomputable section

def changingTerms {X V K : Type*} (terms : Finset X) (source : X → V) (reads : X → K → Prop)
    (affected : Finset V) (keys : Finset K) : Finset X :=
  terms.filter fun t => source t ∈ affected ∨ ∃ k ∈ keys, reads t k

theorem mem_changingTerms {X V K : Type*} (terms : Finset X) (source : X → V)
    (reads : X → K → Prop) (affected : Finset V) (keys : Finset K) (t : X) :
    t ∈ changingTerms terms source reads affected keys ↔
      t ∈ terms ∧ (source t ∈ affected ∨ ∃ k ∈ keys, reads t k) :=
  Finset.mem_filter

theorem changingTerms_subset {X V K : Type*} (terms : Finset X) (source : X → V)
    (reads : X → K → Prop) (affected : Finset V) (keys : Finset K) :
    changingTerms terms source reads affected keys ⊆ terms :=
  Finset.filter_subset _ _

theorem changingTerms_card_le {X V K : Type*} (terms : Finset X)
    (source : X → V) (reads : X → K → Prop) (affected : Finset V) (keys : Finset K) (count : Nat)
    (injective : Set.InjOn source (terms : Set X))
    (byKey : ∀ k ∈ keys, (terms.filter fun t => reads t k).card ≤ count) :
    (changingTerms terms source reads affected keys).card ≤ affected.card+keys.card*count := by
  let direct := terms.filter fun t => source t ∈ affected
  let fromKey := keys.biUnion (fun k => terms.filter fun t => reads t k)
  have inside : changingTerms terms source reads affected keys ⊆ direct ∪ fromKey := by
    intro t ht
    obtain ⟨listed,sourceChange | ⟨k,used,keyChange⟩⟩ := Finset.mem_filter.mp ht
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨listed,sourceChange⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,used,Finset.mem_filter.mpr ⟨listed,keyChange⟩⟩)
  have first : direct.card ≤ affected.card :=
    Finset.card_le_card_of_injOn source (fun t h => (Finset.mem_filter.mp h).2)
      (injective.mono (fun t h => (Finset.mem_filter.mp h).1))
  exact (Finset.card_le_card inside).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add first (Finset.card_biUnion_le_card_mul _ _ _ byKey)))

theorem weightedCharge_difference {X : Type*} (terms changing : Finset X) (inside : changing ⊆ terms)
    (weights : X → Rat) (before after : X → Nat) (W : Rat) (B : Nat)
    (wBounds : ∀ t ∈ terms, 0≤weights t ∧ weights t≤W)
    (aBounds : ∀ t ∈ terms, before t≤B) (bBounds : ∀ t ∈ terms, after t≤B)
    (kept : ∀ t ∈ terms, t ∉ changing → before t=after t) :
    |(∑ t ∈ terms, weights t*(before t:Rat))-(∑ t ∈ terms, weights t*(after t:Rat))| ≤
      (changing.card:Rat)*((B:Rat)*W) := by
  let variation (t : X) := |weights t*(before t:Rat)-weights t*(after t:Rat)|
  have small (t : X) (listed : t ∈ terms) : variation t ≤ (B:Rat)*W := by
    have h₁ : (before t:Rat)≤B := by exact_mod_cast aBounds t listed
    have h₂ : (after t:Rat)≤B := by exact_mod_cast bBounds t listed
    have range : |(before t:Rat)-(after t:Rat)| ≤ B := by
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α := Rat) (before t),Nat.cast_nonneg (α := Rat) (after t)]
    have h := wBounds t listed
    dsimp only [variation]
    rw [← mul_sub,abs_mul,abs_of_nonneg h.1]
    exact (mul_le_mul h.2 range (abs_nonneg _) (h.1.trans h.2)).trans_eq (mul_comm _ _)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ terms, variation t := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ changing, variation t := (Finset.sum_subset inside (by
      intro t ht unchanged
      simp only [variation,kept t ht unchanged,sub_self,abs_zero])).symm
    _ ≤ ∑ _ ∈ changing, (B:Rat)*W := Finset.sum_le_sum fun t ht => small t (inside ht)
    _ = _ := by simp

theorem hammingDistance_eq_card {n : Nat} {domain : Fin n → Type*} (a b : Outcome domain) :
    hammingDistance a b = ((changedCoordinates a b).card:Rat) := by
  unfold hammingDistance changedCoordinates
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : a i=b i <;> simp [eq]

universe u
variable {B : Type u} {n D : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)

def headReadKeys (xc : Fin n×Fin (D+1)) (key : ProposalKey n D) : Prop :=
  key=.inl xc.2 ∨ (R.heavyBlocks xc.1=∅ ∧ key=.inl (missing xc.1))

def colorReadKeys (xy : Fin n×Fin n) (key : ProposalKey n D) : Prop :=
  key=.inr xy.2 ∨ (R.heavyBlocks xy.1=∅ ∧ key=.inl (missing xy.1))

theorem headSites_source_injective (y : Fin n) :
    (headSites old R bits y : Set (Fin n×Fin (D+1))).InjOn Prod.fst := by
  intro xc first zd other eq
  exact Prod.ext eq (old.headCell_unique_color (eq ▸ (Finset.mem_filter.mp first).2.2.1)
    (Finset.mem_filter.mp other).2.2.1)

theorem colorSites_source_injective (root : Fin n) (c : Fin (D+1)) :
    (colorSites old R bits root c : Set (Fin n×Fin n)).InjOn Prod.fst := by
  intro xy first wz other eq
  exact Prod.ext eq (old.headCell_unique_head (eq ▸ (Finset.mem_filter.mp first).2.2.2.1)
    (Finset.mem_filter.mp other).2.2.2.1)

theorem headReadKeys_multiplicity (y : Fin n) (key : ProposalKey n D) (K : Nat)
    (cap : ∀ x c, ((GraphFinsets.neighbors G x).filter (fun z => missing z=c)).card ≤ K) :
    ((headSites old R bits y).filter (fun xc => headReadKeys R missing xc key)).card ≤ K+1 := by
  let sites := headSites old R bits y
  cases key with
  | inr h => simp [headReadKeys]
  | inl c =>
    let own := sites.filter fun xc => xc.2=c
    let neutral := sites.filter fun xc => R.heavyBlocks xc.1=∅ ∧ missing xc.1=c
    have subset : sites.filter (fun xc => headReadKeys R missing xc (.inl c)) ⊆ own ∪ neutral := by
      intro xc listed
      obtain ⟨here,ownKey | ⟨nonheavy,key⟩⟩ := Finset.mem_filter.mp listed
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨here,(Sum.inl.inj ownKey).symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨here,nonheavy,(Sum.inl.inj key).symm⟩)
    have one : own.card≤1 := by
      apply Finset.card_le_one_iff.mpr
      intro a b ha hb
      obtain ⟨atA,ha⟩ := Finset.mem_filter.mp ha
      obtain ⟨atB,hb⟩ := Finset.mem_filter.mp hb
      exact headSites_color_injective old R bits y atA atB (ha.trans hb.symm)
    have many : neutral.card ≤ K := by
      refine (Finset.card_le_card_of_injOn Prod.fst (t := (GraphFinsets.neighbors G y).filter
        (fun z => missing z=c)) ?_ ((headSites_source_injective old R bits y).mono (fun _ h => (Finset.mem_filter.mp h).1))).trans (cap y c)
      intro t h
      obtain ⟨here,_,eq⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨headLoad_sources_neighbors old R bits y (Finset.mem_image_of_mem _ here),eq⟩
    exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add one many).trans_eq (Nat.add_comm _ _)))

theorem colorReadKeys_multiplicity (root : Fin n) (c : Fin (D+1)) (key : ProposalKey n D) (K : Nat)
    (cap : ∀ x c, ((GraphFinsets.neighbors G x).filter (fun z => missing z=c)).card ≤ K) :
    ((colorSites old R bits root c).filter (fun xy => colorReadKeys R missing xy key)).card ≤ K+1 := by
  cases key with
  | inr y =>
    apply (Finset.card_le_one_iff.mpr ?_).trans (Nat.succ_le_succ (Nat.zero_le K))
    intro a b ha hb
    obtain ⟨atA,labelA⟩ := Finset.mem_filter.mp ha
    obtain ⟨atB,labelB⟩ := Finset.mem_filter.mp hb
    have eq (t : Fin n×Fin n) (h : colorReadKeys R missing t (.inr y)) : t.2=y := by
      rcases h with h | ⟨_,impossible⟩
      · exact (Sum.inr.inj h).symm
      · cases impossible
    exact colorSites_head_injective old R bits root c atA atB ((eq a labelA).trans (eq b labelB).symm)
  | inl label =>
    refine (Finset.card_le_card_of_injOn Prod.fst (t := (GraphFinsets.neighbors G root).filter
      (fun z => missing z=label)) ?_ ((colorSites_source_injective old R bits root c).mono
      (fun _ h => (Finset.mem_filter.mp h).1))).trans ((cap root label).trans (Nat.le_succ K))
    intro t ht
    obtain ⟨listed,h⟩ := Finset.mem_filter.mp ht
    have adj := (Finset.mem_filter.mp listed).2.2.1
    rcases h with impossible | ⟨nonheavy,equal⟩
    · cases impossible
    · exact Finset.mem_filter.mpr ⟨(GraphFinsets.mem_neighbors _ _ _).mpr
        (nonheavy_sourceGraph_adj R adj nonheavy),(Sum.inl.inj equal).symm⟩

end
end WeakTotalColoring.SparseStartup
