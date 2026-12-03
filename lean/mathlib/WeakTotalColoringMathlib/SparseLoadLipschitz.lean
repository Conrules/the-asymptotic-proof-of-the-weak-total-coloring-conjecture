import WeakTotalColoringMathlib.SparseLoadDifferences
import WeakTotalColoringMathlib.VirtualExposureGood

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure VirtualColoring GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
variable (a b : OptionSample G bits D M P)

def loadChangeCount (missingCap carrierCap : Nat) : Nat :=
  (4*(missingCap+1)+1)*(1+8*carrierCap)+(missingCap+1)

theorem sameMissingSupport_card_le (K : Nat)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card ≤ K) (x : Fin n) :
    (sameMissingSupport (G := G) missing x).card ≤ K := by
  have eq : sameMissingSupport (G := G) missing x =
      (neighbors G x).filter (fun z => missing z=missing x) := by
    ext z
    simp [sameMissingSupport,eq_comm]
  rw [eq]
  exact cap x (missing x)

theorem physicalChange_count {X : Type*} (design : ExposureDesign n D)
    (terms : Finset X) (source : X → Fin n) (reads : X → ProposalKey n D → Prop) (K carrierCap : Nat)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card ≤ K)
    (fa : ∀ k, (keyCandidates old bits (optionRawProjection bits) (loadCandidates old bits design a) a k).card ≤ carrierCap)
    (fb : ∀ k, (keyCandidates old bits (optionRawProjection bits) (loadCandidates old bits design b) b k).card ≤ carrierCap)
    (injective : Set.InjOn source (terms : Set X))
    (occurrences : ∀ k, (terms.filter fun t => reads t k).card ≤ K+1) :
    (changingTerms terms source reads
      (loadAffected old bits design a b ∪ affectedPriorities missing bits a b)
      (loadAffectedKeys old bits design a b)).card ≤ loadChangeCount K carrierCap*(changedCoordinates a b).card := by
  let A := loadAffected old bits design a b
  let E := (changedCoordinates a b).card
  let Q := loadAffectedKeys old bits design a b
  let priority := affectedPriorities missing bits a b
  have aCap : A.card ≤ (1+8*carrierCap)*E :=
    affectedCandidates_card_le old bits (optionRawProjection bits) _ _ a b carrierCap fa fb
  have kCap : Q.card ≤ 4*A.card := affectedKeys_card_le old bits (optionRawProjection bits) _ _ a b
  have pCap : priority.card≤(K+1)*E := priority_card_le missing bits a b K (sameMissingSupport_card_le missing K cap)
  calc
    _ ≤ (A ∪ priority).card+Q.card*(K+1) :=
      changingTerms_card_le terms source reads _ _ _ injective (fun k _ => occurrences k)
    _ ≤ A.card+((K+1)*E)+(4*A.card)*(K+1) := Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl pCap)) (Nat.mul_le_mul_right _ kCap)
    _ = (4*(K+1)+1)*A.card+(K+1)*E := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_left _ aCap) le_rfl).trans_eq (by unfold loadChangeCount; ring)

theorem sparseHeadCharge_le_two (x : Fin n) (c : Fin (D+1)) :
    sparseHeadCharge old R missing bits a x c ≤ 2 := by
  unfold sparseHeadCharge
  split_ifs <;> omega

theorem sparseColorCharge_le_three (x : Fin n) (c : Fin (D+1)) (y : Fin n) :
    colorCharge old R missing bits a x c y ≤ 3 := by
  unfold colorCharge
  split_ifs <;> omega

theorem unchanged_head_charge (y : Fin n) (xc : Fin n×Fin (D+1))
    (listed : xc ∈ headSites old R bits y)
    (siteClear : xc.1 ∉ loadAffected old bits (headLoadDesign old R missing bits y) a b ∪ affectedPriorities missing bits a b)
    (keyClear : ∀ k, headReadKeys R missing xc k → k ∉ loadAffectedKeys old bits (headLoadDesign old R missing bits y) a b) :
    sparseHeadCharge old R missing bits a xc.1 xc.2 = sparseHeadCharge old R missing bits b xc.1 xc.2 := by
  let design := headLoadDesign old R missing bits y
  have direct : xc.1 ∈ design.direct := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst listed)
  have clear : xc.1 ∉ loadAffected old bits design a b := fun h => siteClear (Finset.mem_union_left _ h)
  have kept := unchanged_retention old bits design a b xc.1 direct clear
  have quiet := unchanged_colorQuiet old bits design a b xc.1 xc.2 (Finset.mem_union_left _ listed)
    (keyClear _ (.inl rfl))
  by_cases nonheavy : R.heavyBlocks xc.1=∅
  · have neutral : xc.1 ∈ neutralLoadSites R ((headSites old R bits y).image Prod.fst) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ listed,nonheavy⟩
    have readColor : (xc.1,missing xc.1) ∈ design.colors :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => (x,missing x)) neutral)
    have oldNeutral := unchanged_neutral old R missing bits design a b xc.1 direct readColor clear
      (keyClear _ (.inr ⟨nonheavy,rfl⟩)) (fun h => siteClear (Finset.mem_union_right _ h))
    simp only [sparseHeadCharge,if_pos nonheavy,kept,quiet,oldNeutral]
  · have discard := unchanged_discard old R bits design a b xc.1 direct clear
    simp only [sparseHeadCharge,if_neg nonheavy,kept,quiet,discard]

theorem unchanged_color_charge (root : Fin n) (c : Fin (D+1)) (xy : Fin n×Fin n)
    (listed : xy ∈ colorSites old R bits root c)
    (siteClear : xy.1 ∉ loadAffected old bits (colorLoadDesign old R missing bits root c) a b ∪ affectedPriorities missing bits a b)
    (keyClear : ∀ k, colorReadKeys R missing xy k → k ∉ loadAffectedKeys old bits (colorLoadDesign old R missing bits root c) a b) :
    colorCharge old R missing bits a xy.1 c xy.2 = colorCharge old R missing bits b xy.1 c xy.2 := by
  let design := colorLoadDesign old R missing bits root c
  have direct : xy.1 ∈ design.direct := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst listed)
  have clear : xy.1 ∉ loadAffected old bits design a b := fun h => siteClear (Finset.mem_union_left _ h)
  have kept := unchanged_retention old bits design a b xy.1 direct clear
  have head := unchanged_headUsed old bits design a b xy.2
    (Finset.mem_image_of_mem Prod.snd listed) (keyClear _ (.inl rfl))
  by_cases nonheavy : R.heavyBlocks xy.1=∅
  · have neutral : xy.1 ∈ neutralLoadSites R ((colorSites old R bits root c).image Prod.fst) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ listed,nonheavy⟩
    have readColor : (xy.1,missing xy.1) ∈ design.colors :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => (x,missing x)) neutral)
    have oldNeutral := unchanged_neutral old R missing bits design a b xy.1 direct readColor clear
      (keyClear _ (.inr ⟨nonheavy,rfl⟩)) (fun h => siteClear (Finset.mem_union_right _ h))
    simp only [colorCharge,if_pos nonheavy,kept,head,oldNeutral]
  · have discard := unchanged_discard old R bits design a b xy.1 direct clear
    have here := (design.mem_candidates old bits (optionRawProjection bits) a xy.1).mpr (.inl direct)
    have exactDraw := raw_eq_of_not_affected old bits (optionRawProjection bits) _ _ a b xy.1
      (Finset.mem_union_left _ here) clear
    simp only [colorCharge,if_neg nonheavy,kept,head,discard,exactDraw]

def scaledHeadCharge (quota : Fin n → Nat) (y : Fin n) : Rat :=
  ∑ xc ∈ headSites old R bits y, ((D:Rat)/(quota xc.1:Rat)) *
    (sparseHeadCharge old R missing bits a xc.1 xc.2:Rat)

def scaledColorCharge (quota : Fin n → Nat) (root : Fin n) (c : Fin (D+1)) : Rat :=
  ∑ xy ∈ colorSites old R bits root c, ((D:Rat)/(quota xy.1:Rat)) *
    (colorCharge old R missing bits a xy.1 c xy.2:Rat)

theorem scaledHeadCharge_dominates (quota : Fin n → Nat) (owner : Fin n → Option B)
    (absent : ∀ x, old.IsMissing x (missing x)) (y : Fin n) :
    (D:Rat)*(initialTable old R missing bits owner a absent).quotaHeadLoad quota y ≤
      scaledHeadCharge old R missing bits a quota y := by
  have h := mul_le_mul_of_nonneg_left
    (quotaHeadLoad_le_sparseHeadCharge old R missing bits owner a absent quota y)
    (show (0:Rat)≤D by positivity)
  rw [Finset.mul_sum] at h
  refine h.trans_eq ?_
  unfold scaledHeadCharge
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem scaledColorCharge_dominates (quota : Fin n → Nat) (owner : Fin n → Option B)
    (absent : ∀ x, old.IsMissing x (missing x)) (root : Fin n) (c : Fin (D+1)) :
    (D:Rat)*(initialTable old R missing bits owner a absent).quotaConflictLoad quota
      (R.sourceGraph G) root c ≤ scaledColorCharge old R missing bits a quota root c := by
  have h := mul_le_mul_of_nonneg_left
    (quotaConflictLoad_le_colorCharge old R missing bits owner a absent quota root c)
    (show (0:Rat)≤D by positivity)
  rw [Finset.mul_sum] at h
  refine h.trans_eq ?_
  unfold scaledColorCharge
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem scaledCharge_weight (D : Nat) (quota : Nat) (Dpos : 0<D) (q : D≤10*quota) :
    0≤(D:Rat)/(quota:Rat) ∧ (D:Rat)/(quota:Rat)≤10 := by
  have quotaPos : (0:Rat)<quota := by exact_mod_cast (show 0<quota by omega)
  exact ⟨by positivity,(div_le_iff₀ quotaPos).mpr (by exact_mod_cast q)⟩

theorem scaledCharge_bound {X : Type*} (terms : Finset X) (source : X → Fin n)
    (term : X → Nat) (quota : Fin n → Nat) (Dpos : 0<D) (width : terms.card≤2*D)
    (qu : ∀ t ∈ terms, D≤10*quota (source t)) (qterm : ∀ t ∈ terms, term t≤3) :
    |∑ t ∈ terms, (D:Rat)/(quota (source t):Rat)*(term t:Rat)| ≤ (60*D:Nat) := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  calc
    _ ≤ ∑ _ ∈ terms, (30:Rat) := Finset.sum_le_sum fun t mt => by
      have wt := scaledCharge_weight D _ Dpos (qu t mt)
      have termBound : (term t:Rat)≤3 := by exact_mod_cast qterm t mt
      exact (mul_le_mul wt.2 termBound (by positivity)
        (by norm_num)).trans_eq (by norm_num)
    _ ≤ (60*D:Nat) := by
      have hw : (terms.card:Rat)≤2*D := by exact_mod_cast width
      simp
      push_cast
      linarith only [hw]

theorem scaledCharge_change {X : Type*} (design : ExposureDesign n D)
    (terms : Finset X) (source : X → Fin n) (reads : X → ProposalKey n D → Prop)
    (before after : X → Nat) (quota : Fin n → Nat) (Dpos : 0<D) (K J : Nat)
    (quotaLower : ∀ t ∈ terms, D≤10*quota (source t))
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card ≤ K)
    (goodA : design.Good old bits (optionRawProjection bits) (D*J) J a)
    (goodB : design.Good old bits (optionRawProjection bits) (D*J) J b)
    (injective : Set.InjOn source (terms : Set X))
    (occurrences : ∀ k, (terms.filter fun t => reads t k).card ≤ K+1)
    (aBounds : ∀ t ∈ terms, before t≤3) (bBounds : ∀ t ∈ terms, after t≤3)
    (keep : ∀ t ∈ terms, source t∉loadAffected old bits design a b ∪ affectedPriorities missing bits a b →
      (∀ k, reads t k → k ∉ loadAffectedKeys old bits design a b) → before t=after t) :
    |(∑ t ∈ terms, (D:Rat)/(quota (source t):Rat)*(before t:Rat))-
      (∑ t ∈ terms, (D:Rat)/(quota (source t):Rat)*(after t:Rat))| ≤
      (30*loadChangeCount K J:Nat)*hammingDistance a b := by
  let changes := changingTerms terms source reads
    (loadAffected old bits design a b ∪ affectedPriorities missing bits a b)
    (loadAffectedKeys old bits design a b)
  have hc := physicalChange_count old missing bits a b design terms source reads K J cap
    goodA.2 goodB.2 injective occurrences
  change changes.card ≤ _ at hc
  refine (weightedCharge_difference terms changes (changingTerms_subset terms source reads _ _)
    (fun t => (D:Rat)/(quota (source t):Rat)) before after 10 3
    (fun t ht => scaledCharge_weight D _ Dpos (quotaLower t ht)) aBounds bBounds ?_).trans ?_
  · intro t ht unchanged
    exact keep t ht (fun h => unchanged ((mem_changingTerms terms source reads _ _ t).mpr ⟨ht,.inl h⟩))
      (fun k hr hk => unchanged ((mem_changingTerms terms source reads _ _ t).mpr ⟨ht,.inr ⟨k,hk,hr⟩⟩))
  · rw [hammingDistance_eq_card]
    calc
      _ ≤ ((loadChangeCount K J*(changedCoordinates a b).card:Nat):Rat)*((3:Rat)*10) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
      _ = _ := by push_cast; ring

theorem scaledHeadCharge_change (quota : Fin n → Nat) (y : Fin n) (Dpos : 0<D) (K J : Nat)
    (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x)
    (cap : ∀ x c, ((neighbors G x).filter (fun z => missing z=c)).card ≤ K)
    (goodA : (headLoadDesign old R missing bits y).Good old bits (optionRawProjection bits) (D*J) J a)
    (goodB : (headLoadDesign old R missing bits y).Good old bits (optionRawProjection bits) (D*J) J b) :
    |scaledHeadCharge old R missing bits a quota y - scaledHeadCharge old R missing bits b quota y| ≤
      (30*loadChangeCount K J:Nat)*hammingDistance a b :=
  scaledCharge_change old missing bits a b _ (headSites old R bits y) Prod.fst (headReadKeys R missing)
    (fun t => sparseHeadCharge old R missing bits a t.1 t.2)
    (fun t => sparseHeadCharge old R missing bits b t.1 t.2) quota Dpos K J
    (fun t ht => quotaLower t.1 (Finset.mem_filter.mp ht).2.1) cap goodA goodB
    (headSites_source_injective old R bits y) (fun k => headReadKeys_multiplicity old R missing bits y k K cap)
    (fun t _ => (sparseHeadCharge_le_two old R missing bits a t.1 t.2).trans (by omega))
    (fun t _ => (sparseHeadCharge_le_two old R missing bits b t.1 t.2).trans (by omega))
    (unchanged_head_charge old R missing bits a b y)

theorem scaledColorCharge_change (quota : Fin n → Nat) (root : Fin n) (c : Fin (D+1))
    (Dpos : 0<D) (K J : Nat) (quotaLower : ∀ x ∈ R.sparse, D≤10*quota x)
    (cap : ∀ x label, ((neighbors G x).filter (fun z => missing z=label)).card ≤ K)
    (goodA : (colorLoadDesign old R missing bits root c).Good old bits (optionRawProjection bits) (D*J) J a)
    (goodB : (colorLoadDesign old R missing bits root c).Good old bits (optionRawProjection bits) (D*J) J b) :
    |scaledColorCharge old R missing bits a quota root c - scaledColorCharge old R missing bits b quota root c| ≤
      (30*loadChangeCount K J:Nat)*hammingDistance a b :=
  scaledCharge_change old missing bits a b _ (colorSites old R bits root c) Prod.fst (colorReadKeys R missing)
    (fun t => colorCharge old R missing bits a t.1 c t.2)
    (fun t => colorCharge old R missing bits b t.1 c t.2) quota Dpos K J
    (fun t ht => quotaLower t.1 (Finset.mem_filter.mp ht).2.1) cap goodA goodB
    (colorSites_source_injective old R bits root c) (fun k => colorReadKeys_multiplicity old R missing bits root c k K cap)
    (fun t _ => sparseColorCharge_le_three old R missing bits a t.1 c t.2)
    (fun t _ => sparseColorCharge_le_three old R missing bits b t.1 c t.2)
    (unchanged_color_charge old R missing bits a b root c)

end
end WeakTotalColoring.SparseStartup
