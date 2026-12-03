import WeakTotalColoringMathlib.SparseStartupRowExposure
import WeakTotalColoringMathlib.VirtualInfluence

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open AdaptiveExposure VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (x : Fin n) (a b : OptionSample G bits D M P)

set_option hygiene false in
local notation "takeRaw" => rowExposureRaw (G := G) (D := D) (M := M) (P := P) bits
set_option hygiene false in
local notation "des" => rowExposureDesign (G := G) missing bits x
set_option hygiene false in
local notation "ca" => (des).candidates old bits takeRaw a
set_option hygiene false in
local notation "cb" => (des).candidates old bits takeRaw b
set_option hygiene false in
local notation "dirty" => affectedCandidates old bits takeRaw ca cb a b
set_option hygiene false in
local notation "keys" => affectedKeys old bits takeRaw ca cb a b

theorem abs_card_sub_le_of_agrees_outside {I : Type*} [DecidableEq I] (A B bad : Finset I)
    (same : ∀ i, i ∉ bad → (i ∈ A ↔ i ∈ B)) :
    |(A.card : Rat)-(B.card : Rat)| ≤ (bad.card : Rat) := by
  have ab : A ⊆ B ∪ bad := by
    intro i hi
    by_cases hd : i ∈ bad
    · exact Finset.mem_union_right _ hd
    · exact Finset.mem_union_left _ ((same i hd).mp hi)
  have ba : B ⊆ A ∪ bad := by
    intro i hi
    by_cases hd : i ∈ bad
    · exact Finset.mem_union_right _ hd
    · exact Finset.mem_union_left _ ((same i hd).mpr hi)
  have first : (A.card : Rat) ≤ (B.card : Rat)+(bad.card : Rat) := by
    exact_mod_cast (Finset.card_le_card ab).trans (Finset.card_union_le B bad)
  have other : (B.card : Rat) ≤ (A.card : Rat)+(bad.card : Rat) := by
    exact_mod_cast (Finset.card_le_card ba).trans (Finset.card_union_le A bad)
  exact abs_le.mpr ⟨by linarith only [other],by linarith only [first]⟩

theorem row_unchangedHead (y : Fin n) (listed : y ∈ crossingHeads G bits x)
    (unchanged : Sum.inr y ∉ keys) (allowed : Fin n → Prop) :
    (∃ i, allowed i ∧ drawnHead bits i (rawOf bits a i) = y ∧ retainedAt old bits (rawOf bits a) i) ↔
      (∃ i, allowed i ∧ drawnHead bits i (rawOf bits b i) = y ∧ retainedAt old bits (rawOf bits b) i) := by
  have member : y ∈ (des).heads := List.mem_toFinset.mpr listed
  have sites (ω : OptionSample G bits D M P) (i : Fin n) (_ : allowed i)
      (found : Sum.inr y ∈ proposalKeys old bits takeRaw ω i) :
      i ∈ (des).candidates old bits takeRaw ω := by
    have eq : drawnHead bits i (takeRaw i (ω i)) = y := by simpa [proposalKeys,eq_comm] using found
    exact ((des).mem_candidates old bits takeRaw ω i).mpr (.inr (.inl (eq.symm ▸ member)))
  rw [show rawOf bits a = (fun i => (a i).1.1) from rfl,
    show rawOf bits b = (fun i => (b i).1.1) from rfl]
  simpa [proposalKeys,rowExposureRaw,eq_comm] using
    retainedWitness_eq_of_unaffected_key old bits takeRaw des a b (Sum.inr y) unchanged allowed sites

theorem row_unchangedQuiet (c : Fin (D+1)) (unchanged : Sum.inl c ∉ keys) :
    colorQuiet old bits x c a ↔ colorQuiet old bits x c b := by
  have sites (ω : OptionSample G bits D M P) (i : Fin n) (edge : G.Adj x i)
      (_ : Sum.inl c ∈ proposalKeys old bits takeRaw ω i) :
      i ∈ (des).candidates old bits takeRaw ω :=
    ((des).mem_candidates old bits takeRaw ω i).mpr
      (.inl (Finset.mem_union_left _ ((mem_neighbors G x i).mpr edge)))
  have records : (∃ i, G.Adj x i ∧ drawnColor old bits i (rawOf bits a i) = c ∧ retainedAt old bits (rawOf bits a) i) ↔
      (∃ i, G.Adj x i ∧ drawnColor old bits i (rawOf bits b i) = c ∧ retainedAt old bits (rawOf bits b) i) := by
    rw [show rawOf bits a = (fun i => (a i).1.1) from rfl,
      show rawOf bits b = (fun i => (b i).1.1) from rfl]
    simpa [proposalKeys,rowExposureRaw,eq_comm] using
      retainedWitness_eq_of_unaffected_key old bits takeRaw des a b (Sum.inl c) unchanged (G.Adj x) sites
  constructor
  · intro quiet i adj active same
    obtain ⟨j,edge,label,kept⟩ := records.mpr ⟨i,adj,same,active⟩
    exact quiet j edge kept label
  · intro quiet i adj active same
    obtain ⟨j,edge,label,kept⟩ := records.mp ⟨i,adj,same,active⟩
    exact quiet j edge kept label

def affectedOptionCells : Finset (Fin (D+1) × Fin n) :=
  (crossingOptionSites old bits x).filter fun e => Sum.inl e.1 ∈ keys ∨ Sum.inr e.2 ∈ keys

theorem affectedOptionCells_card_le :
    (affectedOptionCells old missing bits x a b).card ≤ 2*(keys).card := by
  let pool := crossingOptionSites old bits x
  let badColors := pool.filter fun e => Sum.inl e.1 ∈ keys
  let badHeads := pool.filter fun e => Sum.inr e.2 ∈ keys
  have cover : affectedOptionCells old missing bits x a b ⊆ badColors ∪ badHeads := by
    intro e h
    obtain ⟨cell,changed | changed⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨cell,changed⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨cell,changed⟩)
  have colors : badColors.card ≤ (keys).card := by
    refine Finset.card_le_card_of_injOn (fun e : Fin (D+1) × Fin n => (Sum.inl e.1 : ProposalKey n D))
      (s := badColors) (t := keys) (fun e he => (Finset.mem_filter.mp he).2) ?_
    intro e he f hf same
    have eq := Sum.inl.inj same
    have ce := ((mem_crossingOptionSites old bits x e).mp (Finset.mem_filter.mp he).1).1
    have cf := ((mem_crossingOptionSites old bits x f).mp (Finset.mem_filter.mp hf).1).1
    exact Prod.ext eq (old.headCell_unique_head (eq ▸ ce) cf)
  have heads : badHeads.card ≤ (keys).card := by
    refine Finset.card_le_card_of_injOn (fun e : Fin (D+1) × Fin n => (Sum.inr e.2 : ProposalKey n D))
      (s := badHeads) (t := keys) (fun e he => (Finset.mem_filter.mp he).2) ?_
    intro e he f hf same
    have eq := Sum.inr.inj same
    have ce := ((mem_crossingOptionSites old bits x e).mp (Finset.mem_filter.mp he).1).1
    have cf := ((mem_crossingOptionSites old bits x f).mp (Finset.mem_filter.mp hf).1).1
    obtain ⟨_,firstLabel⟩ := (eq ▸ ce : old.HeadCell x e.1 f.2)
    obtain ⟨_,otherLabel⟩ := cf
    exact Prod.ext (firstLabel.symm.trans otherLabel) eq
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  omega

theorem ordinaryOptions_affected_bound :
    |((ordinaryOptions old R bits owner a x).card : Rat)-(ordinaryOptions old R bits owner b x).card| ≤
      (2*(keys).card : Nat) := by
  refine (abs_card_sub_le_of_agrees_outside _ _ (affectedOptionCells old missing bits x a b) ?_).trans ?_
  · intro e outside
    rw [ordinaryOptions_mem,ordinaryOptions_mem]
    apply and_congr_right
    intro cell
    apply and_congr_right
    intro cross
    have site := (mem_crossingOptionSites old bits x e).mpr ⟨cell,cross⟩
    have color : Sum.inl e.1 ∉ keys := fun moved => outside (Finset.mem_filter.mpr ⟨site,.inl moved⟩)
    have head : Sum.inr e.2 ∉ keys := fun moved => outside (Finset.mem_filter.mpr ⟨site,.inr moved⟩)
    have listed := (mem_crossingHeads bits x e.2).mpr ⟨cell.1,cross⟩
    have free : headEmpty old bits e.2 a ↔ headEmpty old bits e.2 b := by
      simpa only [headEmpty,headUsed,true_and] using
        not_congr (row_unchangedHead old missing bits x a b e.2 listed head fun _ => True)
    exact and_congr (row_unchangedQuiet old missing bits x a b e.1 color) free
  · exact_mod_cast affectedOptionCells_card_le old missing bits x a b

theorem extraBeforeCoins_affected_bound :
    |((extraBeforeCoins old bits owner x a).card : Rat)-(extraBeforeCoins old bits owner x b).card| ≤
      (2*(keys).card : Nat) := by
  refine (abs_card_sub_le_of_agrees_outside _ _ (affectedOptionCells old missing bits x a b) ?_).trans ?_
  · intro e outside
    simp only [extraBeforeCoins,Finset.mem_filter]
    apply and_congr_right
    intro inExtra
    have site : e ∈ crossingOptionSites old bits x := (Finset.mem_filter.mp inExtra).1
    have cell := (mem_crossingOptionSites old bits x e).mp site
    have color : Sum.inl e.1 ∉ keys := fun moved => outside (Finset.mem_filter.mpr ⟨site,.inl moved⟩)
    have head : Sum.inr e.2 ∉ keys := fun moved => outside (Finset.mem_filter.mpr ⟨site,.inr moved⟩)
    have listed := (mem_crossingHeads bits x e.2).mpr ⟨cell.1.1,cell.2⟩
    have inside : WithinBlockRequest old bits owner a e.2 ↔ WithinBlockRequest old bits owner b e.2 := by
      unfold WithinBlockRequest
      apply exists_congr
      intro block
      have both := row_unchangedHead old missing bits x a b e.2 listed head (fun i => owner i = some block)
      constructor
      · rintro ⟨i,ih,source,toHead,kept⟩
        obtain ⟨j,source',toHead',kept'⟩ := both.mp ⟨i,source,toHead,kept⟩
        exact ⟨j,ih,source',toHead',kept'⟩
      · rintro ⟨i,ih,source,toHead,kept⟩
        obtain ⟨j,source',toHead',kept'⟩ := both.mpr ⟨i,source,toHead,kept⟩
        exact ⟨j,ih,source',toHead',kept'⟩
    exact and_congr inside (row_unchangedQuiet old missing bits x a b e.1 color)
  · exact_mod_cast affectedOptionCells_card_le old missing bits x a b

end
end WeakTotalColoring.SparseStartup
