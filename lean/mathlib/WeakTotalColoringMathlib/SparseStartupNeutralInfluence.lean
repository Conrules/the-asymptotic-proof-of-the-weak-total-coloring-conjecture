import WeakTotalColoringMathlib.SparseStartupRowInfluence

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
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

def affectedNeutralRoots : Finset (Fin n) :=
  (dirty ∪ (changedCoordinates a b).biUnion (sameMissingNeighbors (G := G) missing)) ∪
    (dirty).biUnion fun v => (neighbors G v).filter (fun u => missing u = drawnColor old bits v (rawOf bits a v)) ∪
      (neighbors G v).filter (fun u => missing u = drawnColor old bits v (rawOf bits b v))

theorem affectedNeutralRoots_card_le (K : Nat)
    (cap : ∀ z c, ((neighbors G z).filter (fun u => missing u = c)).card ≤ K) :
    (affectedNeutralRoots old missing bits x a b).card ≤
      (1+2*K)*(dirty).card+K*(changedCoordinates a b).card := by
  have priority := Finset.card_biUnion_le_card_mul (changedCoordinates a b)
    (sameMissingNeighbors (G := G) missing) K (fun z _ => cap z (missing z))
  have color := Finset.card_biUnion_le_card_mul (dirty)
    (fun v => (neighbors G v).filter (fun u => missing u = drawnColor old bits v (rawOf bits a v)) ∪
      (neighbors G v).filter (fun u => missing u = drawnColor old bits v (rawOf bits b v))) (2*K)
    (fun v _ => (Finset.card_union_le _ _).trans ((Nat.add_le_add (cap v _) (cap v _)).trans (by omega)))
  unfold affectedNeutralRoots
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl priority)) color |>.trans ?_)
  ring_nf
  omega

theorem row_unchangedNeutral (u : Fin n) (near : u ∈ neighbors G x)
    (outside : u ∉ affectedNeutralRoots old missing bits x a b) :
    neutralUsed old R missing bits u a ↔ neutralUsed old R missing bits u b := by
  have notDirty : u ∉ dirty :=
    fun h => outside (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have chosen : u ∈ ca ∪ cb :=
    Finset.mem_union_left _ (((des).mem_candidates old bits takeRaw a u).mpr
      (.inl (Finset.mem_union_left _ near)))
  have source := raw_eq_of_not_affected old bits takeRaw ca cb a b u chosen notDirty
  have retention := retention_eq_of_not_affected old bits takeRaw ca cb a b u chosen notDirty
  have priorities : NeutralFirst (G := G) missing (fun v => (a v).2.1) u ↔
      NeutralFirst (G := G) missing (fun v => (b v).2.1) u := by
    have same (v : Fin n) (adj : G.Adj u v) (eq : missing u = missing v) : a v = b v := by
      by_contra edit
      have changed : v ∈ changedCoordinates a b := by
        simp only [changedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and]
        exact edit
      exact outside (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v,changed,
          Finset.mem_filter.mpr ⟨(mem_neighbors G v u).mpr (G.adj_symm adj),eq⟩⟩)))
    constructor
    · intro h v adj eq
      simpa only [source,same v adj eq] using h v adj eq
    · intro h v adj eq
      simpa only [← source,← same v adj eq] using h v adj eq
  have checked : (u,missing u) ∈ (des).colors := Finset.mem_image.mpr ⟨u,near,rfl⟩
  have quiet : colorQuiet old bits u (missing u) a ↔ colorQuiet old bits u (missing u) b := by
    have inScope (ω : OptionSample G bits D M P) (v : Fin n) (adj : G.Adj u v)
        (label : drawnColor old bits v (rawOf bits ω v) = missing u) :
        v ∈ (des).candidates old bits takeRaw ω :=
      ((des).mem_candidates old bits takeRaw ω v).mpr (.inr (.inr ⟨(u,missing u),checked,adj,label⟩))
    have nearV (v : Fin n) (adj : G.Adj u v) : u ∈ neighbors G v :=
      (mem_neighbors G v u).mpr (G.adj_symm adj)
    constructor
    · intro no v adj kept label
      have good : v ∈ ca ∪ cb := Finset.mem_union_right _ (inScope b v adj label)
      have away : v ∉ dirty := fun h => outside (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨nearV v adj,label.symm⟩)⟩))
      have agree := raw_eq_of_not_affected old bits takeRaw ca cb a b v good away
      have sameLabel : drawnColor old bits v (rawOf bits a v) = missing u := by
        change drawnColor old bits v (a v).1.1 = _
        rw [agree]
        exact label
      exact no v adj ((retention_eq_of_not_affected old bits takeRaw ca cb a b v good away).mpr kept) sameLabel
    · intro no v adj kept label
      have good : v ∈ ca ∪ cb := Finset.mem_union_left _ (inScope a v adj label)
      have away : v ∉ dirty := fun h => outside (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨nearV v adj,label.symm⟩)⟩))
      have agree := raw_eq_of_not_affected old bits takeRaw ca cb a b v good away
      have sameLabel : drawnColor old bits v (rawOf bits b v) = missing u := by
        change drawnColor old bits v (b v).1.1 = _
        rw [← agree]
        exact label
      exact no v adj ((retention_eq_of_not_affected old bits takeRaw ca cb a b v good away).mp kept) sameLabel
  unfold neutralUsed
  rw [assignedNeutral_eq_true,assignedNeutral_eq_true]
  change ((u ∈ R.sparse ∧ R.heavyBlocks u = ∅ ∧ ¬ retainedAt old bits (rawOf bits a) u ∧
      colorQuiet old bits u (missing u) a) ∧ _ ∧ (a u).1.2 = true) ↔
    ((u ∈ R.sparse ∧ R.heavyBlocks u = ∅ ∧ ¬ retainedAt old bits (rawOf bits b) u ∧
      colorQuiet old bits u (missing u) b) ∧ _ ∧ (b u).1.2 = true)
  exact and_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr (not_congr retention) quiet)
    (and_congr priorities (by rw [source]))

theorem extraNeutralBeforeCoins_affected_bound :
    |((extraNeutralBeforeCoins old R missing bits x a).card : Rat)-
      (extraNeutralBeforeCoins old R missing bits x b).card| ≤
      ((affectedNeutralRoots old missing bits x a b).card : Rat) := by
  apply abs_card_sub_le_of_agrees_outside
  intro u absent
  simp only [extraNeutralBeforeCoins,Finset.mem_filter]
  exact and_congr_right (fun near => row_unchangedNeutral old R missing bits x a b u near absent)

private theorem neutralSites_fst_inj :
    Set.InjOn Prod.fst (neutralOptionSites old missing bits x : Set (Fin n × Fin n)) := by
  rintro ⟨u,y⟩ he ⟨_,z⟩ hf (rfl : u = _)
  exact Prod.ext rfl (old.headCell_unique_head (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp hf).2.1)

def neutralHeadFiber (k : ProposalKey n D) : Finset (Fin n × Fin n) :=
  match k with
  | .inl _ => ∅
  | .inr y => (neutralOptionSites old missing bits x).filter (fun e => e.2 = y)

theorem neutralHeadFiber_card_le (K : Nat) (k : ProposalKey n D)
    (cap : ∀ c, ((neighbors G x).filter (fun u => missing u = c)).card ≤ K) :
    (neutralHeadFiber old missing bits x k).card ≤ K := by
  cases k with
  | inl _ => simp [neutralHeadFiber]
  | inr y =>
    let fiber := (neutralOptionSites old missing bits x).filter (fun e => e.2 = y)
    change fiber.card ≤ K
    by_cases nonempty : fiber.Nonempty
    · obtain ⟨e,he⟩ := nonempty
      have eCell : old.HeadCell x (missing e.1) y := (Finset.mem_filter.mp he).2 ▸
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      refine (Finset.card_le_card_of_injOn Prod.fst ?_ ((neutralSites_fst_inj old missing bits x).mono
        (fun _ hf => (Finset.mem_filter.mp hf).1))).trans (cap (missing e.1))
      intro f hf
      obtain ⟨inside,hit⟩ := Finset.mem_filter.mp hf
      obtain ⟨near,cell,_⟩ := Finset.mem_filter.mp inside
      obtain ⟨_,firstLabel⟩ := (hit ▸ cell : old.HeadCell x (missing f.1) y)
      obtain ⟨_,otherLabel⟩ := eCell
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp near).1,firstLabel.symm.trans otherLabel⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
      exact Nat.zero_le _

theorem ordinaryNeutralCharge_affected_bound (K : Nat)
    (cap : ∀ c, ((neighbors G x).filter (fun u => missing u = c)).card ≤ K) :
    |(ordinaryNeutralCharge old R missing bits x a : Rat)-ordinaryNeutralCharge old R missing bits x b| ≤
      ((affectedNeutralRoots old missing bits x a b).card+(keys).card*K : Nat) := by
  let roots := (neutralOptionSites old missing bits x).filter
    (fun e => e.1 ∈ affectedNeutralRoots old missing bits x a b)
  let heads := (keys).biUnion (neutralHeadFiber old missing bits x)
  change |(((neutralOptionSites old missing bits x).filter
      (fun e => neutralUsed old R missing bits e.1 a ∧ headEmpty old bits e.2 a)).card : Rat) -
    ((neutralOptionSites old missing bits x).filter
      (fun e => neutralUsed old R missing bits e.1 b ∧ headEmpty old bits e.2 b)).card| ≤ _
  refine (abs_card_sub_le_of_agrees_outside _ _ (roots ∪ heads) ?_).trans ?_
  · intro e absent
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro listed
    obtain ⟨near,cell,cut⟩ := Finset.mem_filter.mp listed
    have root : e.1 ∉ affectedNeutralRoots old missing bits x a b :=
      fun h => absent (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨listed,h⟩))
    have head : Sum.inr e.2 ∉ keys := fun h => absent (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_,h,Finset.mem_filter.mpr ⟨listed,rfl⟩⟩))
    have headListed := (mem_crossingHeads bits x e.2).mpr ⟨cell.1,cut⟩
    have free : headEmpty old bits e.2 a ↔ headEmpty old bits e.2 b := by
      simpa only [headEmpty,headUsed,true_and] using
        not_congr (row_unchangedHead old missing bits x a b e.2 headListed head fun _ => True)
    exact and_congr (row_unchangedNeutral old R missing bits x a b e.1 (Finset.mem_product.mp near).1 root) free
  · have countRoots : roots.card ≤ (affectedNeutralRoots old missing bits x a b).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun e he => (Finset.mem_filter.mp he).2)
        ((neutralSites_fst_inj old missing bits x).mono (fun _ he => (Finset.mem_filter.mp he).1))
    have countHeads := Finset.card_biUnion_le_card_mul (keys) (neutralHeadFiber old missing bits x) K
      (fun k _ => neutralHeadFiber_card_le old missing bits x K k cap)
    exact_mod_cast (Finset.card_union_le roots heads).trans (Nat.add_le_add countRoots countHeads)

end
end WeakTotalColoring.SparseStartup
