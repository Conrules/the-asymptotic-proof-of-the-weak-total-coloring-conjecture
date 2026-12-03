import WeakTotalColoringMathlib.SparseStartupRowMeans
import WeakTotalColoringMathlib.VirtualExposureCore
import WeakTotalColoringMathlib.GraphFinsets

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open AdaptiveExposure VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)

def sameMissingNeighbors (u : Fin n) :=
  (neighbors G u).filter (fun z => missing z = missing u)

/-- The row exposure starts with its neighbors and the priority
neighbors of its possible neutral blockers. Its other questions are
head nominations and proposals of a specified missing color. -/
def rowExposureDesign (x : Fin n) : ExposureDesign n D where
  direct := neighbors G x ∪ (neighbors G x).biUnion (sameMissingNeighbors (G := G) missing)
  heads := (crossingHeads G bits x).toFinset
  colors := (neighbors G x).image (fun u => (u,missing u))

abbrev rowExposureRaw (u : Fin n)
    (a : StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) u) : RawDraw G bits M u :=
  a.1.1

set_option hygiene false in
local notation "takeRaw" => rowExposureRaw (G := G) (bits := bits) (D := D) (M := M) (P := P)

theorem rowExposure_direct_card_le (x : Fin n) (regular : G.Regular D) {K : Nat}
    (missingCap : ∀ u, (sameMissingNeighbors (G := G) missing u).card ≤ K) :
    (rowExposureDesign (G := G) missing bits x).direct.card ≤ (K+1)*D := by
  change (neighbors G x ∪ (neighbors G x).biUnion (sameMissingNeighbors (G := G) missing)).card ≤ _
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    (Finset.card_biUnion_le_card_mul _ _ K (fun u _ => missingCap u)) _ |>.trans ?_)
  rw [neighbors_card,regular x,Nat.add_mul,one_mul,Nat.mul_comm K,Nat.add_comm]

theorem rowExposure_heads_card_le (x : Fin n) (regular : G.Regular D) :
    (rowExposureDesign (G := G) missing bits x).heads.card ≤ D := by
  change (crossingHeads G bits x).toFinset.card ≤ _
  exact (List.toFinset_card_le _).trans (List.filter_sublist.length_le.trans (regular x).le)

theorem rowExposure_colors_card_le (x : Fin n) (regular : G.Regular D) :
    (rowExposureDesign (G := G) missing bits x).colors.card ≤ D := by
  exact Finset.card_image_le.trans ((neighbors_card G x).trans_le (regular x).le)

variable (x : Fin n) (a b : OptionSample G bits D M P)
set_option hygiene false in
local notation "design" => rowExposureDesign (G := G) missing bits x
variable (first : (design).PrimaryAgreement old bits takeRaw a b)
variable (second : (design).SecondaryAgreement old bits takeRaw a b)

include first in
theorem rowExposure_read_direct (u : Fin n) (listed : u ∈ (design).direct) : b u = a u :=
  (design).primary_read old bits takeRaw a b first u (((design).mem_candidates old bits takeRaw a u).mpr (.inl listed))

include first second in
theorem rowExposure_quiet (u : Fin n) (c : Fin (D+1))
    (listed : (u,c) ∈ (design).colors ∨ ∀ z, G.Adj u z → z ∈ (design).direct) :
    colorQuiet old bits u c b ↔ colorQuiet old bits u c a := by
  have compared := (design).colorRequest_agrees old bits takeRaw a b first second u c listed
  constructor
  · intro quiet z adj kept same
    obtain ⟨w,edge,label,active⟩ := compared.mpr ⟨z,adj,same,kept⟩
    exact quiet w edge active label
  · intro quiet z adj kept same
    obtain ⟨w,edge,label,active⟩ := compared.mp ⟨z,adj,same,kept⟩
    exact quiet w edge active label

include first second in
theorem rowExposure_empty (y : Fin n) (listed : y ∈ crossingHeads G bits x) :
    headEmpty old bits y b ↔ headEmpty old bits y a := by
  have read : y ∈ (design).heads := List.mem_toFinset.mpr listed
  have agrees := not_congr ((design).headRequest_agrees old bits takeRaw a b first second y read fun _ => True)
  have rawa : (fun i => takeRaw i (a i)) = rawOf bits a := rfl
  have rawb : (fun i => takeRaw i (b i)) = rawOf bits b := rfl
  rw [rawa,rawb] at agrees
  simpa only [headEmpty,headUsed,true_and,rowExposureRaw,rawOf] using agrees

include first second in
theorem rowExposure_internal (y : Fin n) (listed : y ∈ crossingHeads G bits x) :
    WithinBlockRequest old bits owner b y ↔ WithinBlockRequest old bits owner a y := by
  have read : y ∈ (design).heads := List.mem_toFinset.mpr listed
  constructor
  · rintro ⟨d,u,head,source,wants,active⟩
    obtain ⟨v,source,request,kept⟩ :=
      ((design).headRequest_agrees old bits takeRaw a b first second y read (fun i => owner i = some d)).mp
        ⟨u,source,wants,active⟩
    exact ⟨d,v,head,source,request,kept⟩
  · rintro ⟨d,u,head,source,wants,active⟩
    obtain ⟨v,source,request,kept⟩ :=
      ((design).headRequest_agrees old bits takeRaw a b first second y read (fun i => owner i = some d)).mpr
        ⟨u,source,wants,active⟩
    exact ⟨d,v,head,source,request,kept⟩

include first second in
theorem rowExposure_neutral (u : Fin n) (neighbor : u ∈ neighbors G x) :
    neutralUsed old R missing bits u b ↔ neutralUsed old R missing bits u a := by
  have direct : u ∈ (design).direct := Finset.mem_union_left _ neighbor
  have sameU := rowExposure_read_direct old missing bits x a b first u direct
  have kept := (design).retention_agrees old bits takeRaw a b first second u
    (((design).mem_candidates old bits takeRaw a u).mpr (.inl direct))
  have quiet := rowExposure_quiet old missing bits x a b first second u (missing u)
    (.inl (Finset.mem_image.mpr ⟨u,neighbor,rfl⟩))
  have priorities : NeutralFirst (G := G) missing (fun v => (b v).2.1) u ↔
      NeutralFirst (G := G) missing (fun v => (a v).2.1) u := by
    have equal (v : Fin n) (adj : G.Adj u v) (same : missing u = missing v) :
        b v = a v := by
      apply rowExposure_read_direct old missing bits x a b first v
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u,neighbor,Finset.mem_filter.mpr ⟨(mem_neighbors G u v).mpr adj,same.symm⟩⟩)
    constructor
    · intro h v adj same
      simpa only [sameU,equal v adj same] using h v adj same
    · intro h v adj same
      simpa only [sameU,equal v adj same] using h v adj same
  unfold neutralUsed
  rw [assignedNeutral_eq_true,assignedNeutral_eq_true]
  change ((u ∈ R.sparse ∧ R.heavyBlocks u = ∅ ∧ ¬ retainedAt old bits (rawOf bits b) u ∧
      colorQuiet old bits u (missing u) b) ∧ _ ∧ (b u).1.2 = true) ↔
    ((u ∈ R.sparse ∧ R.heavyBlocks u = ∅ ∧ ¬ retainedAt old bits (rawOf bits a) u ∧
      colorQuiet old bits u (missing u) a) ∧ _ ∧ (a u).1.2 = true)
  exact and_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr (not_congr kept) quiet)
    (and_congr priorities (by rw [sameU]))

def extraBeforeCoins (x : Fin n) (ω : OptionSample G bits D M P) : Finset (Fin (D+1) × Fin n) :=
  (extraOptionSites old bits owner x).filter fun e =>
    WithinBlockRequest old bits owner ω e.2 ∧ colorQuiet old bits x e.1 ω

def extraNeutralBeforeCoins (x : Fin n) (ω : OptionSample G bits D M P) : Finset (Fin n) :=
  (neighbors G x).filter (fun u => neutralUsed old R missing bits u ω)

theorem extraOptions_filter_coins (x : Fin n) (ω : OptionSample G bits D M P)
    (heavy : (R.heavyBlocks x).Nonempty) :
    extraOptions old R bits owner ω x =
      (extraBeforeCoins old bits owner x ω).filter (fun e => (ω x).2.2 e.1 = true) := by
  ext e
  rw [extraOptions_mem,Finset.mem_filter,extraBeforeCoins,Finset.mem_filter,
    extraOptionSites,Finset.mem_filter,mem_crossingOptionSites]
  have inside (h : WithinBlockRequest old bits owner ω e.2) : ∃ d, owner e.2 = some d := by
    obtain ⟨d,_,eq,_,_,_⟩ := h
    exact ⟨d,eq⟩
  simp only [ExtraOption,heavy,true_and,colorQuiet]
  tauto

theorem extraNeutralCharge_filter_coins (x : Fin n) (ω : OptionSample G bits D M P) :
    extraNeutralCharge old R missing bits x ω =
      ((extraNeutralBeforeCoins old R missing bits x ω).filter (fun u => (ω x).2.2 (missing u) = true)).card := by
  unfold extraNeutralCharge extraNeutralBeforeCoins
  congr 1
  ext u
  simp only [Finset.mem_filter]
  tauto

include first second in
theorem rowExposure_ordinary :
    ordinaryOptions old R bits owner b x = ordinaryOptions old R bits owner a x := by
  ext e
  rw [ordinaryOptions_mem,ordinaryOptions_mem]
  apply and_congr_right
  intro cell
  apply and_congr_right
  intro cut
  have quiet := rowExposure_quiet old missing bits x a b first second x e.1
    (.inr fun v adj => Finset.mem_union_left _ ((mem_neighbors G x v).mpr adj))
  have free := rowExposure_empty old missing bits x a b first second e.2
    ((mem_crossingHeads bits x e.2).mpr ⟨cell.1,cut⟩)
  exact and_congr quiet free

include first second in
theorem rowExposure_extra :
    extraBeforeCoins old bits owner x b = extraBeforeCoins old bits owner x a := by
  ext e
  simp only [extraBeforeCoins,Finset.mem_filter]
  apply and_congr_right
  intro listed
  obtain ⟨site,_⟩ := Finset.mem_filter.mp listed
  obtain ⟨cell,cut⟩ := (mem_crossingOptionSites old bits x e).mp site
  have quiet := rowExposure_quiet old missing bits x a b first second x e.1
    (.inr fun v adj => Finset.mem_union_left _ ((mem_neighbors G x v).mpr adj))
  have inside := rowExposure_internal old missing bits owner x a b first second e.2
    ((mem_crossingHeads bits x e.2).mpr ⟨cell.1,cut⟩)
  exact and_congr inside quiet

include first second in
theorem rowExposure_ordinaryNeutral :
    ordinaryNeutralCharge old R missing bits x b = ordinaryNeutralCharge old R missing bits x a := by
  unfold ordinaryNeutralCharge
  congr 1
  ext e
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro listed
  obtain ⟨near,cell,cut⟩ := Finset.mem_filter.mp listed
  have used := rowExposure_neutral old R missing bits x a b first second e.1 (Finset.mem_product.mp near).1
  have free := rowExposure_empty old missing bits x a b first second e.2
    ((mem_crossingHeads bits x e.2).mpr ⟨cell.1,cut⟩)
  exact and_congr used free

include first second in
theorem rowExposure_extraNeutral :
    extraNeutralBeforeCoins old R missing bits x b = extraNeutralBeforeCoins old R missing bits x a := by
  ext u
  simp only [extraNeutralBeforeCoins,Finset.mem_filter]
  exact and_congr_right (fun near => rowExposure_neutral old R missing bits x a b first second u near)

end
end WeakTotalColoring.SparseStartup
