import WeakTotalColoringMathlib.SparseStartupLists

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (owner : Fin n → Option B)
    (ω : (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x)
    (absent : ∀ x, old.IsMissing x (missing x))

local notation "raw" => rawOf bits ω
local notation "early" => startupSelection old R missing bits ω absent
local notation "candidate" => rowCandidates old R missing bits owner ω absent

def virtualOptions (x : Fin n) : Finset (Fin (D+1) × Fin n) :=
  Finset.univ.filter fun option =>
    old.HeadCell x option.1 option.2 ∧ bits x ≠ bits option.2 ∧ NoRetainedNeighbor old bits ω x option.1 ∧
      (¬ headUsed old bits raw option.2 ∨ ExtraOption old R bits owner ω x option.1 option.2)

def ordinaryOptions (x : Fin n) : Finset (Fin (D+1) × Fin n) :=
  (virtualOptions old R bits owner ω x).filter fun option => ¬ headUsed old bits raw option.2

def extraOptions (x : Fin n) : Finset (Fin (D+1) × Fin n) :=
  (virtualOptions old R bits owner ω x).filter fun option => headUsed old bits raw option.2

theorem ordinaryOptions_mem (x : Fin n) (e : Fin (D+1) × Fin n) :
    e ∈ ordinaryOptions old R bits owner ω x ↔
      old.HeadCell x e.1 e.2 ∧ bits x ≠ bits e.2 ∧ NoRetainedNeighbor old bits ω x e.1 ∧
        ¬ headUsed old bits raw e.2 := by
  constructor
  · intro h
    obtain ⟨hVirtual,hNo⟩ := Finset.mem_filter.mp h
    obtain ⟨cell,cross,neighbor,_⟩ := (Finset.mem_filter.mp hVirtual).2
    exact ⟨cell,cross,neighbor,hNo⟩
  · rintro ⟨cell,cross,neighbor,free⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,cell,cross,neighbor,.inl free⟩,free⟩

theorem extraOptions_mem (x : Fin n) (e : Fin (D+1) × Fin n) :
    e ∈ extraOptions old R bits owner ω x ↔
      old.HeadCell x e.1 e.2 ∧ bits x ≠ bits e.2 ∧ NoRetainedNeighbor old bits ω x e.1 ∧
        ExtraOption old R bits owner ω x e.1 e.2 := by
  constructor
  · intro h
    obtain ⟨hVirtual,hUsed⟩ := Finset.mem_filter.mp h
    obtain ⟨cell,cross,neighbor,test⟩ := (Finset.mem_filter.mp hVirtual).2
    exact ⟨cell,cross,neighbor,test.resolve_left (fun free => free hUsed)⟩
  · rintro ⟨cell,cross,neighbor,extra⟩
    obtain ⟨b,u,hy,hu,req,kept⟩ := extra.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,cell,cross,neighbor,.inr extra⟩,u,req,kept⟩

theorem virtualOptions_card_eq (x : Fin n) :
    (virtualOptions old R bits owner ω x).card =
      (ordinaryOptions old R bits owner ω x).card + (extraOptions old R bits owner ω x).card := by
  have union : ordinaryOptions old R bits owner ω x ∪ extraOptions old R bits owner ω x =
      virtualOptions old R bits owner ω x := by
    ext e
    simp only [Finset.mem_union,ordinaryOptions,extraOptions,Finset.mem_filter]
    tauto
  have disjoint : Disjoint (ordinaryOptions old R bits owner ω x) (extraOptions old R bits owner ω x) := by
    refine Finset.disjoint_left.mpr (fun e ho he => ?_)
    exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp he).2
  rw [← union,Finset.card_union_of_disjoint disjoint]

/-- Only assigned artificial neighbors can suppress these colors. -/
def artificialColors (x : Fin n) : Finset (Fin (D+1)) :=
  (R.artificialNeighbors (G := G) x).biUnion (fun y => ((early).colors.color y).toList.toFinset)

theorem artificialColors_card_le (x : Fin n) : (artificialColors old R missing bits ω absent x).card ≤
    (R.artificialNeighbors (G := G) x).card := by
  calc
    _ ≤ ∑ y ∈ R.artificialNeighbors (G := G) x, ((early).colors.color y).toList.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ R.artificialNeighbors (G := G) x, 1 := by
      apply Finset.sum_le_sum
      intro y _
      cases eq : (early).colors.color y <;> simp [eq]
    _ = _ := by simp

/-- A retained neighbor of an original edge is excluded by the virtual
test already. Count only neutral choices with a color occurring in the
specified potential list. -/
def neutralBlockers (x : Fin n) (potential : Finset (Fin (D+1) × Fin n)) : Finset (Fin n) :=
  (neighbors G x).filter fun y => assignedNeutral old R missing bits y ω = true ∧
    ∃ head, (missing y,head) ∈ potential

theorem virtual_list_loss_le (x : Fin n) (potential : Finset (Fin (D+1) × Fin n))
    (pre : potential ⊆ virtualOptions old R bits owner ω x)
    (isSparse : x ∈ R.sparse) (openRow : ¬ (early).Domain x) :
    potential.card ≤ (candidate x).card + (R.forbidden x).card +
      (R.artificialNeighbors (G := G) x).card + (neutralBlockers old R missing bits ω x potential).card := by
  let lost := potential \ candidate x
  let artificial := artificialColors old R missing bits ω absent x
  let neutral := (neutralBlockers old R missing bits ω x potential).image missing
  have colorMem : ∀ e ∈ lost, e.1 ∈ R.forbidden x ∪ artificial ∪ neutral := by
    intro e he
    obtain ⟨inList,notAvailable⟩ := Finset.mem_sdiff.mp he
    obtain ⟨cell,cross,neighbor,branch⟩ := (Finset.mem_filter.mp (pre inList)).2
    by_cases forbidden : e.1 ∈ R.forbidden x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ forbidden)
    have loses : ∃ y, (R.augmented G).Adj y x ∧ (early).colors.color y = some e.1 := by
      by_contra notLoses
      apply notAvailable
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,isSparse,openRow,cell,cross,forbidden,fun y hy hc => notLoses ⟨y,hy,hc⟩,neighbor,branch⟩
    obtain ⟨y,edge,color⟩ := loses
    rcases (R.augmented_adj_iff y x).mp edge with near | artificialEdge
    · have hc := (selection_color_iff old R missing (proposalsOf old bits raw)
        (fun v w => earlierDraw bits (raw v) (raw w)) (fun v => (ω v).2.1) (fun v => (ω v).1.2) absent
        (proposalsOf_noTie old bits raw) y e.1).mp color
      rcases hc with ⟨kept,eq⟩ | ⟨activated,eq⟩
      · exact (neighbor y (G.adj_symm near) kept.2 eq).elim
      · have active := (assignedNeutral_eq_true old R missing bits y ω).mpr activated
        have yMem : y ∈ neutralBlockers old R missing bits ω x potential :=
          Finset.mem_filter.mpr ⟨(mem_neighbors G x y).mpr (G.adj_symm near),active,e.2,by
            have cellEq : (missing y,e.2) = e := Prod.ext eq rfl
            exact cellEq ▸ inList⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,yMem,eq⟩)
    · have artNear : y ∈ R.artificialNeighbors (G := G) x := by
        have symm := R.artificial_symm artificialEdge
        exact Finset.mem_filter.mpr ⟨symm.2.1,symm⟩
      have artColor : e.1 ∈ artificial :=
        Finset.mem_biUnion.mpr ⟨y,artNear,by simp [color]⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ artColor)
  have hInj : Set.InjOn Prod.fst (lost : Set (Fin (D+1) × Fin n)) := by
    intro e he f hf same
    have ep := ((Finset.mem_filter.mp (pre (Finset.mem_sdiff.mp he).1)).2).1
    have fp := ((Finset.mem_filter.mp (pre (Finset.mem_sdiff.mp hf).1)).2).1
    exact Prod.ext same (old.headCell_unique_head (same ▸ ep) fp)
  have deleted : lost.card ≤ (R.forbidden x).card + (R.artificialNeighbors (G := G) x).card +
      (neutralBlockers old R missing bits ω x potential).card :=
    (Finset.card_le_card_of_injOn Prod.fst colorMem hInj).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (artificialColors_card_le old R missing bits ω absent x) _)) Finset.card_image_le))
  have partition : potential.card ≤ (candidate x).card + lost.card := by
    have subset : potential ⊆ candidate x ∪ lost := by
      intro e he
      by_cases kept : e ∈ candidate x
      · exact Finset.mem_union_left _ kept
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,kept⟩)
    exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  omega

theorem startup_row_count_lb (x : Fin n) (isSparse : x ∈ R.sparse) (openRow : ¬ (early).Domain x) :
    (ordinaryOptions old R bits owner ω x).card + (extraOptions old R bits owner ω x).card ≤
      ((initialTable old R missing bits owner ω absent).row x).length +
      (R.forbidden x).card + (R.artificialNeighbors (G := G) x).card +
      (neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card +
      (neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card := by
  have enlarge : (neutralBlockers old R missing bits ω x (virtualOptions old R bits owner ω x)).card ≤
      (neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card +
      (neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card := by
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro v hv
    obtain ⟨near,active,head,h⟩ := Finset.mem_filter.mp hv
    by_cases used : headUsed old bits raw head
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨near,active,head,Finset.mem_filter.mpr ⟨h,used⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨near,active,head,Finset.mem_filter.mpr ⟨h,used⟩⟩)
  have loss := virtual_list_loss_le old R missing bits owner ω absent x _ (fun _ h => h) isSparse openRow
  rw [virtualOptions_card_eq] at loss
  rw [initialTable_row_length_eq]
  omega

end
end WeakTotalColoring.SparseStartup
