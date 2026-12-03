import WeakTotalColoringMathlib.SparseStartupLists
import WeakTotalColoringMathlib.VirtualLocality

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open VirtualColoring PointChoices GraphFinsets

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)

abbrev OptionSample (G : Graph (Fin n)) (bits : Fin n → Bool) (D M P : ℕ) :=
  (x : Fin n) → StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) x

variable (a b : OptionSample G bits D M P)

local notation "J" => R.augmented G
local notation "rawA" => rawOf bits a
local notation "rawB" => rawOf bits b
local notation "proposalA" => proposalsOf old bits (rawOf bits a)
local notation "proposalB" => proposalsOf old bits (rawOf bits b)
local notation "timeA" => (fun v w => earlierDraw bits (rawOf bits a v) (rawOf bits a w))
local notation "timeB" => (fun v w => earlierDraw bits (rawOf bits b v) (rawOf bits b w))

private theorem edge_augmented {x y : Fin n} (adj : G.Adj x y) : (J).Adj x y :=
  (R.augmented_adj_iff x y).mpr (.inl adj)

private theorem raw_eq (x : Fin n) (eq : a x = b x) : rawA x = rawB x := congrArg (fun r => r.1.1) eq

private theorem proposed_color_eq (x : Fin n) (eq : a x = b x) :
    (proposalA).color x = (proposalB).color x := congrArg (drawnColor old bits x) (raw_eq bits a b x eq)

theorem keepVirtual_iff_of_agrees (x : Fin n) (agree : ∀ y ∈ ball J 2 x, a y = b y) :
    R.KeepVirtual old proposalA timeA x ↔ R.KeepVirtual old proposalB timeB x := by
  have colorEq := proposed_color_eq old bits a b x (agree x (self_mem_ball J 2 x))
  change (R.KeepRaw old proposalA x ∧ retainedAt old bits rawA x) ↔
    (R.KeepRaw old proposalB x ∧ retainedAt old bits rawB x)
  apply and_congr _ (retainedAt_iff_of_agrees old bits J (edge_augmented (G := G) R) x rawA rawB
    (fun y hy => raw_eq bits a b y (agree y hy)))
  unfold Restrictions.KeepRaw
  rw [colorEq]
  apply and_congr Iff.rfl (and_congr Iff.rfl _)
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro edge
  have adj : (J).Adj x y := (R.augmented_adj_iff x y).mpr (.inr edge)
  have hy := ball_step J adj (self_mem_ball J 1 y)
  rw [proposed_color_eq old bits a b y (agree y hy)]

theorem neutralSelected_iff_of_agrees (x : Fin n) (agree : ∀ y ∈ ball J 3 x, a y = b y) :
    NeutralSelected old R missing proposalA timeA (fun y => (a y).2.1) (fun y => (a y).1.2) x ↔
      NeutralSelected old R missing proposalB timeB (fun y => (b y).2.1) (fun y => (b y).1.2) x := by
  have same y (hy : y ∈ ball J 3 x) := raw_eq bits a b y (agree y hy)
  have hSelf := agree x (self_mem_ball J 3 x)
  have hRetained {y : Fin n} (reach : ball J 2 y ⊆ ball J 3 x) :
      retainedAt old bits rawA y ↔ retainedAt old bits rawB y :=
    retainedAt_iff_of_agrees old bits J (edge_augmented (G := G) R) y rawA rawB
      (fun v hv => same v (reach hv))
  have hReach {y : Fin n} (edge : G.Adj x y) : ball J 2 y ⊆ ball J 3 x :=
    fun _ hv => ball_step J (edge_augmented R edge) hv
  have eligible : NeutralEligible old R missing proposalA timeA x ↔ NeutralEligible old R missing proposalB timeB x := by
    unfold NeutralEligible
    apply and_congr Iff.rfl (and_congr Iff.rfl (and_congr (not_congr (hRetained (ball_subset_succ J 2 x))) _))
    apply forall_congr'
    intro y
    apply imp_congr_right
    intro edge
    apply imp_congr (hRetained (hReach edge))
    rw [proposed_color_eq old bits a b y (agree y (hReach edge (self_mem_ball J 2 y)))]
  have first : NeutralFirst (G := G) missing (fun y => (a y).2.1) x ↔
      NeutralFirst (G := G) missing (fun y => (b y).2.1) x := by
    unfold NeutralFirst
    apply forall_congr'
    intro y
    apply imp_congr_right
    intro edge
    dsimp only
    rw [hSelf,agree y (hReach edge (self_mem_ball J 2 y))]
  exact and_congr eligible (and_congr first (by dsimp only; rw [hSelf]))

variable (absent : ∀ x, old.IsMissing x (missing x))

theorem startupSelection_color_eq_of_agrees (x : Fin n) (agree : ∀ y ∈ ball J 3 x, a y = b y) :
    (startupSelection old R missing bits a absent).colors.color x =
      (startupSelection old R missing bits b absent).colors.color x := by
  apply Option.ext
  intro c
  exact (selection_color_iff old R missing proposalA timeA (fun y => (a y).2.1) (fun y => (a y).1.2) absent
    (proposalsOf_noTie old bits rawA) x c).trans ((or_congr
      (and_congr (keepVirtual_iff_of_agrees old R bits a b x (fun y hy => agree y (ball_subset_succ J 2 x hy)))
        (by rw [proposed_color_eq old bits a b x (agree x (self_mem_ball J 3 x))]))
      (and_congr (neutralSelected_iff_of_agrees old R missing bits a b x agree) Iff.rfl)).trans
        (selection_color_iff old R missing proposalB timeB (fun y => (b y).2.1) (fun y => (b y).1.2) absent
          (proposalsOf_noTie old bits rawB) x c).symm)

variable (owner : Fin n → Option B)

/-- An entire sparse row uses only radius four of the augmented graph. -/
theorem rowCandidates_eq_of_agrees (x : Fin n) (agree : ∀ y ∈ ball J 4 x, a y = b y) :
    rowCandidates old R missing bits owner a absent x = rowCandidates old R missing bits owner b absent x := by
  have forward (first next : OptionSample G bits D M P) (same : ∀ y ∈ ball J 4 x, first y = next y)
      (c : Fin (D+1)) (head : Fin n) (h : Available old R missing bits owner first absent x c head) :
      Available old R missing bits owner next absent x c head := by
    have hColor (y : Fin n) (reach : ball J 3 y ⊆ ball J 4 x) :
        (startupSelection old R missing bits first absent).colors.color y =
          (startupSelection old R missing bits next absent).colors.color y :=
      startupSelection_color_eq_of_agrees old R missing bits first next absent y (fun z hz => same z (reach hz))
    have headScope : ∀ y ∈ ball J 3 head, rawOf bits first y = rawOf bits next y :=
      fun y hy => raw_eq bits first next y (same y (ball_step J (edge_augmented R h.old_cell.1) hy))
    refine ⟨h.sparse,?_,h.old_cell,h.crosses,h.allowed_color,?_,?_,?_⟩
    · unfold Selection.Domain
      rw [← hColor x (ball_subset_succ J 3 x)]
      exact h.source_open
    · intro y adj
      rw [← hColor y (fun z hz => ball_step J ((J).adj_symm adj) hz)]
      exact h.avoids_assigned y adj
    · intro y adj kept
      have edge := edge_augmented R adj
      have hNear : ball J 2 y ⊆ ball J 4 x :=
        fun _ hz => ball_subset_succ J 3 x (ball_step J edge hz)
      have keptBefore := (retainedAt_iff_of_agrees old bits J (edge_augmented (G := G) R) y _ _
        (fun v hv => raw_eq bits first next v (same v (hNear hv)))).mpr kept
      rw [← raw_eq bits first next y (same y (hNear (self_mem_ball J 2 y)))]
      exact h.avoids_virtual y adj keptBefore
    · rcases h.option_case with free | ⟨heavy,⟨b,u,hy,hu,request,kept⟩,coin⟩
      · exact .inl (fun used => free ((headUsed_iff_of_agrees old bits J (edge_augmented (G := G) R) head _ _ headScope).mpr used))
      · have shifted := (retained_head_request_iff_of_agrees old bits J (edge_augmented (G := G) R) head
          (fun v => owner v = some b) _ _ headScope).mp ⟨u,hu,request,kept⟩
        obtain ⟨v,hv,request',kept'⟩ := shifted
        exact .inr ⟨heavy,⟨b,v,hy,hv,request',kept'⟩,same x (self_mem_ball J 4 x) ▸ coin⟩
  ext cell
  simp only [rowCandidates,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨forward a b agree cell.1 cell.2,forward b a (fun y hy => (agree y hy).symm) cell.1 cell.2⟩

theorem initialTable_row_eq_of_agrees (x : Fin n) (agree : ∀ y ∈ ball J 4 x, a y = b y) :
    (initialTable old R missing bits owner a absent).row x =
      (initialTable old R missing bits owner b absent).row x :=
  congrArg Finset.toList (rowCandidates_eq_of_agrees old R missing bits a b absent owner x agree)

end
end WeakTotalColoring.SparseStartup
