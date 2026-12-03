import WeakTotalColoring.VirtualColoring
import WeakTotalColoringMathlib.BernoulliCount
import WeakTotalColoringMathlib.Section5Cut

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators Classical
open FiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D + 1)))
variable (bits : Fin n → Bool)

/-- Eligible colors at a vertex are sampled by listing the crossing
old-edge heads. Properness makes this list a representation of the palette. -/
def crossingHeads (G : Graph (Fin n)) (bits : Fin n → Bool) (x : Fin n) : List (Fin n) :=
  (ColorCut.cutNeighbors G x).filter fun y => bits x != bits y

theorem crossingHeads_nodup (x : Fin n) : (crossingHeads G bits x).Nodup :=
  (G.vertices_nodup.filter _).filter _

theorem mem_crossingHeads (x y : Fin n) :
    y ∈ crossingHeads G bits x ↔ G.Adj x y ∧ bits x ≠ bits y := by
  simp only [crossingHeads, List.mem_filter, ColorCut.mem_cutNeighbors, bne_iff_ne]

theorem mem_crossingHeads_swap {x y : Fin n} (mem : y ∈ crossingHeads G bits x) :
    x ∈ crossingHeads G bits y := by
  have h := (mem_crossingHeads bits x y).mp mem
  exact (mem_crossingHeads bits y x).mpr ⟨G.adj_symm h.1, h.2.symm⟩

/-- A raw draw is an eligible head index and a discrete time. -/
abbrev RawDraw (G : Graph (Fin n)) (bits : Fin n → Bool) (M : Nat) (x : Fin n) :=
  Fin (crossingHeads G bits x).length × Fin M

def drawnHead (x : Fin n) (draw : RawDraw G bits M x) : Fin n :=
  (crossingHeads G bits x).get draw.1

theorem drawnHead_mem (x : Fin n) (draw : RawDraw G bits M x) :
    drawnHead bits x draw ∈ crossingHeads G bits x :=
  List.mem_iff_get.mpr ⟨draw.1, rfl⟩

private theorem drawnAdj (x : Fin n) (draw : RawDraw G bits M x) : G.Adj x (drawnHead bits x draw) :=
  ((mem_crossingHeads bits x _).mp (drawnHead_mem bits x draw)).1

def drawnColor (x : Fin n) (draw : RawDraw G bits M x) : Fin (D + 1) :=
  old.color x (drawnHead bits x draw) (drawnAdj bits x draw)

theorem drawnCell (x : Fin n) (draw : RawDraw G bits M x) :
    old.HeadCell x (drawnColor old bits x draw) (drawnHead bits x draw) :=
  ⟨drawnAdj bits x draw, rfl⟩

/-- Apply the virtual coloring's deterministic rule to a raw outcome. -/
def proposalsOf (outcome : ∀ x : Fin n, RawDraw G bits M x) : Proposals old bits where
  color := fun x => drawnColor old bits x (outcome x)
  head := fun x => drawnHead bits x (outcome x)
  cell := fun x => drawnCell old bits x (outcome x)
  crosses := fun x => ((mem_crossingHeads bits x _).mp (drawnHead_mem bits x (outcome x))).2

/-- Vertex labels break priority ties without altering the range of either random coordinate. -/
def earlierDraw {x y : Fin n} (a : RawDraw G bits M x) (b : RawDraw G bits M y) : Prop :=
  a.2 < b.2 ∨ (a.2 = b.2 ∧ x < y)

theorem earlierDraw_iff_time_bound {x y : Fin n} (a : RawDraw G bits M x) (b : RawDraw G bits M y) :
    earlierDraw bits a b ↔ a.2.val < b.2.val + if x < y then 1 else 0 := by
  unfold earlierDraw
  by_cases lt : x < y
  · rw [if_pos lt]
    constructor
    · rintro (before | ⟨same, _⟩)
      · exact Nat.lt_succ_of_lt before
      · exact Nat.lt_succ_of_le (congrArg Fin.val same).le
    · intro before
      by_cases strict : a.2.val < b.2.val
      · exact .inl strict
      · exact .inr ⟨Fin.ext (by omega), lt⟩
  · rw [if_neg lt, Nat.add_zero]
    simp [lt]

theorem proposalsOf_noTie (outcome : ∀ x : Fin n, RawDraw G bits M x) :
    (proposalsOf old bits outcome).NoConflictingTie (fun x y => earlierDraw bits (outcome x) (outcome y)) := by
  intro x y conflict
  have different : x ≠ y := conflict.elim (fun h => G.adj_ne h.1) And.left
  by_cases same : (outcome x).2 = (outcome y).2
  · rcases lt_or_gt_of_ne different with before | after
    · exact .inl (.inr ⟨same, before⟩)
    · exact .inr (.inr ⟨same.symm, after⟩)
  · rcases lt_or_gt_of_ne same with before | after
    · exact .inl (.inl before)
    · exact .inr (.inl after)

variable (nonempty : ∀ x : Fin n, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

def rowTrials (x : Fin n) : FiniteProbability (RawDraw G bits M x) :=
  (uniformFin _ (nonempty x)).product (uniformFin _ timePositive)

def proposalLaw : RealFiniteProbability (∀ x : Fin n, RawDraw G bits M x) :=
  RealFiniteProbability.independentTrials (fun x => (rowTrials bits nonempty timePositive x).toReal)

/-- A nominated proposal is blocked at a different site by its eligible
color or by its head, provided that site's priority is earlier. -/
def blocksDraw (x w : Fin n) (nominated : RawDraw G bits M x) (response : RawDraw G bits M w) : Prop :=
  ((G.Adj x w ∧ drawnColor old bits w response = drawnColor old bits x nominated) ∨
    drawnHead bits w response = drawnHead bits x nominated) ∧
  earlierDraw bits response nominated

theorem blockers_color_head_disjoint {x w : Fin n} (different : w ≠ x)
    (nominated : RawDraw G bits M x) (response : RawDraw G bits M w)
    (sameColor : drawnColor old bits w response = drawnColor old bits x nominated)
    (sameHead : drawnHead bits w response = drawnHead bits x nominated) : False := by
  have source := drawnCell old bits w response
  rw [sameColor, sameHead] at source
  exact different (old.headCell_unique_row source (drawnCell old bits x nominated))

private theorem real_mass_not (P : FiniteProbability Ω) (event : Ω → Prop) :
    P.toReal.mass (fun x => ¬ event x) = 1 - P.toReal.mass event := by
  rw [← show (fun x => (!decide (event x)) = true) = (fun x => ¬ event x) by
    funext x; simp, mass_toReal, ← show (fun x => decide (event x) = true) = event by
    funext x; simp, mass_toReal, FiniteProbability.mass_not]
  push_cast
  simp

/-- Fixing the nominated site's whole draw leaves a product of the
individual probabilities of no blocker at all other sites. -/
theorem nominated_retention_mass (x : Fin n) (nominated : RawDraw G bits M x) :
    (proposalLaw bits nonempty timePositive).mass
      (fun outcome => outcome x = nominated ∧
        (proposalsOf old bits outcome).Retained (fun u v => earlierDraw bits (outcome u) (outcome v)) x) =
      ((rowTrials bits nonempty timePositive x).toReal.mass (fun draw => draw = nominated)) *
        ∏ w ∈ Finset.univ.erase x,
          (1 - (rowTrials bits nonempty timePositive w).toReal.mass (blocksDraw old bits x w nominated)) := by
  classical
  let requirements (w : Fin n) (draw : RawDraw G bits M w) : Prop :=
    if eq : w = x then eq ▸ draw = nominated else ¬ blocksDraw old bits x w nominated draw
  have layout : (fun outcome : ∀ w : Fin n, RawDraw G bits M w => outcome x = nominated ∧
      (proposalsOf old bits outcome).Retained (fun u v => earlierDraw bits (outcome u) (outcome v)) x) =
      (fun outcome => ∀ w, requirements w (outcome w)) := by
    funext outcome
    apply propext
    constructor
    · rintro ⟨matched, retained⟩ w
      by_cases wx : w = x
      · subst w
        simpa [requirements] using matched
      · simp only [requirements, dif_neg wx]
        rintro ⟨blocker, earlier⟩
        have interfere : (proposalsOf old bits outcome).Interferes x w := by
          rcases blocker with blocker | head
          · refine .inl ⟨blocker.1, ?_⟩
            change drawnColor old bits x (outcome x) = drawnColor old bits w (outcome w)
            rw [matched]
            exact blocker.2.symm
          · refine .inr ⟨Ne.symm wx, ?_⟩
            change drawnHead bits x (outcome x) = drawnHead bits w (outcome w)
            rw [matched]
            exact head.symm
        have before : earlierDraw bits (outcome w) (outcome x) := by rw [matched]; exact earlier
        exact retained w interfere before
    · intro req
      have matched : outcome x = nominated := by simpa [requirements] using req x
      refine ⟨matched, ?_⟩
      intro w conflict earlier
      have different : w ≠ x := conflict.elim (fun h => (G.adj_ne h.1).symm) (fun h => h.1.symm)
      have noBlock : ¬ blocksDraw old bits x w nominated (outcome w) := by
        simpa only [requirements, dif_neg different] using req w
      apply noBlock
      refine ⟨?_, matched ▸ earlier⟩
      rcases conflict with conflict | head
      · exact .inl ⟨conflict.1, matched ▸ conflict.2.symm⟩
      · exact .inr (matched ▸ head.2.symm)
  rw [layout, proposalLaw, RealFiniteProbability.mass_all_coordinates]
  have separate := Finset.mul_prod_erase Finset.univ
    (fun w => (rowTrials bits nonempty timePositive w).toReal.mass (requirements w)) (Finset.mem_univ x)
  rw [← separate]
  have xFactor : (rowTrials bits nonempty timePositive x).toReal.mass (requirements x) =
      (rowTrials bits nonempty timePositive x).toReal.mass (fun draw => draw = nominated) := by
    congr 1
    funext draw
    simp [requirements]
  rw [xFactor]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  have different := (Finset.mem_erase.mp hw).1
  simpa only [requirements, dif_neg different] using real_mass_not
    (rowTrials bits nonempty timePositive w) (blocksDraw old bits x w nominated)

end

end WeakTotalColoring.VirtualColoring

