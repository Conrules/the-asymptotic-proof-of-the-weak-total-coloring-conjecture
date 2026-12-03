import WeakTotalColoringMathlib.SparseStartupLocality
import WeakTotalColoringMathlib.OptionLoadsByRow

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets FiniteProbability

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (absent : ∀ x, old.IsMissing x (missing x)) (owner : Fin n → Option B)
    (quota margin : Fin n → ℕ) (slack : Rat)

/-- The three tests are a row size, a head load, and a color conflict load
at the root. -/
abbrev InitialTest (n D : ℕ) := Fin n × Option (Option (Fin (D+1)))

local notation "J" => R.augmented G
local notation "Js" => R.sourceGraph G
local notation "table" => (fun ω => initialTable old R missing bits owner ω absent)
local notation "early" => (fun ω => startupSelection old R missing bits ω absent)

def initialBad (t : InitialTest n D) (ω : OptionSample G bits D M P) : Bool :=
  match t.2 with
  | none => decide (t.1 ∈ R.sparse ∧ ¬ (early ω).Domain t.1 ∧ ((table ω).row t.1).length < quota t.1 + margin t.1)
  | some none => decide (1 - slack < (table ω).quotaHeadLoad quota t.1)
  | some (some c) => decide (1 - slack < (table ω).quotaConflictLoad quota Js t.1 c)

def initialScope (t : InitialTest n D) : Finset (Fin n) := ball J 5 t.1

theorem initialBad_dependsOn (t : InitialTest n D) :
    FiniteProbability.DependsOn (initialBad old R missing bits absent owner quota margin slack (M := M) (P := P) t)
      (fun x => x ∈ initialScope (G := G) R t) := by
  intro a b agree
  obtain ⟨root,kind⟩ := t
  have rowEq (x : Fin n) (adj : (J).Adj root x) : ((table a).row x) = ((table b).row x) :=
    initialTable_row_eq_of_agrees old R missing bits a b absent owner x (fun y hy => agree y (ball_step J adj hy))
  rcases kind with _ | (_ | c)
  · apply Bool.eq_iff_iff.mpr
    have row := initialTable_row_eq_of_agrees old R missing bits a b absent owner root
      (fun y hy => agree y (ball_subset_succ J 4 root hy))
    have color := startupSelection_color_eq_of_agrees old R missing bits a b absent root
      (fun y hy => agree y (ball_mono J (by omega : 3 ≤ 5) root hy))
    have test : (root ∈ R.sparse ∧ ¬ (early a).Domain root ∧ ((table a).row root).length < quota root + margin root) ↔
        (root ∈ R.sparse ∧ ¬ (early b).Domain root ∧ ((table b).row root).length < quota root + margin root) := by
      unfold Selection.Domain
      rw [row,color]
    exact ⟨fun h => decide_eq_true (test.mp (of_decide_eq_true h)),fun h => decide_eq_true (test.mpr (of_decide_eq_true h))⟩
  · have eq : (table a).quotaHeadLoad quota root = (table b).quotaHeadLoad quota root := by
      rw [OptionTable.quotaHeadLoad_eq_sum_rows,OptionTable.quotaHeadLoad_eq_sum_rows]
      apply Finset.sum_congr rfl
      intro x hx
      rw [rowEq x ((R.augmented_adj_iff root x).mpr (.inl ((mem_neighbors G root x).mp hx)))]
    simp only [initialBad,eq]
  · have eq : (table a).quotaConflictLoad quota Js root c = (table b).quotaConflictLoad quota Js root c := by
      rw [OptionTable.quotaConflictLoad_eq_sum_rows,OptionTable.quotaConflictLoad_eq_sum_rows]
      apply Finset.sum_congr rfl
      intro x hx
      rw [rowEq x ((R.sourceGraph_adj_iff root x).mp ((mem_neighbors Js root x).mp hx)).2.2]
    simp only [initialBad,eq]

theorem initialScope_card_le (Jdegree : ℕ) (degree : ∀ x, (J).degree x ≤ Jdegree) (t : InitialTest n D) :
    (initialScope (G := G) R t).card ≤ (Jdegree+1)^5 := ball_card_le J 5 Jdegree degree t.1

theorem initialScope_sites_le (Jdegree : ℕ) (degree : ∀ x, (J).degree x ≤ Jdegree) (x : Fin n) :
    ((Finset.univ : Finset (InitialTest n D)).filter (fun t => x ∈ initialScope (G := G) R t)).card ≤
      (Jdegree+1)^5*(D+3) := by
  have eq : ((Finset.univ : Finset (InitialTest n D)).filter (fun t => x ∈ initialScope (G := G) R t)) =
      (ball J 5 x ×ˢ (Finset.univ : Finset (Option (Option (Fin (D+1)))))) := by
    ext t
    simp only [Finset.mem_univ,Finset.mem_product,and_true,initialScope]
    exact ⟨fun h => mem_ball_symm J (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ t,mem_ball_symm J h⟩⟩
  rw [eq,Finset.card_product]
  simpa using Nat.mul_le_mul_right (D+1+1+1) (ball_card_le J 5 Jdegree degree x)

variable (ω : OptionSample G bits D M P)

def activeQuota (x : Fin n) : ℕ :=
  if x ∈ R.sparse ∧ ¬ (early ω).Domain x then quota x else 0

theorem activeQuota_pos (basePositive : ∀ x ∈ R.sparse, 0 < quota x) (x : Fin n) :
    0 < activeQuota old R missing bits absent quota ω x ↔ x ∈ R.sparse ∧ ¬ (early ω).Domain x := by
  unfold activeQuota
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => basePositive x h.1⟩
  · simp_all

theorem quotaHeadLoad_activeQuota (head : Fin n) :
    (table ω).quotaHeadLoad (activeQuota old R missing bits absent quota ω) head =
      (table ω).quotaHeadLoad quota head := by
  unfold OptionTable.quotaHeadLoad
  apply Finset.sum_congr rfl
  intro e _
  have h := initialTable_available old R missing bits owner ω absent e
  simp only [OptionTable.quotaWeight,activeQuota,if_pos (And.intro h.sparse h.source_open)]

theorem quotaConflictLoad_activeQuota (root : Fin n) (color : Fin (D+1)) :
    (table ω).quotaConflictLoad (activeQuota old R missing bits absent quota ω) Js root color =
      (table ω).quotaConflictLoad quota Js root color := by
  unfold OptionTable.quotaConflictLoad
  apply Finset.sum_congr rfl
  intro e _
  have h := initialTable_available old R missing bits owner ω absent e
  simp only [OptionTable.quotaWeight,activeQuota,if_pos (And.intro h.sparse h.source_open)]

/-- The initial tests give usable fixed row sizes and both load bounds for
any later deletion of options that respects the row margin. -/
theorem initialBounds_of_avoids (good : ∀ t : InitialTest n D, initialBad old R missing bits absent owner quota margin slack t ω = false) :
    (∀ x, 0 < activeQuota old R missing bits absent quota ω x →
      activeQuota old R missing bits absent quota ω x + margin x ≤ ((table ω).row x).length) ∧
    (∀ y, (table ω).quotaHeadLoad (activeQuota old R missing bits absent quota ω) y ≤ 1-slack) ∧
    ∀ x c, (table ω).quotaConflictLoad (activeQuota old R missing bits absent quota ω) Js x c ≤ 1-slack := by
  refine ⟨?_,?_,?_⟩
  · intro x positive
    have h : x ∈ R.sparse ∧ ¬ (early ω).Domain x := by
      unfold activeQuota at positive
      split at positive
      · assumption
      · omega
    have test : ¬ (x ∈ R.sparse ∧ ¬ (early ω).Domain x ∧ ((table ω).row x).length < quota x + margin x) :=
      of_decide_eq_false (good ⟨x,none⟩)
    rw [activeQuota,if_pos h]
    exact le_of_not_gt (fun lt => test ⟨h.1,h.2,lt⟩)
  · intro y
    rw [quotaHeadLoad_activeQuota]
    exact le_of_not_gt (of_decide_eq_false (good ⟨y,some none⟩))
  · intro x c
    rw [quotaConflictLoad_activeQuota]
    exact le_of_not_gt (of_decide_eq_false (good ⟨x,some (some c)⟩))

end
end WeakTotalColoring.SparseStartup
