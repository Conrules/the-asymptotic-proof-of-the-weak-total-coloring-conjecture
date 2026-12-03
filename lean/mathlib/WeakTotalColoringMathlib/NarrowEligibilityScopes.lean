import WeakTotalColoringMathlib.NarrowEligibilityTails
import WeakTotalColoringMathlib.LocalFinsetAvoidance
import Mathlib.Data.Finset.Sum

namespace WeakTotalColoring.NarrowCells

noncomputable section
open scoped Classical BigOperators
open VirtualColoring GraphFinsets FiniteProbability

universe u v w
variable {B : Type u} {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (bits : Fin n → Bool) (L : Layout B (Fin n) (Fin (D+1))) (sparse : Finset (Fin n))
    (missing : Fin n → Fin (D+1))

/-- Every raw loss in a block is read from sparse sources adjacent to the block. -/
def rawLossScope (b : B) : Finset (Fin n) :=
  sparse ∩ (L.block b).biUnion (neighbors G)

theorem rawLossScope_mem (b : B) (x : Fin n) :
    x ∈ rawLossScope (G := G) L sparse b ↔ x ∈ sparse ∧ ∃ y ∈ L.block b, G.Adj x y := by
  simp only [rawLossScope,Finset.mem_inter,Finset.mem_biUnion,mem_neighbors]
  constructor
  · rintro ⟨hx,y,hy,adj⟩
    exact ⟨hx,y,hy,G.adj_symm adj⟩
  · rintro ⟨hx,y,hy,adj⟩
    exact ⟨hx,y,hy,G.adj_symm adj⟩

theorem cellHitCount_of_not_rawLossScope (kind : RawLoss) (b : B) (x : Fin n) (draw : NarrowDraw G bits M x)
    (outside : x ∉ rawLossScope (G := G) L sparse b) :
    cellHitCount (L.raw old b) sparse (kind.hit old bits missing) x draw = 0 := by
  unfold cellHitCount
  by_cases hx : x ∈ sparse
  · rw [if_pos hx]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro cell he
    have here := (Finset.mem_filter.mp he).1
    have hit := (Finset.mem_filter.mp he).2
    apply outside
    refine (rawLossScope_mem L sparse b x).mpr ⟨hx,?_⟩
    cases kind
    · exact ⟨drawnHead bits x draw.1, ((L.mem_raw old b cell).mp here).2.2 _ hit,
        (drawnCell old bits x draw.1).1⟩
    · exact ⟨cell.1,L.rows_in_block b ((L.mem_raw old b cell).mp here).1,hit.2⟩
    · exact ⟨cell.1,L.rows_in_block b ((L.mem_raw old b cell).mp here).1,hit.2.2⟩
  · rw [if_neg hx]

theorem rawLossBad_dependsOn (kind : RawLoss) (b : B) :
    FiniteProbability.DependsOn (rawLossBad old bits L sparse missing (M := M) kind b)
      (fun x => x ∈ rawLossScope (G := G) L sparse b) := by
  intro a c agree
  have eq : kind.total old bits L sparse missing b a = kind.total old bits L sparse missing b c := by
    unfold RawLoss.total
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ rawLossScope (G := G) L sparse b
    · rw [agree x hx]
    · rw [cellHitCount_of_not_rawLossScope old bits L sparse missing kind b x (a x) hx,
        cellHitCount_of_not_rawLossScope old bits L sparse missing kind b x (c x) hx]
  simp only [rawLossBad,eq]

theorem rawLossScope_card_le (b : B) (degree : ∀ x, G.degree x ≤ D) :
    (rawLossScope (G := G) L sparse b).card ≤ (L.block b).card * D := by
  calc
    _ ≤ ((L.block b).biUnion (neighbors G)).card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ ∑ y ∈ L.block b, (neighbors G y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ L.block b, D := Finset.sum_le_sum (by intro y _; exact (neighbors_card G y).trans_le (degree y))
    _ = _ := by simp

theorem rawLossScope_sites_le (active : Finset B) (x : Fin n) (degree : G.degree x ≤ D) :
    (active.filter (fun b => x ∈ rawLossScope (G := G) L sparse b)).card ≤ D := by
  let target (b : B) : Fin n := if h : x ∈ rawLossScope (G := G) L sparse b then
    Classical.choose ((rawLossScope_mem L sparse b x).mp h).2 else x
  have htarget (b : B) (h : x ∈ rawLossScope (G := G) L sparse b) :
      target b ∈ L.block b ∧ G.Adj x (target b) := by
    simpa only [target,dif_pos h] using Classical.choose_spec ((rawLossScope_mem L sparse b x).mp h).2
  refine (Finset.card_le_card_of_injOn target (t := neighbors G x) ?_ ?_).trans ((neighbors_card G x).trans_le degree)
  · intro b hb
    exact (mem_neighbors G x _).mpr (htarget b (Finset.mem_filter.mp hb).2).2
  · intro b hb c hc eq
    by_contra distinct
    exact Finset.disjoint_left.mp (L.blocks_disjoint distinct) (htarget b (Finset.mem_filter.mp hb).2).1
      (eq.symm ▸ (htarget c (Finset.mem_filter.mp hc).2).1)

def rawLossKinds : Finset RawLoss := {.head,.color,.neutral}

private theorem mem_rawLossKinds (kind : RawLoss) : kind ∈ rawLossKinds := by cases kind <;> decide

private theorem card_rawLossKinds : rawLossKinds.card = 3 := by decide

variable [DecidableEq B] {T : Type v} [DecidableEq T]

/-- The sparse-list and load tests can share the proposal inputs with all
three narrow eligibility tests. The explicit column bound counts each
source at most three times for each adjacent block. -/
theorem exists_avoids_rawLosses_and_auxiliary
    {Ω : Fin n → Type w} (trials : (x : Fin n) → FiniteProbability (Ω x))
    (project : (x : Fin n) → Ω x → NarrowDraw G bits M x)
    (active : Finset B) (auxiliary : Finset T) (auxScope : T → Finset (Fin n))
    (auxBad : T → ((x : Fin n) → Ω x) → Bool)
    (U rows columns : ℕ) (mass : Rat)
    (degree : ∀ x, G.degree x ≤ D) (blockSize : ∀ b ∈ active, (L.block b).card ≤ U)
    (auxRow : ∀ t ∈ auxiliary, (auxScope t).card ≤ rows)
    (auxCol : ∀ x, (auxiliary.filter (fun t => x ∈ auxScope t)).card ≤ columns)
    (auxLocal : ∀ t ∈ auxiliary, FiniteProbability.DependsOn (auxBad t) (fun x => x ∈ auxScope t))
    (tail : ∀ b ∈ active, ∀ kind,
      (independentTrials trials).mass (fun ω => rawLossBad old bits L sparse missing kind b (fun x => project x (ω x))) ≤ mass)
    (auxTail : ∀ t ∈ auxiliary, (independentTrials trials).mass (auxBad t) ≤ mass)
    (small : 4*mass*(((max (U*D) rows)*(3*D+columns) : ℕ) + 1 : Rat) ≤ 1) :
    ∃ ω, (∀ b ∈ active, ∀ kind, rawLossBad old bits L sparse missing kind b (fun x => project x (ω x)) = false) ∧
      (∀ t ∈ auxiliary, auxBad t ω = false) := by
  let tests := (active ×ˢ rawLossKinds).disjSum auxiliary
  let scope : (B × RawLoss) ⊕ T → Finset (Fin n) :=
    Sum.elim (fun t => rawLossScope (G := G) L sparse t.1) auxScope
  let bad : (B × RawLoss) ⊕ T → ((x : Fin n) → Ω x) → Bool :=
    Sum.elim (fun t ω => rawLossBad old bits L sparse missing t.2 t.1 (fun x => project x (ω x))) auxBad
  have column (x : Fin n) : (tests.filter (fun t => x ∈ scope t)).card ≤ 3*D+columns := by
    have eq : tests.filter (fun t => x ∈ scope t) =
        ((active.filter (fun b => x ∈ rawLossScope (G := G) L sparse b)) ×ˢ rawLossKinds).disjSum
          (auxiliary.filter (fun t => x ∈ auxScope t)) := by
      ext t
      cases t with
      | inl t => simp only [tests,scope,Finset.mem_filter,Finset.mem_product,Finset.inl_mem_disjSum,
          Sum.elim_inl,and_assoc,and_left_comm,and_comm]
      | inr t => simp [tests,scope,Finset.mem_filter]
    rw [eq,Finset.card_disjSum,Finset.card_product,card_rawLossKinds,mul_comm 3 D]
    exact Nat.add_le_add (Nat.mul_le_mul_right 3 (rawLossScope_sites_le L sparse active x (degree x))) (auxCol x)
  have readBound : ∀ t ∈ tests, (scope t).card ≤ max (U*D) rows := by
    intro t ht
    cases t with
    | inl t =>
      have listed := Finset.inl_mem_disjSum.mp ht
      exact (rawLossScope_card_le L sparse t.1 degree).trans
        ((Nat.mul_le_mul_right D (blockSize t.1 (Finset.mem_product.mp listed).1)).trans (le_max_left ..))
    | inr t => exact (auxRow t (Finset.inr_mem_disjSum.mp ht)).trans (le_max_right ..)
  have reads : ∀ t ∈ tests, FiniteProbability.DependsOn (bad t) (fun x => x ∈ scope t) := by
    intro t ht
    cases t with
    | inl t =>
      intro ω η agree
      exact rawLossBad_dependsOn old bits L sparse missing t.2 t.1 _ _ (fun x hx => congrArg (project x) (agree x hx))
    | inr t => exact auxLocal t (Finset.inr_mem_disjSum.mp ht)
  have fails : ∀ t ∈ tests, (independentTrials trials).mass (bad t) ≤ mass := by
    intro t ht
    cases t with
    | inl t => exact tail t.1 (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp ht)).1 t.2
    | inr t => exact auxTail t (Finset.inr_mem_disjSum.mp ht)
  obtain ⟨ω,hω⟩ := exists_avoiding_finset_scopes trials tests scope (max (U*D) rows) (3*D+columns)
    readBound column bad mass reads fails small
  exact ⟨ω,fun b hb k => hω (.inl (b,k)) (Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr
      ⟨hb,mem_rawLossKinds k⟩)),fun t ht => hω (.inr t) (Finset.inr_mem_disjSum.mpr ht)⟩

end
end WeakTotalColoring.NarrowCells
