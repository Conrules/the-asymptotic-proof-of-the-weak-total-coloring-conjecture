import WeakTotalColoringMathlib.VirtualQuietPairInfluence

namespace WeakTotalColoring.VirtualColoring

open GraphFinsets RealFiniteProbability
open scoped Classical BigOperators

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)

def quietRequestScope (G : Graph (Fin n)) (q : MarkedCell n) : Finset (Fin n) :=
  neighbors G q.1 ∪ neighbors G q.2

theorem quietRequestScope_card (degrees : ∀ x, G.degree x ≤ D) (q : MarkedCell n) :
    (quietRequestScope G q).card ≤ 2*D := by
  unfold quietRequestScope
  refine (Finset.card_union_le _ _).trans ?_
  rw [neighbors_card, neighbors_card, two_mul]
  exact Nat.add_le_add (degrees _) (degrees _)

theorem quietRequest_mem_scope (q : MarkedCell n) (c : Fin (D+1)) (i : Fin n)
    (a : RawDraw G bits M i) (h : quietRequest old bits q c i a) :
    i ∈ quietRequestScope G q :=
  h.elim (fun h => Finset.mem_union_left _ ((mem_neighbors _ _ _).mpr h.1))
    (fun h => Finset.mem_union_right _ ((mem_neighbors _ _ _).mpr h.1))

/-- A single proposed old edge can meet both requests of distinct colors
and heads only at a cross color/head coincidence. -/
def quietCrossSites (q s : MarkedCell n) (c d : Fin (D+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => old.HeadCell i c s.2 ∨ old.HeadCell i d q.2)

theorem quietCrossSites_card (q s : MarkedCell n) (c d : Fin (D+1)) :
    (quietCrossSites old q s c d).card ≤ 2 := by
  let a := Finset.univ.filter (fun i => old.HeadCell i c s.2)
  let b := Finset.univ.filter (fun i => old.HeadCell i d q.2)
  have ea : a.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    old.headCell_unique_row (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have eb : b.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    old.headCell_unique_row (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have cover : quietCrossSites old q s c d = a ∪ b := by
    ext i
    simp [quietCrossSites, a, b]
  rw [cover]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ea eb)

theorem quietRequest_intersection_mem_cross (q s : MarkedCell n) {c d : Fin (D+1)}
    (different : c ≠ d) (heads : q.2 ≠ s.2) (i : Fin n) (a : RawDraw G bits M i)
    (h : quietRequest old bits q c i a) (k : quietRequest old bits s d i a) :
    i ∈ quietCrossSites old q s c d := by
  have cell := drawnCell old bits i a
  rcases h with ⟨_, hc⟩ | ⟨_, hq⟩ <;> rcases k with ⟨_, hd⟩ | ⟨_, hs⟩
  · exact False.elim (different (hc.symm.trans hd))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl (by simpa only [hc,hs] using cell)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (by simpa only [hd,hq] using cell)⟩
  · exact False.elim (heads (hq.symm.trans hs))

theorem quietMark_raw_disjoint_request (q s : MarkedCell n) {c d : Fin (D+1)}
    (qCell : old.HeadCell q.1 c q.2) (different : c ≠ d) (heads : q.2 ≠ s.2)
    (a : RawDraw G bits M q.1) (label : drawnColor old bits q.1 a=c) :
    ¬ quietRequest old bits s d q.1 a := by
  rintro (⟨_, other⟩ | ⟨_, head⟩)
  · exact different (label.symm.trans other)
  · have same := old.headCell_unique_head (label ▸ drawnCell old bits q.1 a) qCell
    exact heads (same.symm.trans head)

def quietSharedEndpointPairs (v : Fin n) (d : Fin (D+1)) (q : MarkedCell n) : Finset (MarkedCell n) :=
  (quietCells old v d).filter (fun s => q.1=s.1 ∨ q.2=s.2)

theorem quietSharedEndpointPairs_card (v : Fin n) (d : Fin (D+1)) (q : MarkedCell n) :
    (quietSharedEndpointPairs old v d q).card ≤ 2 := by
  let a := (quietCells old v d).filter (fun s => q.1=s.1)
  let b := (quietCells old v d).filter (fun s => q.2=s.2)
  have ea : a.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨sm,eqs⟩ := Finset.mem_filter.mp hs
    obtain ⟨tm,eqt⟩ := Finset.mem_filter.mp ht
    exact quietCells_source_injective old v d sm tm (eqs.symm.trans eqt)
  have eb : b.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨sm,eqs⟩ := Finset.mem_filter.mp hs
    obtain ⟨tm,eqt⟩ := Finset.mem_filter.mp ht
    exact quietCells_head_injective old v d sm tm (eqs.symm.trans eqt)
  have cover : quietSharedEndpointPairs old v d q = a ∪ b := by
    ext s
    simp [quietSharedEndpointPairs, a, b, and_or_left]
  rw [cover]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ea eb)

theorem quietTouchPair_mass_aggregate_le
    (P : RealFiniteProbability (QuietPairedDraw G bits M))
    (v : Fin n) (c d : Fin (D+1)) (degrees : ∀ x, G.degree x ≤ D)
    {few many : ℝ} (few0 : 0 ≤ few) (many0 : 0 ≤ many)
    (exceptional : ∀ q ∈ quietCells old v c, ∀ s ∈ quietSharedEndpointPairs old v d q,
      (∑ i, P.mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a)) ≤ few)
    (ordinary : ∀ q ∈ quietCells old v c, ∀ s ∈ quietCells old v d, q.1 ≠ s.1 → q.2 ≠ s.2 →
      (∑ i, P.mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a)) ≤ many) :
    (∑ i, P.mass (fun a => quietInfluenced old bits v c i a ∧ quietInfluenced old bits v d i a)) ≤
      (D : ℝ)*((D:ℝ)*many+2*few) := by
  let A := quietCells old v c
  let B := quietCells old v d
  let C := fun q => quietSharedEndpointPairs old v d q
  let touch := fun q s i (a : QuietPairedDraw G bits M) =>
    quietTouch old bits q c i a ∧ quietTouch old bits s d i a
  have union (i : Fin n) : P.mass (fun a => quietInfluenced old bits v c i a ∧
        quietInfluenced old bits v d i a) ≤ ∑ q ∈ A, ∑ s ∈ B, P.mass (touch q s i) := by
    calc
      _ ≤ P.mass (fun a => ∃ q ∈ A, ∃ s ∈ B, touch q s i a) := by
        apply mass_mono_of_event_imp
        intro a h
        obtain ⟨⟨q,qm,hq⟩,⟨s,sm,hs⟩⟩ := h
        exact ⟨q,qm,s,sm,hq,hs⟩
      _ ≤ ∑ q ∈ A, P.mass (fun a => ∃ s ∈ B, touch q s i a) :=
        P.mass_exists_finset_le A _
      _ ≤ _ := Finset.sum_le_sum (fun q _ => P.mass_exists_finset_le B _)
  have cardA : (A.card : ℝ) ≤ D := by exact_mod_cast (quietCells_card_le_degree old v c).trans (degrees v)
  have cardB : (B.card : ℝ) ≤ D := by exact_mod_cast (quietCells_card_le_degree old v d).trans (degrees v)
  have row (q : MarkedCell n) (hq : q ∈ A) :
      (∑ s ∈ B, ∑ i, P.mass (touch q s i)) ≤ (D:ℝ)*many+2*few := by
    have expo : (∑ s ∈ B, if s ∈ C q then few else 0) ≤ 2*few := by
      rw [← Finset.sum_filter]
      have eq : B.filter (fun s => s ∈ C q) = C q := by
        ext s
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
      rw [eq,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast quietSharedEndpointPairs_card old v d q) few0
    calc
      _ ≤ ∑ s ∈ B, (many + if s ∈ C q then few else 0) := by
        apply Finset.sum_le_sum
        intro s hs
        by_cases present : s ∈ C q
        · simpa only [if_pos present] using
            (exceptional q hq s present).trans (le_add_of_nonneg_left many0)
        · have apart : ¬ (q.1=s.1 ∨ q.2=s.2) := fun eq => present (Finset.mem_filter.mpr ⟨hs,eq⟩)
          simpa only [if_neg present,add_zero] using
            ordinary q hq s hs (fun h => apart (Or.inl h)) (fun h => apart (Or.inr h))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right cardB many0) expo
  calc
    _ ≤ ∑ i : Fin n, ∑ q ∈ A, ∑ s ∈ B, P.mass (touch q s i) :=
      Finset.sum_le_sum fun i _ => union i
    _ = ∑ q ∈ A, ∑ s ∈ B, ∑ i, P.mass (touch q s i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
    _ ≤ ∑ _ ∈ A, ((D:ℝ)*many+2*few) := Finset.sum_le_sum row
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cardA (by positivity)

theorem sum_indicator_card_mul_le {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) (a : ℝ)
    (a0 : 0 ≤ a) {k : Nat} (size : S.card ≤ k) :
    (∑ i : A, if i ∈ S then a else 0) ≤ (k : ℝ)*a := by
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) a0

end

end WeakTotalColoring.VirtualColoring
