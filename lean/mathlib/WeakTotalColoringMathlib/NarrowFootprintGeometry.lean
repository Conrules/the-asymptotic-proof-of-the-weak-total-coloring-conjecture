import WeakTotalColoringMathlib.NarrowScoreGeometry

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open PointChoices GraphFinsets

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} {G : Graph V}
    [DecidableEq V] [DecidableEq C] [DecidableEq B] [Fintype B] [Fintype V] [Fintype C]
variable (old : EdgeColoring G C) (L : Layout B V C) (early : Selection old)

def exteriorBoundary (G : Graph V) (T : Finset V) : Finset (V × V) :=
  ((Finset.univ \ T) ×ˢ T).filter (fun xy => G.Adj xy.1 xy.2)

omit [DecidableEq C] [Fintype C] in
private theorem incidence_sum_le_boundary (T : Finset V) (incidences : Cell V C → Finset V)
    (boundary : ∀ e v, v ∈ incidences e → e.1 ∉ T ∧ v ∈ T ∧ G.Adj e.1 v)
    (uniqueness : ∀ e f v, v ∈ incidences e → v ∈ incidences f → e.1 = f.1 → e.2 = f.2) :
    (∑ b, ∑ e ∈ L.eligible old early b, (incidences e).card) ≤ (exteriorBoundary G T).card := by
  let pool := (Finset.univ : Finset B).sigma (L.eligible old early)
  let supports := pool.sigma (fun p : Σ _ : B, Cell V C => incidences p.2)
  let edge (p : Σ _ : (Σ _ : B, Cell V C), V) := (p.1.2.1,p.2)
  have map : Set.MapsTo edge (supports : Set (Σ _ : (Σ _ : B, Cell V C), V)) (exteriorBoundary G T) := by
    intro w hw
    have h := (Finset.mem_sigma.mp hw).2
    obtain ⟨outside,inT,adj⟩ := boundary w.1.2 w.2 h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,inT⟩,adj⟩
  have injective : (supports : Set (Σ _ : (Σ _ : B, Cell V C), V)).InjOn edge := by
    intro a ha b hb same
    have hRows : a.1.2.1 = b.1.2.1 := congrArg (fun p : V × V => p.1) same
    have hTargets : a.2 = b.2 := congrArg (fun p : V × V => p.2) same
    have hA := (Finset.mem_sigma.mp ha).2
    have hB := (Finset.mem_sigma.mp hb).2
    have hColor := uniqueness a.1.2 b.1.2 a.2 hA (hTargets.symm ▸ hB) hRows
    have hEa := (Finset.mem_sigma.mp (Finset.mem_sigma.mp ha).1).2
    have hEb := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hb).1).2
    have hBlock : a.1.1 = b.1.1 := by
      by_contra distinct
      have left : a.1.2.1 ∈ L.block a.1.1 :=
        L.eligible_endpoints old hEa (row_mem_endpoints old a.1.2)
      have right : b.1.2.1 ∈ L.block b.1.1 :=
        L.eligible_endpoints old hEb (row_mem_endpoints old b.1.2)
      exact Finset.disjoint_left.mp (L.blocks_disjoint distinct) left (hRows.symm ▸ right)
    exact Sigma.ext (Sigma.ext hBlock (heq_of_eq (Prod.ext hRows hColor))) (heq_of_eq hTargets)
  calc
    _ = supports.card := by unfold supports pool; simp only [Finset.card_sigma,Finset.sum_sigma]
    _ ≤ _ := Finset.card_le_card_of_injOn edge map injective

theorem sum_lightFootprint_le_boundary (missing : V → C) (b : B) (color : C) :
    (∑ d, ∑ e ∈ L.eligible old early d, L.cellScore old missing (.lightFootprint b color) e) ≤
      (exteriorBoundary G (L.block b)).card := by
  let inc (e : Cell V C) := if e.1 ∉ L.block b ∧ e.2 = color then neighbors G e.1 ∩ L.block b else ∅
  have hInc (e : Cell V C) (v : V) (hv : v ∈ inc e) :
      e.1 ∉ L.block b ∧ v ∈ L.block b ∧ G.Adj e.1 v ∧ e.2 = color := by
    by_cases h : e.1 ∉ L.block b ∧ e.2 = color
    · have hOther : v ∈ neighbors G e.1 ∩ L.block b := by simpa [inc,h] using hv
      exact ⟨h.1,(Finset.mem_inter.mp hOther).2,(mem_neighbors G _ _).mp (Finset.mem_inter.mp hOther).1,h.2⟩
    · simp [inc,h] at hv
  have score (e : Cell V C) : L.cellScore old missing (.lightFootprint b color) e = (inc e).card := by
    by_cases h : e.1 ∉ L.block b ∧ e.2 = color <;> simp [inc,cellScore,h]
  simp_rw [score]
  apply L.incidence_sum_le_boundary old early (L.block b) inc
  · intro e v hv
    obtain ⟨h1,h2,h3,_⟩ := hInc e v hv
    exact ⟨h1,h2,h3⟩
  · intro e f v he hf _
    exact (hInc e v he).2.2.2.trans (hInc f v hf).2.2.2.symm

theorem sum_missingFootprint_le_boundary (missing : V → C) (b : B) :
    (∑ d, ∑ e ∈ L.eligible old early d, L.cellScore old missing (.missingFootprint b) e) ≤
      (exteriorBoundary G (L.block b)).card := by
  let inc (e : Cell V C) :=
    if e.1 ∉ L.block b then (neighbors G e.1 ∩ L.block b).filter (fun x => missing x = e.2) else ∅
  have hInc (e : Cell V C) (v : V) (hv : v ∈ inc e) :
      e.1 ∉ L.block b ∧ v ∈ L.block b ∧ G.Adj e.1 v ∧ missing v = e.2 := by
    by_cases h : e.1 ∉ L.block b
    · have hOther : v ∈ (neighbors G e.1 ∩ L.block b).filter (fun x => missing x = e.2) := by
        simpa [inc,h] using hv
      obtain ⟨row,color⟩ := Finset.mem_filter.mp hOther
      exact ⟨h,(Finset.mem_inter.mp row).2,(mem_neighbors G _ _).mp (Finset.mem_inter.mp row).1,color⟩
    · have inside : e.1 ∈ L.block b := not_not.mp h
      simp [inc,inside] at hv
  have score (e : Cell V C) : L.cellScore old missing (.missingFootprint b) e = (inc e).card := by
    by_cases h : e.1 ∈ L.block b <;> simp [inc,cellScore,h]
  simp_rw [score]
  apply L.incidence_sum_le_boundary old early (L.block b) inc
  · intro e v hv
    obtain ⟨h1,h2,h3,_⟩ := hInc e v hv
    exact ⟨h1,h2,h3⟩
  · intro e f v he hf _
    exact (hInc e v he).2.2.2.symm.trans (hInc f v hf).2.2.2

omit [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
theorem missingFootprint_score_le (missing : V → C) (b : B) (e : Cell V C) (K : ℕ)
    (bound : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ K) :
    L.cellScore old missing (.missingFootprint b) e ≤ K := by
  by_cases outside : e.1 ∉ L.block b
  · unfold cellScore
    simp only [if_pos outside]
    apply le_trans _ (bound e.1 e.2)
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩
  · simp [cellScore,outside]

omit [DecidableEq B] [Fintype B] [Fintype V] [Fintype C] in
theorem lightFootprint_score_le (missing : V → C) (b d : B) (c : C) (e : Cell V C) (K : ℕ)
    (listed : e ∈ L.eligible old early d)
    (exterior : ∀ x ∈ L.goodRows d, (L.exteriorNeighbors (G := G) d x).card ≤ K) :
    L.cellScore old missing (.lightFootprint b c) e ≤ K := by
  by_cases h : e.1 ∉ L.block b ∧ e.2 = c
  · unfold cellScore
    simp only [if_pos h]
    have hd := ((L.mem_raw old d e).mp ((L.mem_eligible old early d e).mp listed).1).1
    have different : b ≠ d := fun eq => h.1 (eq.symm ▸ L.rows_in_block d hd)
    apply le_trans _ (exterior e.1 hd)
    apply Finset.card_le_card
    intro y hy
    obtain ⟨adj,inB⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_sdiff.mpr ⟨adj,fun inD => Finset.disjoint_left.mp (L.blocks_disjoint different) inB inD⟩
  · simp [cellScore,h]

end
end WeakTotalColoring.NarrowCells.Layout
