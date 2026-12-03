import WeakTotalColoringMathlib.FiniteUniformMass
import WeakTotalColoringMathlib.VirtualProposalKernel

namespace WeakTotalColoring.VirtualColoring

open scoped BigOperators Classical
open FiniteProbability

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D + 1)))
variable (bits : Fin n → Bool)

private theorem get_crossingHeads_injective (w : Fin n) :
    Function.Injective (crossingHeads G bits w).get := by
  intro i j eq
  let row := crossingHeads G bits w
  have nd : row.Nodup := crossingHeads_nodup bits w
  have e : row[i.val] = row[j.val] := eq
  have idx := congrArg (fun y => row.idxOf y) e
  simp only [nd.idxOf_getElem] at idx
  exact Fin.ext idx

private def colorRequest {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x)
    (i : Fin (crossingHeads G bits w).length) : Prop :=
  G.Adj x w ∧ drawnColor old bits w (i, nominated.2) = drawnColor old bits x nominated

private def headRequest {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x)
    (i : Fin (crossingHeads G bits w).length) : Prop :=
  drawnHead bits w (i, nominated.2) = drawnHead bits x nominated

private theorem colorRequest_unique {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x)
    (i j : Fin (crossingHeads G bits w).length)
    (hi : colorRequest old bits w nominated i) (hj : colorRequest old bits w nominated j) : i = j := by
  have first := drawnCell old bits w (i, nominated.2)
  have second := drawnCell old bits w (j, nominated.2)
  rw [hi.2] at first
  rw [hj.2] at second
  exact get_crossingHeads_injective bits w (old.headCell_unique_head first second)

private theorem headRequest_unique {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x)
    (i j : Fin (crossingHeads G bits w).length)
    (hi : headRequest bits w nominated i) (hj : headRequest bits w nominated j) : i = j :=
  get_crossingHeads_injective bits w (hi.trans hj.symm)

private theorem requests_disjoint {x w : Fin n} (different : w ≠ x) (nominated : RawDraw G bits M x)
    (i : Fin (crossingHeads G bits w).length) (c : colorRequest old bits w nominated i)
    (h : headRequest bits w nominated i) : False :=
  blockers_color_head_disjoint old bits different nominated (i, nominated.2) c.2 h

/-- One old-color request can be issued at each adjacent site carrying the color. -/
def hasColorRequest {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x) : Prop :=
  G.Adj x w ∧ ColorCut.Eligible old bits w (drawnColor old bits x nominated)

/-- One head request can be issued at each eligible source of the nominated head. -/
def hasHeadRequest {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x) : Prop :=
  drawnHead bits x nominated ∈ crossingHeads G bits w

private theorem exists_colorRequest_iff {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x) :
    (∃ i, colorRequest old bits w nominated i) ↔ hasColorRequest old bits w nominated := by
  constructor
  · rintro ⟨i, hi⟩
    have cell := drawnCell old bits w (i, nominated.2)
    rw [hi.2] at cell
    exact ⟨hi.1, _, cell, ((mem_crossingHeads bits w _).mp (drawnHead_mem bits w (i, nominated.2))).2⟩
  · rintro ⟨adj, y, cell, cross⟩
    have listed := (mem_crossingHeads bits w y).mpr ⟨cell.choose, cross⟩
    obtain ⟨i, e⟩ := List.mem_iff_get.mp listed
    have a := drawnCell old bits w (i, nominated.2)
    change drawnHead bits w (i, nominated.2) = y at e
    rw [e] at a
    exact ⟨i, adj, old.headCell_unique_color a cell⟩

private theorem exists_headRequest_iff {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x) :
    (∃ i, headRequest bits w nominated i) ↔ hasHeadRequest bits w nominated := by
  constructor
  · rintro ⟨i, hi⟩
    change drawnHead bits w (i, nominated.2) = drawnHead bits x nominated at hi
    unfold hasHeadRequest
    rw [← hi]
    exact drawnHead_mem bits w (i, nominated.2)
  · intro present
    obtain ⟨i, e⟩ := List.mem_iff_get.mp present
    exact ⟨i, e⟩

/-- The number of distinct color outcomes that could block the nominated proposal. -/
def requestCount {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x) : Nat :=
  (if hasColorRequest old bits w nominated then 1 else 0) +
    (if hasHeadRequest bits w nominated then 1 else 0)

theorem requestCount_le_two {x : Fin n} (w : Fin n) (nominated : RawDraw G bits M x) :
    requestCount old bits w nominated ≤ 2 := by
  unfold requestCount
  split <;> split <;> decide

/-- The exact number of grid times at a source that precede the nominated time. -/
def earlierCount (x w : Fin n) (t : Fin M) : Nat := t.val + if w < x then 1 else 0

theorem earlierCount_le {x w : Fin n} (t : Fin M) : earlierCount x w t ≤ M := by
  unfold earlierCount
  split <;> omega

variable (nonempty : ∀ x : Fin n, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

theorem rowTrial_pointMass {x : Fin n} (nominated : RawDraw G bits M x) :
    (rowTrials bits nonempty timePositive x).toReal.mass (fun draw => draw = nominated) =
      1 / ((crossingHeads G bits x).length : ℝ) * (1 / (M : ℝ)) := by
  have eq : (fun draw : RawDraw G bits M x => draw = nominated) =
      fun draw => draw.1 = nominated.1 ∧ draw.2 = nominated.2 := by
    funext draw
    apply propext
    exact Prod.ext_iff
  rw [eq, rowTrials, real_mass_product_and _ _ (fun i => i = nominated.1) (fun t => t = nominated.2),
    uniformFin_mass_unique _ _ _ (fun i j hi hj => hi.trans hj.symm),
    uniformFin_mass_unique _ _ _ (fun i j hi hj => hi.trans hj.symm)]
  simp

/-- A competing site has one or two disjoint eligible color outcomes,
each sampled uniformly, and must have an earlier grid time. -/
theorem blocker_mass_eq {x w : Fin n} (different : w ≠ x) (nominated : RawDraw G bits M x) :
    (rowTrials bits nonempty timePositive w).toReal.mass (blocksDraw old bits x w nominated) =
      ((requestCount old bits w nominated : ℝ) / ((crossingHeads G bits w).length : ℝ)) *
        ((earlierCount x w nominated.2 : ℝ) / M) := by
  have eq : blocksDraw old bits x w nominated = fun response : RawDraw G bits M w =>
      (colorRequest old bits w nominated response.1 ∨ headRequest bits w nominated response.1) ∧
        response.2.val < earlierCount x w nominated.2 := by
    funext response
    apply propext
    unfold blocksDraw
    exact and_congr Iff.rfl (earlierDraw_iff_time_bound bits response nominated)
  rw [eq, rowTrials, real_mass_product_and _ _
    (fun i => colorRequest old bits w nominated i ∨ headRequest bits w nominated i)
    (fun t : Fin M => t.val < earlierCount x w nominated.2),
    uniformFin_mass_initial _ _ _ (earlierCount_le nominated.2),
    real_mass_disjoint_add _ _ _ (requests_disjoint old bits different nominated),
    uniformFin_mass_unique _ _ _ (colorRequest_unique old bits w nominated),
    uniformFin_mass_unique _ _ _ (headRequest_unique bits w nominated)]
  simp only [exists_colorRequest_iff, exists_headRequest_iff, requestCount]
  congr 1
  rw [← add_div]
  congr 1
  split <;> split <;> norm_num

end

end WeakTotalColoring.VirtualColoring

