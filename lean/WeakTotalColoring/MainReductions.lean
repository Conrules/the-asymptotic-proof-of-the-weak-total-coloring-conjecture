import WeakTotalColoring.RegularExtension
import WeakTotalColoring.SparseDense
import WeakTotalColoring.Recoloring

namespace WeakTotalColoring

universe u

private theorem foldMax_le_iff (values : List Nat) (init bound : Nat) :
    values.foldl max init ≤ bound ↔ init ≤ bound ∧ ∀ x ∈ values, x ≤ bound := by
  induction values generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.max_le, List.forall_mem_cons, and_assoc]

namespace Graph

variable {V : Type u} (G : Graph V)

theorem maxDegree_le_iff (D : Nat) : G.maxDegree ≤ D ↔ ∀ x, G.degree x ≤ D := by
  unfold maxDegree
  rw [foldMax_le_iff, and_iff_right (Nat.zero_le D)]
  constructor
  · intro bound x
    exact bound _ (List.mem_map.mpr ⟨x, G.mem_vertices x, rfl⟩)
  · intro bound n h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact bound x

theorem maxCodegree_le_iff [DecidableEq V] (bound : Nat) :
    G.maxCodegree ≤ bound ↔ ∀ x y, x ≠ y → G.codegree x y ≤ bound := by
  unfold maxCodegree
  rw [foldMax_le_iff, and_iff_right (Nat.zero_le bound)]
  constructor
  · intro h x y ne
    apply h _
    exact List.mem_flatMap.mpr ⟨x, G.mem_vertices x,
      List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨G.mem_vertices y, by simp [ne]⟩, rfl⟩⟩
  · intro h n hn
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hn
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have ne : x ≠ y := by simpa using (List.mem_filter.mp hy).2
    exact h x y ne

theorem degree_le_maxDegree (x : V) : G.degree x ≤ G.maxDegree :=
  (G.maxDegree_le_iff _).mp (Nat.le_refl _) x

theorem codegree_le_maxCodegree [DecidableEq V] {x y : V} (ne : x ≠ y) :
    G.codegree x y ≤ G.maxCodegree := (G.maxCodegree_le_iff _).mp (Nat.le_refl _) x y ne

end Graph

/-- Theorem 1.8, stated directly as the existence of a total coloring. -/
def Theorem18 : Prop :=
  ∃ D₀ : Nat, 0 < D₀ ∧ ∀ {V : Type u} (G : Graph V),
    D₀ ≤ G.maxDegree → TotalColorable G (G.maxDegree + 3)

/-- Theorem 1.9 with a positive rational choice of the absolute constant. -/
def Theorem19 : Prop :=
  ∃ (μ : Rat) (D₀ : Nat), 0 < μ ∧ 0 < D₀ ∧
    ∀ {V : Type u} [DecidableEq V] (G : Graph V), D₀ ≤ G.maxDegree →
      (G.maxCodegree : Rat) ≤ μ * (G.maxDegree : Rat) → TotalColorable G (G.maxDegree + 2)

/-- The output needed from the sparse/dense construction for the regular case of 1.8. -/
structure SparseDenseWitness {V : Type u} (G : Graph V) (D : Nat) where
  edge : EdgeColoring G (Fin (D + 1))
  vertex : VertexColoring G (Fin (D + 1))
  indegree : Completion.InDegreeAtMostOne edge vertex
  dense : V → Prop
  sparseBit : V → Bool
  denseBit : V → Bool
  sparseCrosses : ∀ x y, Completion.Arc edge vertex x y → ¬ dense x → sparseBit x ≠ sparseBit y
  denseInternal : ∀ x y, Completion.Arc edge vertex x y → dense x → dense y
  denseCrosses : ∀ x y, Completion.Arc edge vertex x y → dense x → denseBit x ≠ denseBit y

theorem SparseDenseWitness.totalColorable {V : Type u} {G : Graph V} {D : Nat}
    (witness : SparseDenseWitness G D) : TotalColorable G (D + 3) :=
  SparseDense.colorable_of_sparse_dense_cuts witness.edge witness.vertex witness.indegree
    witness.dense witness.sparseBit witness.denseBit witness.sparseCrosses witness.denseInternal
    witness.denseCrosses

/-- The output needed from the main and reserve star selections for the regular case of 1.9. -/
structure StarWitness {V : Type u} (G : Graph V) (D : Nat) where
  edge : EdgeColoring G (Fin (D + 1))
  missing : V → Fin (D + 1)
  absent : ∀ x y (h : G.Adj x y), edge.color x y h ≠ missing x
  Index : Type u
  selection : StarSelection edge missing Index
  targetProper : ∀ x y, G.Adj x y → selection.targetColor x ≠ selection.targetColor y

theorem StarWitness.totalColorable {V : Type u} {G : Graph V} {D : Nat}
    (witness : StarWitness G D) : TotalColorable G (D + 2) :=
  witness.selection.totalColorable witness.absent witness.targetProper

/-- Theorem 1.8 follows from the sparse/dense construction for regular graphs. -/
theorem theorem_1_8_of_sparseDenseConstruction
    (D₀ : Nat) (positive : 0 < D₀)
    (construct : ∀ {V : Type u} (G : Graph V) (D : Nat), D₀ ≤ D → G.Regular D →
      Nonempty (SparseDenseWitness G D)) : Theorem18.{u} := by
  classical
  refine ⟨D₀, positive, ?_⟩
  intro V G large
  obtain ⟨W, H, ⟨embed⟩, regular, _⟩ := G.exists_regular_extension G.maxDegree G.maxCodegree
    G.degree_le_maxDegree (fun _ _ ne => G.codegree_le_maxCodegree ne)
  obtain ⟨witness⟩ := construct H G.maxDegree large regular
  obtain ⟨coloring⟩ := witness.totalColorable
  exact ⟨coloring.restrict embed⟩

/-- Theorem 1.9 follows from its regular case. The degree threshold
ensures that the possible new codegree of one is within the bound. -/
theorem theorem_1_9_of_regular_case
    (μ : Rat) (D₀ : Nat) (positive : 0 < μ) (positiveDegree : 0 < D₀)
    (threshold : 1 ≤ μ * (D₀ : Rat))
    (construct : ∀ {V : Type u} (G : Graph V) (D : Nat), D₀ ≤ D → G.Regular D →
      (∀ x y, x ≠ y → (G.codegree x y : Rat) ≤ μ * (D : Rat)) → TotalColorable G (D + 2)) :
    Theorem19.{u} := by
  refine ⟨μ, D₀, positive, positiveDegree, ?_⟩
  intro V _ G large small
  obtain ⟨W, H, ⟨embed⟩, regular, codegreeBound⟩ := G.exists_regular_extension G.maxDegree G.maxCodegree
    G.degree_le_maxDegree (fun _ _ ne => G.codegree_le_maxCodegree ne)
  have oneLe : 1 ≤ μ * (G.maxDegree : Rat) :=
    Rat.le_trans threshold (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr large)
      (Rat.le_of_lt positive))
  have codegreeMaxLe : ((max G.maxCodegree 1 : Nat) : Rat) ≤ μ * (G.maxDegree : Rat) := by
    by_cases leOne : G.maxCodegree ≤ 1
    · simpa [Nat.max_eq_right leOne] using oneLe
    · simpa [Nat.max_eq_left (show 1 ≤ G.maxCodegree by omega)] using small
  have smallH : ∀ x y, x ≠ y → (H.codegree x y : Rat) ≤ μ * (G.maxDegree : Rat) :=
    fun x y ne => Rat.le_trans (Rat.natCast_le_natCast.mpr (codegreeBound x y ne)) codegreeMaxLe
  obtain ⟨coloring⟩ := construct H G.maxDegree large regular smallH
  exact ⟨coloring.restrict embed⟩

/-- Theorem 1.9 follows from star selections on regular graphs with small codegree. -/
theorem theorem_1_9_of_starConstruction
    (μ : Rat) (D₀ : Nat) (positive : 0 < μ) (positiveDegree : 0 < D₀)
    (threshold : 1 ≤ μ * (D₀ : Rat))
    (construct : ∀ {V : Type u} (G : Graph V) (D : Nat), D₀ ≤ D → G.Regular D →
      (∀ x y, x ≠ y → (G.codegree x y : Rat) ≤ μ * (D : Rat)) → Nonempty (StarWitness G D)) :
    Theorem19.{u} :=
  theorem_1_9_of_regular_case μ D₀ positive positiveDegree threshold
    (fun G D large regular codegree => by
      obtain ⟨witness⟩ := construct G D large regular codegree
      exact witness.totalColorable)

end WeakTotalColoring
