import WeakTotalColoring.Completion

namespace WeakTotalColoring

universe u

namespace SparseDense

variable {V : Type u} {A : V → V → Prop}

def Undirected (A : V → V → Prop) (x y : V) : Prop := A x y ∨ A y x

private theorem undirected_symm (x y : V) : Undirected A x y → Undirected A y x := Or.symm

def IsSink (A : V → V → Prop) (x : V) : Prop := ∀ y, ¬ A x y

def UniqueSuccessor (A : V → V → Prop) : Prop := ∀ {x y z}, A x y → A x z → y = z

private theorem sink_reachable_eq {x z : V} (sink : IsSink A x) (reach : Walk.Reachable A x z) : x = z := by
  obtain ⟨_, ⟨walk⟩⟩ := reach
  cases walk with
  | nil => rfl
  | cons h _ => exact False.elim (sink _ h)

private theorem reach_sink_step {x y z : V} (unique : UniqueSuccessor A) (sink : IsSink A z)
    (arc : A x y) (reach : Walk.Reachable A x z) : Walk.Reachable A y z := by
  obtain ⟨_, ⟨walk⟩⟩ := reach
  cases walk with
  | nil => exact False.elim (sink _ arc)
  | cons h tail =>
    have same := unique arc h
    exact same.symm ▸ (show Walk.Reachable A _ z from ⟨_, ⟨tail⟩⟩)

private theorem reach_sink_of_walk {x y s : V} {n : Nat} (unique : UniqueSuccessor A)
    (sink : IsSink A s) (walk : Walk (Undirected A) x y n) :
    Walk.Reachable A x s → Walk.Reachable A y s := by
  induction walk with
  | nil => exact id
  | cons edge _ ih =>
    intro reach
    apply ih
    rcases edge with arc | reverseArc
    · exact reach_sink_step unique sink arc reach
    · obtain ⟨k, ⟨w⟩⟩ := reach
      exact ⟨k + 1, ⟨.cons reverseArc w⟩⟩

/-- A sparse component can contain at most one sink under the outdegree bound. -/
theorem sinks_eq_of_reachable {s t : V} (unique : UniqueSuccessor A)
    (first : IsSink A s) (second : IsSink A t) (reach : Walk.Reachable (Undirected A) s t) : s = t := by
  obtain ⟨_, ⟨walk⟩⟩ := reach
  exact (sink_reachable_eq second (reach_sink_of_walk unique first walk ⟨0, ⟨.nil s⟩⟩)).symm

private def Attached (A : V → V → Prop) (dense : V → Prop) (x d : V) : Prop :=
  dense d ∧ Walk.Reachable (Undirected A) x d

private theorem attached_unique {dense : V → Prop} {x d e : V} (unique : UniqueSuccessor A)
    (denseSink : ∀ t, dense t → IsSink A t)
    (first : Attached A dense x d) (second : Attached A dense x e) : d = e := by
  obtain ⟨hd, _, ⟨dw⟩⟩ := first
  obtain ⟨he, _, ⟨ew⟩⟩ := second
  exact sinks_eq_of_reachable (A := A) unique (denseSink d hd) (denseSink e he)
    ⟨_, ⟨(dw.reverse undirected_symm).append ew⟩⟩

private theorem attached_across {dense : V → Prop} {x y d : V} (edge : Undirected A x y)
    (attached : Attached A dense x d) : Attached A dense y d := by
  obtain ⟨hd, k, ⟨w⟩⟩ := attached
  exact ⟨hd, k + 1, ⟨.cons (undirected_symm _ _ edge) w⟩⟩

/-- Flip the sparse cut on each component when needed to agree with its dense attachment. -/
private noncomputable def combinedBit (A : V → V → Prop) (dense : V → Prop)
    (sparseBit denseBit : V → Bool) (x : V) : Bool := by
  classical
  exact if h : ∃ d, Attached A dense x d then
    let d := Classical.choose h
    (sparseBit x ^^ sparseBit d) ^^ denseBit d
  else sparseBit x

private theorem combined_at_attachment {dense : V → Prop} {sparseBit denseBit : V → Bool} {x d : V}
    (unique : UniqueSuccessor A) (denseSink : ∀ t, dense t → IsSink A t)
    (attached : Attached A dense x d) :
    combinedBit A dense sparseBit denseBit x = ((sparseBit x ^^ sparseBit d) ^^ denseBit d) := by
  classical
  unfold combinedBit
  rw [dif_pos ⟨d, attached⟩]
  have equal := attached_unique (A := A) unique denseSink
    (Classical.choose_spec (show ∃ t, Attached A dense x t from ⟨d, attached⟩)) attached
  rw [equal]

/-- Combine the cuts used in Section 9. Sparse arcs have at most one successor,
and they never leave a dense vertex. Dense edges have both endpoints dense. -/
theorem exists_combined_cut (A B : V → V → Prop) (dense : V → Prop)
    (unique : UniqueSuccessor A) (denseSink : ∀ x, dense x → IsSink A x)
    (denseEnds : ∀ x y, B x y → dense x ∧ dense y)
    (sparseBit denseBit : V → Bool)
    (sparseCrosses : ∀ x y, A x y → sparseBit x ≠ sparseBit y)
    (denseCrosses : ∀ x y, B x y → denseBit x ≠ denseBit y) :
    ∃ bit : V → Bool, ∀ x y, A x y ∨ B x y → bit x ≠ bit y := by
  classical
  refine ⟨combinedBit A dense sparseBit denseBit, ?_⟩
  have atDense : ∀ x, dense x → combinedBit A dense sparseBit denseBit x = denseBit x := by
    intro x hx
    rw [combined_at_attachment (A := A) unique denseSink ⟨hx, 0, ⟨.nil x⟩⟩]
    rw [Bool.xor_self, Bool.false_xor]
  intro x y edge
  rcases edge with sparse | internal
  · have cut := sparseCrosses x y sparse
    by_cases hit : ∃ d, Attached A dense x d
    · obtain ⟨d, dx⟩ := hit
      have dy := attached_across (.inl sparse) dx
      rw [combined_at_attachment (A := A) unique denseSink dx,
        combined_at_attachment (A := A) unique denseSink dy]
      exact fun eq => cut (Bool.xor_left_inj.mp (Bool.xor_left_inj.mp eq))
    · have hy : ¬ ∃ d, Attached A dense y d := by
        rintro ⟨d, dy⟩
        exact hit ⟨d, attached_across (.inr sparse) dy⟩
      simpa [combinedBit, hit, hy] using cut
  · obtain ⟨dx, dy⟩ := denseEnds x y internal
    rw [atDense x dx, atDense y dy]
    exact denseCrosses x y internal

/-- The deterministic finish of Section 9 for a supplied vertex coloring, the
global sparse cut, and the cuts on all dense blocks. -/
theorem colorable_of_sparse_dense_cuts {G : Graph V} {q : Nat}
    (edges : EdgeColoring G (Fin q)) (vertices : VertexColoring G (Fin q))
    (inDegree : Completion.InDegreeAtMostOne edges vertices) (dense : V → Prop)
    (sparseBit denseBit : V → Bool)
    (sparseCrosses : ∀ x y, Completion.Arc edges vertices x y → ¬ dense x → sparseBit x ≠ sparseBit y)
    (denseInternal : ∀ x y, Completion.Arc edges vertices x y → dense x → dense y)
    (denseCrosses : ∀ x y, Completion.Arc edges vertices x y → dense x → denseBit x ≠ denseBit y) :
    TotalColorable G (q + 2) := by
  classical
  let A := fun x y => Completion.Arc edges vertices x y ∧ ¬ dense x
  let B := fun x y => Completion.Arc edges vertices x y ∧ dense x
  obtain ⟨bit, crosses⟩ := exists_combined_cut A B dense
    (fun hx hy => Completion.arc_out_unique hx.1 hy.1)
    (fun _ dx _ edge => edge.2 dx)
    (fun x y edge => ⟨edge.2, denseInternal x y edge.1 edge.2⟩) sparseBit denseBit
    (fun x y edge => sparseCrosses x y edge.1 edge.2)
    (fun x y edge => denseCrosses x y edge.1 edge.2)
  have arcCrosses : ∀ x y, Completion.Arc edges vertices x y → bit x ≠ bit y := by
    intro x y arc
    by_cases hx : dense x
    · exact crosses x y (.inr ⟨arc, hx⟩)
    · exact crosses x y (.inl ⟨arc, hx⟩)
  apply Completion.colorable_of_cut edges vertices inDegree bit
  rintro x y (arc | arc)
  · exact arcCrosses x y arc
  · exact Ne.symm (arcCrosses y x arc)

end SparseDense
end WeakTotalColoring
