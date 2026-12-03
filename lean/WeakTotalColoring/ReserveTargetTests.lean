import WeakTotalColoring.ReserveGeometry
import WeakTotalColoring.Rainbow
import WeakTotalColoring.NibbleLocality
import WeakTotalColoring.CleanupTests

namespace WeakTotalColoring.ReserveTargetTests

universe u v w

variable {V : Type u} {C : Type v} {G : Graph V} {old : EdgeColoring G C}
variable (missing : V → C)

/-- The neighbors of v whose missing color is c. -/
noncomputable def missingRow (v : V) (c : C) : List V :=
  open Classical in G.vertices.filter (fun x => G.adj v x && decide (missing x = c))

theorem mem_missingRow (v : V) (c : C) (x : V) :
    x ∈ missingRow (G := G) missing v c ↔ G.Adj v x ∧ missing x = c := by
  simp [missingRow, G.mem_vertices, Graph.Adj]

/-- Membership in the manuscript's A_z, before discarding the targets
already covered by main operations. -/
def InRow (old : EdgeColoring G C) (cap : Nat) (z x : V) : Prop :=
  G.Adj z x ∨ (x ≠ z ∧ ∃ v, G.Adj v x ∧ old.HeadCell v (missing x) z ∧
    (missingRow (G := G) missing v (missing x)).length ≤ cap)

noncomputable def row (old : EdgeColoring G C) (cap : Nat) (z : V) : List V :=
  open Classical in G.vertices.filter (fun x => decide (InRow missing old cap z x))

theorem mem_row (cap : Nat) (z x : V) :
    x ∈ row missing old cap z ↔ InRow missing old cap z x := by
  simp [row, G.mem_vertices]

theorem row_nodup (cap : Nat) (z : V) : (row missing old cap z).Nodup :=
  G.vertices_nodup.filter _

theorem adjacent_mem_row (cap : Nat) {z x : V} (h : G.Adj z x) :
    x ∈ row missing old cap z :=
  (mem_row missing cap z x).mpr (.inl h)

/-- Each neighbor of z contributes at most L further targets, so
A_z contains at most (L+1) times the maximum degree. -/
theorem row_length_le {D : Nat} (degree : ∀ v, G.degree v ≤ D) (cap : Nat) (z : V) :
    (row missing old cap z).length ≤ (cap+1)*D := by
  classical
  let neighbors := G.vertices.filter (G.adj z)
  let packet (v : V) : List V :=
    if hz : G.Adj v z then
      let xs := missingRow (G := G) missing v (old.color v z hz)
      if xs.length ≤ cap then xs else []
    else []
  have packet_le (v : V) : (packet v).length ≤ cap := by
    unfold packet
    split
    · dsimp only
      split
      · assumption
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  have contains : row missing old cap z ⊆ neighbors ++ neighbors.flatMap packet := by
    intro x hx
    rcases (mem_row missing cap z x).mp hx with h | ⟨_, v, adj, ⟨hz, color⟩, small⟩
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨G.mem_vertices _, h⟩)
    · apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨v, List.mem_filter.mpr ⟨G.mem_vertices _, G.adj_symm hz⟩, ?_⟩
      unfold packet
      rw [dif_pos hz]
      dsimp only
      rw [color, if_pos small]
      exact (mem_missingRow missing v (missing x) x).mpr ⟨adj, rfl⟩
  have first : neighbors.length ≤ D := degree z
  have last := Nibble.flatMap_length_le neighbors packet cap (fun v _ => packet_le v)
  calc
    _ ≤ (neighbors ++ neighbors.flatMap packet).length := (row_nodup missing cap z).length_le_of_subset contains
    _ = neighbors.length + (neighbors.flatMap packet).length := List.length_append
    _ ≤ D + D*cap := Nat.add_le_add first (Nat.le_trans last (Nat.mul_le_mul_right cap first))
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl

/-- Each fixed target belongs to at most two rows per neighbor,
counting one direct occurrence and one possible head of the missing color. -/
theorem target_test_multiplicity_le {D : Nat} (degree : ∀ v, G.degree v ≤ D)
    (cap : Nat) (x : V) :
    (G.vertices.filter (fun z => open Classical in decide (x ∈ row missing old cap z))).length ≤ 2*D := by
  classical
  let rows := G.vertices.filter (fun z => decide (x ∈ row missing old cap z))
  let neighbors := G.vertices.filter (G.adj x)
  let head (v : V) : Option V :=
    if h : ∃ z, old.HeadCell v (missing x) z then some (Classical.choose h) else none
  have contains : rows ⊆ neighbors ++ neighbors.filterMap head := by
    intro z hz
    have mem : x ∈ row missing old cap z := of_decide_eq_true (List.mem_filter.mp hz).2
    rcases (mem_row missing cap z x).mp mem with direct | ⟨_, v, adj, cell, _⟩
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨G.mem_vertices _, G.adj_symm direct⟩)
    · apply List.mem_append_right
      refine List.mem_filterMap.mpr ⟨v, List.mem_filter.mpr ⟨G.mem_vertices _, G.adj_symm adj⟩, ?_⟩
      let existsHead : ∃ y, old.HeadCell v (missing x) y := ⟨z, cell⟩
      have same := old.headCell_unique_head (Classical.choose_spec existsHead) cell
      unfold head
      rw [dif_pos existsHead, same]
  have distinct : rows.Nodup := G.vertices_nodup.filter _
  have h := distinct.length_le_of_subset contains
  have deg : neighbors.length ≤ D := degree x
  have second := List.length_filterMap_le head neighbors
  calc
    rows.length ≤ (neighbors ++ neighbors.filterMap head).length := h
    _ = neighbors.length + (neighbors.filterMap head).length := List.length_append
    _ ≤ D+D := Nat.add_le_add deg (Nat.le_trans second deg)
    _ = _ := by omega

/-- The first endpoint of a reserve gamma edge contributes via N(z).
The terminal endpoint contributes via the small missing-color row. -/
theorem reserve_target_mem_of_endpoint {n : Nat} (pool : ReserveGeometry old missing n)
    (cap : Nat) (absent : ∀ x y (h : G.Adj x y), old.color x y h ≠ missing x)
    (x : Fin n) (i : Fin (pool.count x))
    (small : (missingRow (G := G) missing (pool.center x i) (missing (pool.target x))).length ≤ cap)
    {z : V} (uses : pool.options.uses ⟨x,i⟩ z) :
    pool.target x ∈ row missing old cap z := by
  apply (mem_row missing cap z (pool.target x)).mpr
  change pool.center x i = z ∨ pool.terminal x i = z at uses
  rcases uses with center | terminal
  · exact .inl (center ▸ pool.target_adj x i)
  · have different : pool.target x ≠ pool.terminal x i := by
      intro eq
      have adj := pool.terminal_adj x i
      exact absent (pool.terminal x i) (pool.center x i) (G.adj_symm adj)
        ((old.symm _ _ adj).symm.trans ((pool.shifted x i).trans (congrArg missing eq)))
    exact .inr ⟨fun eq => different (eq.trans terminal.symm), pool.center x i, pool.target_adj x i,
      terminal ▸ (show old.HeadCell (pool.center x i) (missing (pool.target x)) (pool.terminal x i) from
        ⟨pool.terminal_adj x i, pool.shifted x i⟩), small⟩

variable {S : Type w}

/-- The Section 13 test at z consists of the target slots of A_z. -/
noncomputable def slotRow (old : EdgeColoring G C) (cap : Nat) (targetSlot : V → S) (z : V) : List S :=
  (row missing old cap z).map targetSlot

theorem slotRow_nodup (cap : Nat) (targetSlot : V → S)
    (injective : ∀ {x y}, targetSlot x = targetSlot y → x = y) (z : V) :
    (slotRow missing old cap targetSlot z).Nodup := by
  apply List.pairwise_map.mpr
  apply (row_nodup missing cap z).imp
  intro x y different eq
  exact different (injective eq)

theorem slotRow_length_le {D : Nat} (degree : ∀ x, G.degree x ≤ D)
    (cap : Nat) (targetSlot : V → S) (z : V) :
    (slotRow missing old cap targetSlot z).length ≤ (cap+1)*D := by
  simpa only [slotRow, List.length_map] using row_length_le missing degree cap z

theorem slotRow_is_target (cap : Nat) (targetSlot : V → S) (target : S → Bool)
    (allTarget : ∀ x, target (targetSlot x) = true) (z : V) :
    ∀ s ∈ slotRow missing old cap targetSlot z, target s = true := by
  intro s member
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp member
  exact allTarget x

/-- Injecting the vertices as target slots preserves the 2D bound on
how many tests can contain any single slot. -/
theorem slot_test_multiplicity_le {D : Nat} (degree : ∀ x, G.degree x ≤ D)
    (cap : Nat) (targetSlot : V → S) (injective : ∀ {x y}, targetSlot x = targetSlot y → x = y)
    (s : S) :
    (ConflictCleanup.testsAtSlot G.vertices (slotRow missing old cap targetSlot) s).length ≤ 2*D := by
  classical
  unfold ConflictCleanup.testsAtSlot
  by_cases onTarget : ∃ x, targetSlot x = s
  · obtain ⟨x, rfl⟩ := onTarget
    have agrees : ∀ z, targetSlot x ∈ slotRow missing old cap targetSlot z ↔
        x ∈ row missing old cap z := by
      intro z
      constructor
      · intro h
        obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
        exact (injective eq) ▸ hy
      · intro h
        exact List.mem_map.mpr ⟨x, h, rfl⟩
    have filters : (G.vertices.filter (fun z => decide (targetSlot x ∈ slotRow missing old cap targetSlot z))) =
        (G.vertices.filter (fun z => decide (x ∈ row missing old cap z))) := by
      apply List.filter_congr
      intro z _
      exact decide_eq_decide.mpr (agrees z)
    rw [filters]
    exact target_test_multiplicity_le missing degree cap x
  · have empty : (G.vertices.filter (fun z => decide (s ∈ slotRow missing old cap targetSlot z))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z _ yes
      have member : s ∈ slotRow missing old cap targetSlot z := of_decide_eq_true yes
      obtain ⟨x, _, hx⟩ := List.mem_map.mp member
      exact onTarget ⟨x,hx⟩
    rw [empty]
    exact Nat.zero_le _

end WeakTotalColoring.ReserveTargetTests
