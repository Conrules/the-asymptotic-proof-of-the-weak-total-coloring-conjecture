import WeakTotalColoring.Basic

namespace WeakTotalColoring

universe u v

namespace EdgeColoring

variable {V : Type u} {G : Graph V} {C : Type v} (coloring : EdgeColoring G C)

/-- The old colors on the edges incident to `v`. -/
def incidentColors (v : V) : List C :=
  (G.vertices.filter (G.adj v)).attach.map fun x =>
    coloring.color v x.val (List.mem_filter.mp x.property).2

@[simp] theorem incidentColors_length (v : V) : (coloring.incidentColors v).length = G.degree v := by
  simp [incidentColors, Graph.degree]

theorem incidentColors_nodup (v : V) : (coloring.incidentColors v).Nodup := by
  let neighbors := G.vertices.filter (G.adj v)
  have nd : (neighbors.attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]
    exact G.vertices_nodup.filter _
  have ndAttach : neighbors.attach.Nodup :=
    nd.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq))
  apply ndAttach.map
  intro x y ne
  exact coloring.proper v x.val y.val _ _ (fun same => ne (Subtype.ext same))

theorem mem_incidentColors {v : V} {c : C} : c ∈ coloring.incidentColors v ↔
    ∃ (x : V) (h : G.Adj v x), coloring.color v x h = c := by
  unfold incidentColors
  constructor
  · intro h
    obtain ⟨x, _, hc⟩ := List.mem_map.mp h
    exact ⟨x.val, (List.mem_filter.mp x.property).2, hc⟩
  · rintro ⟨x, h, hc⟩
    let neighbor : {x // x ∈ G.vertices.filter (G.adj v)} :=
      ⟨x, List.mem_filter.mpr ⟨G.mem_vertices x, h⟩⟩
    exact List.mem_map.mpr ⟨neighbor, List.mem_attach _ _, hc⟩

def IsMissing (v : V) (c : C) : Prop := ∀ x (h : G.Adj v x), coloring.color v x h ≠ c

theorem isMissing_iff_not_mem_incidentColors {v : V} {c : C} :
    coloring.IsMissing v c ↔ c ∉ coloring.incidentColors v := by
  rw [coloring.mem_incidentColors, IsMissing]
  constructor
  · rintro missing ⟨x, h, eq⟩
    exact missing x h eq
  · exact fun absent x h eq => absent ⟨x, h, eq⟩

/-- A color present at a vertex determines one neighbor, as in `P_c(v)`. -/
theorem unique_neighbor_of_not_missing {v : V} {c : C} (present : ¬ coloring.IsMissing v c) :
    ∃ (x : V) (h : G.Adj v x), coloring.color v x h = c ∧
      ∀ y (hy : G.Adj v y), coloring.color v y hy = c → y = x := by
  classical
  have mem : c ∈ coloring.incidentColors v := by
    by_cases hm : c ∈ coloring.incidentColors v
    · exact hm
    · exact False.elim (present (coloring.isMissing_iff_not_mem_incidentColors.mpr hm))
  obtain ⟨x, h, eq⟩ := coloring.mem_incidentColors.mp mem
  refine ⟨x, h, eq, ?_⟩
  intro y hy ey
  by_cases same : y = x
  · exact same
  · exact False.elim (coloring.proper v y x hy h same (ey.trans eq.symm))

variable {D : Nat} (old : EdgeColoring G (Fin (D + 1)))

/-- A regular graph with a `D + 1` edge coloring misses exactly one old color at each vertex. -/
theorem unique_missing_color (regular : G.Regular D) (v : V) :
    ∃ c, old.IsMissing v c ∧ ∀ b, old.IsMissing v b → b = c := by
  classical
  let allColors := List.finRange (D + 1)
  let used := old.incidentColors v
  let available := allColors.filter (fun c => !used.contains c)
  have partition : (allColors.filter used.contains ++ available).Perm allColors :=
    List.filter_append_perm used.contains allColors
  have usedPerm : (allColors.filter used.contains).Perm used := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (old.incidentColors_nodup v)).mpr
    intro c
    simp [used]
  have size := partition.length_eq
  have usedSize : used.length = D := (old.incidentColors_length v).trans (regular v)
  rw [List.length_append, usedPerm.length_eq, usedSize] at size
  have allSize : allColors.length = D + 1 := List.length_finRange
  have availableSize : available.length = 1 := by omega
  obtain ⟨c, found⟩ := List.length_eq_one_iff.mp availableSize
  have missing_iff : ∀ b, old.IsMissing v b ↔ b ∈ available := by
    intro b
    rw [old.isMissing_iff_not_mem_incidentColors]
    simp [available, allColors, used]
  exact ⟨c, (missing_iff c).mpr (by simp [found]), fun b missing => by
    simpa [found] using (missing_iff b).mp missing⟩

end EdgeColoring
end WeakTotalColoring
