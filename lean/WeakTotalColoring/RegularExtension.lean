import WeakTotalColoring.Basic

namespace WeakTotalColoring

namespace RegularExtension

private theorem nodup_flatMap {α : Type u} {β : Type v} (xs : List α) (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x, (f x).Nodup)
    (hdisj : ∀ x y, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hs⟩ := List.nodup_cons.mp hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf x, ih hs, ?_⟩
      intro a ha b hb hab
      subst b
      obtain ⟨y, hy, hb⟩ := List.mem_flatMap.mp hb
      exact hdisj x y (fun h => hx (h ▸ hy)) a ha hb

private def tupleList : (n : Nat) → List (Fin n → Fin 3)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange 3).flatMap fun a =>
      (tupleList n).map fun t => Fin.cases a (fun i => t i)

private theorem tupleList_complete (n : Nat) (t : Fin n → Fin 3) : t ∈ tupleList n := by
  induction n with
  | zero =>
      apply List.mem_singleton.mpr
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      apply List.mem_flatMap.mpr
      refine ⟨t 0, List.mem_finRange _, List.mem_map.mpr ⟨fun i => t i.succ, ih _, ?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem tupleList_nodup (n : Nat) : (tupleList n).Nodup := by
  induction n with
  | zero => simp [tupleList]
  | succ n ih =>
      unfold tupleList
      apply nodup_flatMap _ _ (List.nodup_finRange 3)
      · intro a
        exact ih.map _ (by
          intro t u hne heq
          apply hne
          funext i
          simpa using congrFun heq i.succ)
      · intro a b hab z ha hb
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨u, _, heq⟩ := List.mem_map.mp hb
        exact hab (by simpa using (congrFun heq 0).symm)

-- Each deficit index is a coordinate. Moving left to right advances that coordinate in
-- a 3-cycle, and moving right to left reverses it.
private def cycle (side : Bool) (a : Fin 3) : Fin 3 := if side then a - 1 else a + 1

private theorem cycle_ne (side : Bool) (a : Fin 3) : cycle side a ≠ a := by
  cases side <;> intro h <;> have hv := congrArg Fin.val h <;>
    simp [cycle, Fin.val_add, Fin.val_sub] at hv <;> omega

private theorem cycle_inv (side : Bool) (a : Fin 3) : cycle (!side) (cycle side a) = a := by
  cases side <;> apply Fin.ext <;> simp [cycle, Fin.val_add, Fin.val_sub] <;> omega

private theorem cycle_twice_ne (side : Bool) (a : Fin 3) : cycle side (cycle side a) ≠ a := by
  cases side <;> intro h <;> have hv := congrArg Fin.val h <;>
    simp [cycle, Fin.val_add, Fin.val_sub] at hv <;> omega

private def shift {n : Nat} (side : Bool) (a : Fin n → Fin 3) (i : Fin n) : Fin n → Fin 3 :=
  fun j => if j = i then cycle side (a j) else a j

private theorem shift_inv {n : Nat} {side : Bool} {a : Fin n → Fin 3} {i : Fin n} :
    shift (!side) (shift side a i) i = a := by
  funext j
  by_cases h : j = i <;> simp [shift, h, cycle_inv]

private theorem shift_injective {n : Nat} (side : Bool) (a : Fin n → Fin 3) :
    Function.Injective (shift side a) := by
  intro i j heq
  by_cases hne : i = j
  · exact hne
  · exact False.elim (cycle_ne side (a i) (by simpa [shift, hne] using congrFun heq i))

/-- Two distinct tuples on one side have at most one common neighbor. -/
private theorem unique_common_shift {n : Nat} {side : Bool} {a b : Fin n → Fin 3}
    (hab : a ≠ b) {i j k l : Fin n}
    (h₁ : shift side a i = shift side b j) (h₂ : shift side a k = shift side b l) :
    shift side a i = shift side a k := by
  have hij : i ≠ j := by
    intro heq
    subst j
    exact hab (by simpa only [shift_inv] using congrArg (fun t => shift (!side) t i) h₁)
  have hi : cycle side (a i) = b i := by simpa [shift, hij] using congrFun h₁ i
  by_cases hik : i = k
  · rw [hik]
  · by_cases hil : i = l
    · subst l
      have hi' : a i = cycle side (b i) := by simpa [shift, hik] using congrFun h₂ i
      exact False.elim (cycle_twice_ne side (a i) (hi ▸ hi'.symm))
    · have hi' : a i = b i := by simpa [shift, hik, hil] using congrFun h₂ i
      exact False.elim (cycle_ne side (a i) (hi.trans hi'.symm))

private abbrev Block (n : Nat) := Bool × (Fin n → Fin 3)

private def nextBlock {n : Nat} (a : Block n) (i : Fin n) : Block n :=
  (!a.1, shift a.1 a.2 i)

private theorem nextBlock_ne {n : Nat} (a : Block n) (i : Fin n) : nextBlock a i ≠ a := by
  intro h
  have hs := congrArg Prod.fst h
  cases a.1 <;> simp [nextBlock, *] at hs

private theorem nextBlock_inv {n : Nat} (a : Block n) (i : Fin n) :
    nextBlock (nextBlock a i) i = a := by
  apply Prod.ext
  · simp [nextBlock]
  · exact shift_inv

private theorem nextBlock_injective {n : Nat} (a : Block n) :
    Function.Injective (nextBlock a) :=
  fun _ _ h => shift_injective a.1 a.2 (congrArg Prod.snd h)

private theorem unique_common_block {n : Nat} {a b : Block n} (hne : a ≠ b)
    {i j k l : Fin n} (h₁ : nextBlock a i = nextBlock b j)
    (h₂ : nextBlock a k = nextBlock b l) : nextBlock a i = nextBlock a k := by
  have hside : a.1 = b.1 := by
    have hs := congrArg Prod.fst h₁
    simpa [nextBlock] using hs
  have htuple : a.2 ≠ b.2 := fun h => hne (Prod.ext hside h)
  apply Prod.ext
  · rfl
  have h₁' : shift a.1 a.2 i = shift a.1 b.2 j := by
    have h := congrArg Prod.snd h₁
    simpa [nextBlock, ← hside] using h
  have h₂' : shift a.1 a.2 k = shift a.1 b.2 l := by
    have h := congrArg Prod.snd h₂
    simpa [nextBlock, ← hside] using h
  exact unique_common_shift htuple h₁' h₂'

private def blockList (n : Nat) : List (Block n) :=
  [false, true].flatMap fun side => (tupleList n).map (fun a => (side, a))

private theorem blockList_complete (n : Nat) (a : Block n) : a ∈ blockList n := by
  apply List.mem_flatMap.mpr
  refine ⟨a.1, ?_, List.mem_map.mpr ⟨a.2, tupleList_complete _ _, rfl⟩⟩
  cases a.1 <;> simp

private theorem blockList_nodup (n : Nat) : (blockList n).Nodup := by
  unfold blockList
  apply nodup_flatMap _ _ (by simp)
  · intro side
    exact (tupleList_nodup n).map _ (fun _ _ hne h => hne (congrArg Prod.snd h))
  · intro x y hne a ha hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, _, h⟩ := List.mem_map.mp hb
    exact hne (congrArg Prod.fst h.symm)

private def extensionVertices (n : Nat) {V : Type u} (G : Graph V) : List (Block n × V) :=
  (blockList n).flatMap fun a => G.vertices.map (fun x => (a, x))

private theorem extensionVertices_nodup (n : Nat) {V : Type u} (G : Graph V) :
    (extensionVertices n G).Nodup := by
  unfold extensionVertices
  apply nodup_flatMap _ _ (blockList_nodup n)
  · intro a
    exact G.vertices_nodup.map _ (fun _ _ hne h => hne (congrArg Prod.snd h))
  · intro x y hne a ha hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, _, h⟩ := List.mem_map.mp hb
    exact hne (congrArg Prod.fst h.symm)

private def Outside {V : Type u} {n : Nat} (owner : Fin n → V) (x y : Block n × V) : Prop :=
  x.2 = y.2 ∧ ∃ i, owner i = x.2 ∧ nextBlock x.1 i = y.1

private theorem outside_symm {V : Type u} {n : Nat} {owner : Fin n → V} {x y : Block n × V}
    (h : Outside owner x y) : Outside owner y x := by
  obtain ⟨hxy, i, hi, hj⟩ := h
  refine ⟨hxy.symm, i, hi.trans hxy, ?_⟩
  rw [← hj, nextBlock_inv]

private theorem outside_ne {V : Type u} {n : Nat} {owner : Fin n → V} {x y : Block n × V}
    (h : Outside owner x y) : x.1 ≠ y.1 := by
  obtain ⟨_, i, _, hj⟩ := h
  intro hxy
  exact nextBlock_ne _ i (hj.trans hxy.symm)

private noncomputable def extension {V : Type u} {n : Nat} (G : Graph V)
    (owner : Fin n → V) : Graph (Block n × V) := by
  classical
  refine {
    adj := fun x y => decide ((x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ Outside owner x y)
    symm := ?_
    loopless := ?_
    vertices := extensionVertices n G
    vertices_nodup := extensionVertices_nodup n G
    mem_vertices := ?_
  }
  · intro x y
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor <;> rintro (h | h)
    · exact Or.inl ⟨h.1.symm, G.adj_symm h.2⟩
    · exact Or.inr (outside_symm h)
    · exact Or.inl ⟨h.1.symm, G.adj_symm h.2⟩
    · exact Or.inr (outside_symm h)
  · intro x
    simp only [decide_eq_false_iff_not, true_and]
    rintro (h | h)
    · exact G.adj_ne h rfl
    · exact outside_ne h rfl
  · intro x
    exact List.mem_flatMap.mpr
      ⟨x.1, blockList_complete _ _, List.mem_map.mpr ⟨x.2, G.mem_vertices _, rfl⟩⟩

private theorem adj_extension {V : Type u} {n : Nat} {G : Graph V} {owner : Fin n → V}
    {x y : Block n × V} : (extension G owner).Adj x y ↔
      (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ Outside owner x y := by
  classical
  exact decide_eq_true_iff

private def deficitOwners {V : Type u} (G : Graph V) (D : Nat) : List V :=
  G.vertices.flatMap fun x => List.replicate (D - G.degree x) x

private theorem count_replicate_owners {V : Type u} [DecidableEq V] (xs : List V)
    (count : V → Nat) (x : V) (hxs : xs.Nodup) :
    (xs.flatMap fun y => List.replicate (count y) y).countP (fun y => decide (y = x)) =
      if x ∈ xs then count x else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hxs
      rw [List.flatMap_cons, List.countP_append, List.countP_replicate, ih hys]
      by_cases h : y = x
      · subst y
        simp [hy]
      · simp [h, Ne.symm h]

private def owner {V : Type u} (G : Graph V) (D : Nat) : Fin (deficitOwners G D).length → V :=
  fun i => (deficitOwners G D)[i.val]

private theorem owner_count {V : Type u} [DecidableEq V] (G : Graph V) (D : Nat) (x : V) :
    ((List.finRange (deficitOwners G D).length).filter (fun i => decide (owner G D i = x))).length =
      D - G.degree x := by
  rw [← List.countP_eq_length_filter]
  change (List.finRange _).countP ((fun y : V => decide (y = x)) ∘ owner G D) = _
  rw [← List.countP_map]
  have hmap : (List.finRange (deficitOwners G D).length).map (owner G D) = deficitOwners G D := by
    simp only [List.finRange, List.map_ofFn, Function.comp_def, owner, List.ofFn_getElem]
  rw [hmap, deficitOwners, count_replicate_owners _ _ _ G.vertices_nodup, if_pos (G.mem_vertices x)]

private noncomputable def neighbors {V : Type u} {n : Nat} (G : Graph V) (owner : Fin n → V)
    (x : Block n × V) : List (Block n × V) := by
  classical
  exact ((G.vertices.filter (G.adj x.2)).map (fun y => (x.1, y))) ++
    (((List.finRange n).filter (fun i => decide (owner i = x.2))).map
      (fun i => (nextBlock x.1 i, x.2)))

private theorem neighbors_nodup {V : Type u} {n : Nat} (G : Graph V) (owner : Fin n → V)
    (x : Block n × V) : (neighbors G owner x).Nodup := by
  rw [neighbors, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (G.vertices_nodup.filter _).map _ (fun _ _ hne h => hne (congrArg Prod.snd h))
  · exact ((List.nodup_finRange n).filter _).map _
      (fun _ _ hne h => hne (nextBlock_injective _ (congrArg Prod.fst h)))
  · intro a ha b hb heq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact nextBlock_ne _ _ (congrArg Prod.fst heq.symm)

private theorem mem_neighbors {V : Type u} {n : Nat} {G : Graph V} {owner : Fin n → V}
    {x y : Block n × V} : y ∈ neighbors G owner x ↔ (extension G owner).Adj x y := by
  classical
  rw [adj_extension, neighbors, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨rfl, (List.mem_filter.mp hz).2⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, i, of_decide_eq_true (List.mem_filter.mp hi).2, rfl⟩
  · rintro (h | h)
    · exact Or.inl (List.mem_map.mpr
        ⟨y.2, List.mem_filter.mpr ⟨G.mem_vertices _, h.2⟩, Prod.ext h.1 rfl⟩)
    · obtain ⟨heq, i, ho, hb⟩ := h
      exact Or.inr (List.mem_map.mpr
        ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ho⟩, Prod.ext hb heq⟩)

private theorem degree_extension {V : Type u} (G : Graph V) (D : Nat)
    (h : ∀ x, G.degree x ≤ D) (x : Block (deficitOwners G D).length × V) :
    (extension G (owner G D)).degree x = D := by
  classical
  unfold Graph.degree
  have hp : ((extension G (owner G D)).vertices.filter ((extension G (owner G D)).adj x)).Perm
      (neighbors G (owner G D) x) := by
    apply (List.perm_ext_iff_of_nodup ((extension G (owner G D)).vertices_nodup.filter _)
      (neighbors_nodup _ _ _)).mpr
    intro y
    exact ⟨fun hy => mem_neighbors.mpr (List.mem_filter.mp hy).2, fun hy =>
      List.mem_filter.mpr ⟨(extension G (owner G D)).mem_vertices _, mem_neighbors.mp hy⟩⟩
  rw [hp.length_eq, neighbors, List.length_append, List.length_map, List.length_map,
    owner_count, ← Graph.degree]
  have hx := h x.2
  omega

private theorem outside_owner_unique {V : Type u} {n : Nat} {owner : Fin n → V}
    {a b : Block n} {x y : V} (hx : Outside owner (a, x) (b, x))
    (hy : Outside owner (a, y) (b, y)) : x = y := by
  obtain ⟨_, i, hi, hb⟩ := hx
  obtain ⟨_, j, hj, hb'⟩ := hy
  have heq := nextBlock_injective a (hb.trans hb'.symm)
  subst j
  exact hi.symm.trans hj

private theorem common_in_same_block {V : Type u} {n : Nat} {G : Graph V} {owner : Fin n → V}
    {x y z : Block n × V} (hsame : x.1 = y.1) (hne : x.2 ≠ y.2)
    (hx : (extension G owner).Adj x z) (hy : (extension G owner).Adj y z) :
    x.1 = z.1 ∧ G.Adj x.2 z.2 ∧ G.Adj y.2 z.2 := by
  rcases adj_extension.mp hx with hx | hx <;> rcases adj_extension.mp hy with hy | hy
  · exact ⟨hx.1, hx.2, hy.2⟩
  · exact False.elim (outside_ne hy (hsame.symm.trans hx.1))
  · exact False.elim (outside_ne hx (hsame.trans hy.1))
  · exact False.elim (hne (hx.1.trans hy.1.symm))

private theorem common_outside_of_same_vertex {V : Type u} {n : Nat}
    {G : Graph V} {owner : Fin n → V} {x y z : Block n × V}
    (hblock : x.1 ≠ y.1) (hvertex : x.2 = y.2)
    (hx : (extension G owner).Adj x z) (hy : (extension G owner).Adj y z) :
    Outside owner x z ∧ Outside owner y z := by
  rcases adj_extension.mp hx with hx | hx <;> rcases adj_extension.mp hy with hy | hy
  · exact False.elim (hblock (hx.1.trans hy.1.symm))
  · exact False.elim (G.adj_ne hx.2 (hvertex.trans hy.1))
  · exact False.elim (G.adj_ne hy.2 (hvertex.symm.trans hx.1))
  · exact ⟨hx, hy⟩

private theorem common_mixed_of_different_vertices {V : Type u} {n : Nat}
    {G : Graph V} {owner : Fin n → V} {x y z : Block n × V}
    (hblock : x.1 ≠ y.1) (hvertex : x.2 ≠ y.2)
    (hx : (extension G owner).Adj x z) (hy : (extension G owner).Adj y z) :
    (z = (x.1, y.2) ∧ Outside owner (x.1, y.2) y) ∨
      (z = (y.1, x.2) ∧ Outside owner x (y.1, x.2)) := by
  rcases adj_extension.mp hx with hx | hx <;> rcases adj_extension.mp hy with hy | hy
  · exact False.elim (hblock (hx.1.trans hy.1.symm))
  · have hz : z = (x.1, y.2) := Prod.ext hx.1.symm hy.1.symm
    exact Or.inl ⟨hz, hz ▸ outside_symm hy⟩
  · have hz : z = (y.1, x.2) := Prod.ext hy.1.symm hx.1.symm
    exact Or.inr ⟨hz, hz ▸ hx⟩
  · exact False.elim (hvertex (hx.1.trans hy.1.symm))

private theorem common_between_blocks_unique {V : Type u} {n : Nat} {G : Graph V}
    {owner : Fin n → V} {x y z t : Block n × V} (hblock : x.1 ≠ y.1)
    (hxz : (extension G owner).Adj x z) (hyz : (extension G owner).Adj y z)
    (hxt : (extension G owner).Adj x t) (hyt : (extension G owner).Adj y t) : z = t := by
  by_cases hvertex : x.2 = y.2
  · obtain ⟨⟨hz, i, _, hi⟩, _, j, _, hj⟩ :=
      common_outside_of_same_vertex hblock hvertex hxz hyz
    obtain ⟨⟨ht, k, _, hk⟩, _, l, _, hl⟩ :=
      common_outside_of_same_vertex hblock hvertex hxt hyt
    exact Prod.ext (hi.symm.trans ((unique_common_block hblock (hi.trans hj.symm)
      (hk.trans hl.symm)).trans hk)) (hz.symm.trans ht)
  · rcases common_mixed_of_different_vertices hblock hvertex hxz hyz with hz | hz <;>
      rcases common_mixed_of_different_vertices hblock hvertex hxt hyt with ht | ht
    · exact hz.1.trans ht.1.symm
    · exact False.elim (hvertex (outside_owner_unique ht.2 hz.2))
    · exact False.elim (hvertex (outside_owner_unique hz.2 ht.2))
    · exact hz.1.trans ht.1.symm

private theorem codegree_extension {V : Type u} {n : Nat} (G : Graph V) (owner : Fin n → V)
    (bound : Nat) (hG : ∀ x y, x ≠ y → G.codegree x y ≤ bound)
    (x y : Block n × V) (hne : x ≠ y) : (extension G owner).codegree x y ≤ max bound 1 := by
  let H := extension G owner
  let common := H.vertices.filter (fun z => H.adj x z && H.adj y z)
  change common.length ≤ max bound 1
  have hnd : common.Nodup := H.vertices_nodup.filter _
  have hadj : ∀ {z}, z ∈ common → H.Adj x z ∧ H.Adj y z := fun h =>
    Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  by_cases hblock : x.1 = y.1
  · have hvertex : x.2 ≠ y.2 := fun h => hne (Prod.ext hblock h)
    let source := G.vertices.filter (fun v => G.adj x.2 v && G.adj y.2 v)
    have hsub : common ⊆ source.map (fun v => (x.1, v)) := by
      intro z hz
      obtain ⟨heq, hx, hy⟩ := common_in_same_block hblock hvertex (hadj hz).1 (hadj hz).2
      exact List.mem_map.mpr ⟨z.2, List.mem_filter.mpr ⟨G.mem_vertices _,
        Bool.and_eq_true_iff.mpr ⟨hx, hy⟩⟩, Prod.ext heq rfl⟩
    calc
      common.length ≤ (source.map (fun v => (x.1, v))).length := hnd.length_le_of_subset hsub
      _ = G.codegree x.2 y.2 := List.length_map _
      _ ≤ bound := hG _ _ hvertex
      _ ≤ max bound 1 := Nat.le_max_left ..
  · have hunique : ∀ z t, z ∈ common → t ∈ common → z = t := fun _ _ hz ht =>
      common_between_blocks_unique hblock (hadj hz).1 (hadj hz).2 (hadj ht).1 (hadj ht).2
    calc
      common.length ≤ 1 := by
        cases h : common with
        | nil => simp
        | cons z zs =>
          have hsub : common ⊆ [z] := by
            intro t ht
            exact List.mem_singleton.mpr (hunique t z ht (h ▸ List.mem_cons_self))
          exact h ▸ hnd.length_le_of_subset hsub
      _ ≤ max bound 1 := Nat.le_max_right ..

end RegularExtension

/-- Every finite simple graph of maximum degree at most `D` embeds as an induced subgraph
    of a `D`-regular graph. Pairs in different copies of the original graph have at most one
    common neighbor. This is the pointwise form of Lemma 3.1. -/
theorem Graph.exists_regular_extension {V : Type u} (G : Graph V) (D bound : Nat)
    (hdegree : ∀ x, G.degree x ≤ D) (hcodegree : ∀ x y, x ≠ y → G.codegree x y ≤ bound) :
    ∃ (W : Type u) (H : Graph W), Nonempty (G.InducedEmbedding H) ∧ H.Regular D ∧
      ∀ x y, x ≠ y → H.codegree x y ≤ max bound 1 := by
  open RegularExtension in
  let H := extension G (owner G D)
  let a : Block (deficitOwners G D).length := (false, fun _ => 0)
  refine ⟨_, H, ⟨⟨fun x => (a, x), fun h => congrArg Prod.snd h, ?_⟩⟩,
    degree_extension G D hdegree, codegree_extension G (owner G D) bound hcodegree⟩
  intro x y
  rw [adj_extension]
  exact ⟨fun h => h.elim And.right (fun ho => False.elim (outside_ne ho rfl)),
    fun h => Or.inl ⟨rfl, h⟩⟩

end WeakTotalColoring
