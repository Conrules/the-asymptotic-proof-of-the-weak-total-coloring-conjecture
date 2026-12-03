import WeakTotalColoring.PointChoices

namespace WeakTotalColoring.PointChoices

open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {I : Type w} {G : Graph V} {old : EdgeColoring G C}

theorem Selection.Compatibility.symm {a b : Selection old} (ok : a.Compatibility b) :
    b.Compatibility a where
  disjoint one two := ok.disjoint two one
  adjacent edge one two := ok.adjacent (G.adj_symm edge) two one
  heads one two := ok.heads two one

def Selection.empty (old : EdgeColoring G C) : Selection old where
  colors := { color := fun _ => none, proper := by simp }
  head := fun _ => none
  head_colored := by simp
  head_spec := by simp
  incoming_unique := by simp

theorem Selection.compatible_empty (a : Selection old) : a.Compatibility (Selection.empty old) where
  disjoint := by simp [Selection.Domain,Selection.empty]
  adjacent := by simp [Selection.empty]
  heads := by simp [Selection.HasArc,Selection.empty]

def Selection.restrictDomain (p : Selection old) (keep : V → Prop) : Selection old where
  colors := {
    color := fun x => if keep x then p.colors.color x else none
    proper := by
      intro x y c edge hx hy
      by_cases a : keep x <;> by_cases b : keep y <;> simp [a,b] at hx hy
      exact p.colors.proper edge hx hy }
  head := fun x => if keep x then p.head x else none
  head_colored := by
    intro x y hy
    by_cases h : keep x
    · simpa [h] using p.head_colored (show p.head x = some y by simpa [h] using hy)
    · simp [h] at hy
  head_spec := by
    intro x y c hc
    by_cases h : keep x
    · simpa [h] using p.head_spec (show p.colors.color x = some c by simpa [h] using hc)
    · simp [h] at hc
  incoming_unique := by
    intro x y z hx hy
    by_cases a : keep x <;> by_cases b : keep y <;> simp [a,b] at hx hy
    exact p.incoming_unique hx hy

theorem Selection.restrictDomain_domain (p : Selection old) (keep : V → Prop) (x : V) :
    (p.restrictDomain keep).Domain x ↔ keep x ∧ p.Domain x := by
  by_cases h : keep x <;> simp [Selection.Domain,Selection.restrictDomain,h]

theorem Selection.restrictDomain_arc (p : Selection old) (keep : V → Prop) (x y : V) :
    (p.restrictDomain keep).HasArc x y ↔ keep x ∧ p.HasArc x y := by
  by_cases h : keep x <;> simp [Selection.HasArc,Selection.restrictDomain,h]

theorem Selection.restrict_complement_compatible (p : Selection old) (dense : V → Prop) :
    (p.restrictDomain (fun x => ¬ dense x)).Compatibility (p.restrictDomain dense) where
  disjoint {x} a b := ((p.restrictDomain_domain _ x).mp a).1 ((p.restrictDomain_domain _ x).mp b).1
  adjacent := by
    intro x y c edge hx hy
    by_cases a : dense x <;> by_cases b : dense y <;> simp [Selection.restrictDomain,a,b] at hx hy
    exact p.colors.proper edge hx hy
  heads {x y z} left right := by
    obtain ⟨sparse, first⟩ := (p.restrictDomain_arc _ x z).mp left
    obtain ⟨dense, other⟩ := (p.restrictDomain_arc _ y z).mp right
    exact sparse (p.incoming_unique first other ▸ dense)

theorem Selection.totalColorable_of_sparse_dense_arcs {D : Nat} {edges : EdgeColoring G (Fin (D+1))}
    (p : Selection edges) (covered : ∀ x, p.Domain x) (dense : V → Prop)
    (sparseBit denseBit : V → Bool)
    (sparse : ∀ x y, p.HasArc x y → ¬dense x → sparseBit x ≠ sparseBit y)
    (internal : ∀ x y, p.HasArc x y → dense x → dense y)
    (crosses : ∀ x y, p.HasArc x y → dense x → denseBit x ≠ denseBit y) :
    TotalColorable G (D+3) := by
  let sparseP := p.restrictDomain (fun x => ¬dense x)
  let denseP := p.restrictDomain dense
  have all (x : V) : sparseP.Domain x ∨ denseP.Domain x := by
    by_cases present : dense x
    · exact .inr ((p.restrictDomain_domain _ x).mpr ⟨present,covered x⟩)
    · exact .inl ((p.restrictDomain_domain _ x).mpr ⟨present,covered x⟩)
  apply (Selection.sparseDenseWitness sparseP denseP (p.restrict_complement_compatible dense)
    all sparseBit denseBit ?_ ?_ ?_).totalColorable
  · intro x y arc
    obtain ⟨source,full⟩ := (p.restrictDomain_arc _ x y).mp arc
    exact sparse x y full source
  · intro x y arc
    obtain ⟨source,full⟩ := (p.restrictDomain_arc _ x y).mp arc
    exact crosses x y full source
  · intro x y arc
    obtain ⟨source,full⟩ := (p.restrictDomain_arc _ x y).mp arc
    exact (p.restrictDomain_domain _ y).mpr ⟨internal x y full source,covered y⟩

variable (parts : I → Selection old)
variable (compatible : ∀ {i j}, i ≠ j → (parts i).Compatibility (parts j))

private def unionValue {T : Type v} (v : I → Option T) : Option T :=
  if h : ∃ a, ∃ i, v i = some a then some h.choose else none

private theorem unionValue_spec {T : Type v} (v : I → Option T)
    (unique : ∀ i j a b, v i = some a → v j = some b → a=b) (a : T) :
    unionValue v = some a ↔ ∃ i, v i = some a := by
  by_cases existsAny : ∃ c, ∃ i, v i = some c
  · obtain ⟨w,hw⟩ := existsAny.choose_spec
    rw [unionValue,dif_pos existsAny,Option.some.injEq]
    exact ⟨fun eq => ⟨w,eq ▸ hw⟩, fun ⟨i,hi⟩ => unique w i _ _ hw hi⟩
  · rw [unionValue,dif_neg existsAny]
    constructor
    · intro no
      cases no
    · rintro ⟨i,hi⟩
      exact False.elim (existsAny ⟨a,i,hi⟩)

include compatible

private theorem same_source_owner {i j : I} (x : V) (inI : (parts i).Domain x) (inJ : (parts j).Domain x) :
    i = j := by
  by_cases same : i = j
  · exact same
  · exact False.elim ((compatible same).disjoint inI inJ)

private theorem union_color_spec (x : V) (c : C) :
    unionValue (fun i => (parts i).colors.color x) = some c ↔ ∃ i, (parts i).colors.color x = some c := by
  apply unionValue_spec
  intro i j a b ai bj
  have eq := same_source_owner parts compatible x ⟨a,ai⟩ ⟨b,bj⟩
  subst j
  exact Option.some.inj (ai.symm.trans bj)

private theorem union_head_spec (x y : V) :
    unionValue (fun i => (parts i).head x) = some y ↔ ∃ i, (parts i).head x = some y := by
  apply unionValue_spec
  intro i j a b ai bj
  have eq := same_source_owner parts compatible x ((parts i).head_colored ai) ((parts j).head_colored bj)
  subst j
  exact Option.some.inj (ai.symm.trans bj)

/-- Combine any family of compatible selections, preserving exactly
the chosen colors and heads from all its members. -/
def unionSelection : Selection old where
  colors := {
    color := fun x => unionValue (fun i => (parts i).colors.color x)
    proper := by
      intro x y c adjacent inX inY
      obtain ⟨i,hi⟩ := (union_color_spec parts compatible x c).mp inX
      obtain ⟨j,hj⟩ := (union_color_spec parts compatible y c).mp inY
      by_cases same : i = j
      · subst j
        exact (parts i).colors.proper adjacent hi hj
      · exact (compatible same).adjacent adjacent hi hj }
  head := fun x => unionValue (fun i => (parts i).head x)
  head_colored := by
    intro x y given
    obtain ⟨i,head⟩ := (union_head_spec parts compatible x y).mp given
    obtain ⟨c,color⟩ := (parts i).head_colored head
    exact ⟨c,(union_color_spec parts compatible x c).mpr ⟨i,color⟩⟩
  head_spec := by
    intro x y c given
    obtain ⟨i,atI⟩ := (union_color_spec parts compatible x c).mp given
    constructor
    · intro head
      obtain ⟨j,atJ⟩ := (union_head_spec parts compatible x y).mp head
      have same := same_source_owner parts compatible x ⟨c,atI⟩ ((parts j).head_colored atJ)
      subst j
      exact ((parts i).head_spec atI).mp atJ
    · exact fun cell => (union_head_spec parts compatible x y).mpr ⟨i,((parts i).head_spec atI).mpr cell⟩
  incoming_unique := by
    intro x y head hx hy
    obtain ⟨i,hi⟩ := (union_head_spec parts compatible x head).mp hx
    obtain ⟨j,hj⟩ := (union_head_spec parts compatible y head).mp hy
    by_cases same : i = j
    · subst j
      exact (parts i).incoming_unique hi hj
    · exact False.elim ((compatible same).heads hi hj)

theorem unionSelection_color (x : V) (c : C) :
    (unionSelection parts compatible).colors.color x = some c ↔ ∃ i, (parts i).colors.color x = some c :=
  union_color_spec parts compatible x c

theorem unionSelection_arc (x y : V) :
    (unionSelection parts compatible).HasArc x y ↔ ∃ i, (parts i).HasArc x y :=
  union_head_spec parts compatible x y

theorem compatible_union (earlier : Selection old)
    (good : ∀ i, earlier.Compatibility (parts i)) :
    earlier.Compatibility (unionSelection parts compatible) where
  disjoint := by
    intro x hEarlier hLater
    obtain ⟨c,hc⟩ := hLater
    obtain ⟨i,hi⟩ := (unionSelection_color parts compatible x c).mp hc
    exact (good i).disjoint hEarlier ⟨c,hi⟩
  adjacent := by
    intro x y c edge hEarlier hLater
    obtain ⟨i,hi⟩ := (unionSelection_color parts compatible y c).mp hLater
    exact (good i).adjacent edge hEarlier hi
  heads := by
    intro x y z hEarlier hLater
    obtain ⟨i,hi⟩ := (unionSelection_arc parts compatible y z).mp hLater
    exact (good i).heads hEarlier hi

end
end WeakTotalColoring.PointChoices
