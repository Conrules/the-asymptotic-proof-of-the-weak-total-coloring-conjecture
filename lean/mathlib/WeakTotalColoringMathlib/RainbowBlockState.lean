import WeakTotalColoringMathlib.RainbowBlockChoiceFamily
import WeakTotalColoringMathlib.SelectionFamilies

namespace WeakTotalColoring.Rainbow.BlockReplay

open NeutralSelection PointChoices
open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [DecidableEq V] [DecidableEq C] {G : Graph V}
variable (old : EdgeColoring G C) (data : B → BlockData V C) (bit : B → V → Bool)

def LocalColoring (b : B) :=
  Assignment ((data b).matrix old).Cell (fun r => bit b r.val) (bit b)

/-- Each stored value is a complete cut-crossing assignment of its
block. The values already present are proper across block boundaries. -/
structure Valid (s : B → Option (Value V C)) : Prop where
  locally : ∀ b v, s b = some v → ∃ a : LocalColoring old data bit b, (data b).assignmentColor a = v
  exterior : ∀ {b d v w x y c}, b ≠ d → s b = some v → s d = some w → G.Adj x y →
    v x = some c → w y ≠ some c

omit [DecidableEq V] [DecidableEq C] in
theorem valid_empty : Valid old data bit (fun _ => none) := by
  constructor
  · simp
  · intro b d v w x y c _ impossible
    cases impossible

omit [DecidableEq V] [DecidableEq C] in
theorem valid_restrict {s t : B → Option (Value V C)} (legal : Valid old data bit t)
    (keeps : ∀ b v, s b = some v → t b = some v) : Valid old data bit s where
  locally b v h := legal.locally b v (keeps b v h)
  exterior ne ha hb := legal.exterior ne (keeps _ _ ha) (keeps _ _ hb)

omit [DecidableEq V] [DecidableEq C] in
theorem valid_distinct {s : B → Option (Value V C)} (legal : Valid old data bit s)
    (b : B) (val : Value V C) (assigned : s b = some val) :
    ∀ x y c, val x = some c → val y = some c → x = y := by
  obtain ⟨a,rfl⟩ := legal.locally b val assigned
  intro x y c hx hy
  obtain ⟨xRow,xc⟩ := ((data b).assignmentColor_iff a x c).mp hx
  obtain ⟨yRow,yc⟩ := ((data b).assignmentColor_iff a y c).mp hy
  exact congrArg Subtype.val (a.color_unique (Subtype.ext (xc.trans yc.symm)))

omit [DecidableEq V] [DecidableEq C] in
theorem valid_row {s : B → Option (Value V C)} (legal : Valid old data bit s)
    {b : B} {val : Value V C} (assigned : s b = some val) {x : V} {c : C} (color : val x = some c) :
    x ∈ (data b).rows := by
  obtain ⟨a,rfl⟩ := legal.locally b val assigned
  exact ((data b).assignmentColor_iff a x c).mp color |>.choose

def currentLabel (owner : V → B) (s : B → Option (Value V C)) (x : V) : Option C :=
  (s (owner x)).bind (fun v => v x)

variable {old data bit}

omit [DecidableEq V] [DecidableEq C] in
theorem currentLabel_eq {owner : V → B} {s : B → Option (Value V C)}
    (inside : ∀ b x, x ∈ (data b).rows → owner x = b)
    (legal : Valid old data bit s) {b : B} {v : Value V C} (assigned : s b = some v)
    {x : V} {c : C} (label : v x = some c) : currentLabel owner s x = some c := by
  have belong := inside b x (valid_row old data bit legal assigned label)
  simp [currentLabel,belong,assigned,label]

variable [DecidableEq B]

theorem write_valid {owner : V → B} {s : B → Option (Value V C)}
    (inside : ∀ b x, x ∈ (data b).rows → owner x = b)
    (legal : Valid old data bit s) (b : B) (a : LocalColoring old data bit b)
    (safe : ∀ x y c, G.Adj x y → (data b).assignmentColor a x = some c → currentLabel owner s y ≠ some c) :
    Valid old data bit (writeValue s b ((data b).assignmentColor a)) := by
  constructor
  · intro d v chooses
    by_cases same : d = b
    · subst d
      have eq : (data b).assignmentColor a = v := by simpa [writeValue] using chooses
      exact ⟨a,eq⟩
    · exact legal.locally d v (by simpa [writeValue,same] using chooses)
  · intro d e f h x y c apart chosenD chosenE edge xLabel yLabel
    by_cases atD : d = b
    · subst d
      have equal : (data b).assignmentColor a = f := by simpa [writeValue] using chosenD
      have prev : s e = some h := by simpa [writeValue,apart.symm] using chosenE
      exact safe x y c edge (equal.symm ▸ xLabel) (currentLabel_eq inside legal prev yLabel)
    · by_cases atE : e = b
      · subst e
        have equal : (data b).assignmentColor a = h := by simpa [writeValue] using chosenE
        have prev : s d = some f := by simpa [writeValue,atD] using chosenD
        exact safe y x c (G.adj_symm edge) (equal.symm ▸ yLabel) (currentLabel_eq inside legal prev xLabel)
      · exact legal.exterior apart (by simpa [writeValue,atD] using chosenD)
          (by simpa [writeValue,atE] using chosenE) edge xLabel yLabel

variable (old data bit)

omit [DecidableEq V] [DecidableEq C] [DecidableEq B] in
/-- The completed coloring state gives a single legitimate selection
on the graph, whose new arcs are internal and cross their local cuts. -/
theorem selection_of_complete {s : B → Option (Value V C)} (legal : Valid old data bit s)
    (complete : ∀ b, ∃ v, s b = some v)
    (blocks : B → Finset V)
    (rowsInside : ∀ b, (data b).rows ⊆ blocks b)
    (headsInside : ∀ b, (data b).heads ⊆ blocks b)
    (disjoint : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (earlier : Selection old)
    (fresh : ∀ b x, x ∈ (data b).rows → ¬earlier.Domain x)
    (clear : ∀ b z, z ∈ (data b).heads → ∀ x, ¬earlier.HasArc x z)
    (allowed : ∀ b r c z, ((data b).matrix old).Cell r c z →
      ∀ x, G.Adj x r.val → earlier.colors.color x ≠ some c.val) :
    ∃ selected : Selection old, earlier.Compatibility selected ∧
      (∀ x, selected.Domain x ↔ ∃ b, x ∈ (data b).rows) ∧
      ∀ x z, selected.HasArc x z → ∃ b, x ∈ (data b).rows ∧ z ∈ (data b).heads ∧ bit b x ≠ bit b z := by
  let actual (b : B) : LocalColoring old data bit b :=
    (legal.locally b (complete b).choose (complete b).choose_spec).choose
  have valuesEq (b : B) : (data b).assignmentColor (actual b) = (complete b).choose :=
    (legal.locally b (complete b).choose (complete b).choose_spec).choose_spec
  let cells (b : B) := ((data b).presentation old).cell
  let parts (b : B) := (data b).assignmentSelection (actual b) (cells b)
  have rowMem {b : B} {x : V} (color : (parts b).Domain x) : x ∈ (data b).rows :=
    ((data b).assignmentSelection_domain (actual b) (cells b) x).mp color
  have headMem {b : B} {x z : V} (arc : (parts b).HasArc x z) : z ∈ (data b).heads :=
    (data b).assignmentSelection_head_mem (actual b) (cells b)
      (fun r c z cell => ((data b).matrix_cell_iff old r c z).mp cell |>.2.1) arc
  have compatible {b d : B} (different : b ≠ d) : (parts b).Compatibility (parts d) := {
    disjoint := fun left right => Finset.disjoint_left.mp (disjoint different)
      (rowsInside b (rowMem left)) (rowsInside d (rowMem right))
    adjacent := by
      intro x y c edge left right
      have left' : (data b).assignmentColor (actual b) x = some c := left
      have right' : (data d).assignmentColor (actual d) y = some c := right
      rw [valuesEq b] at left'
      rw [valuesEq d] at right'
      exact legal.exterior different (complete b).choose_spec (complete d).choose_spec edge left' right'
    heads := fun left right => Finset.disjoint_left.mp (disjoint different)
      (headsInside b (headMem left)) (headsInside d (headMem right)) }
  refine ⟨unionSelection parts compatible,compatible_union parts compatible earlier (fun b => ?_),?_,?_⟩
  · exact (data b).assignmentSelection_compatible (actual b) (cells b) earlier (fresh b)
      (fun r c z cell => clear b z (((data b).matrix_cell_iff old r c z).mp cell).2.1) (allowed b)
  · intro x
    constructor
    · rintro ⟨c,chosen⟩
      obtain ⟨b,hb⟩ := (unionSelection_color parts compatible x c).mp chosen
      exact ⟨b,rowMem ⟨c,hb⟩⟩
    · rintro ⟨b,row⟩
      obtain ⟨c,hc⟩ := ((data b).assignmentSelection_domain (actual b) (cells b) x).mpr row
      exact ⟨c,(unionSelection_color parts compatible x c).mpr ⟨b,hc⟩⟩
  · intro x z h
    obtain ⟨b,arc⟩ := (unionSelection_arc parts compatible x z).mp h
    exact ⟨b,rowMem ((parts b).head_colored arc),headMem arc,
      (data b).assignmentSelection_crosses (actual b) (cells b) arc⟩

end
end WeakTotalColoring.Rainbow.BlockReplay
