import WeakTotalColoring.FiniteTrials

namespace WeakTotalColoring.StarSegmentation

/-- The index of the piece containing a leaf. The offset chooses an arc residue class. -/
def pathPieceIndex (n L : Nat) (offset : Fin L) (leaf : Nat) : Nat :=
  if n ≤ L then 0 else (leaf + (L - 1 - offset.val)) / L

/-- A path arc runs from leaf `i` to leaf `i + 1`. -/
def pathCut (n L : Nat) (offset : Fin L) (arc : Fin (n - 1)) : Bool :=
  if n ≤ L then false else decide (arc.val % L = offset.val)

private theorem next_div_diff_iff {i L : Nat} (hL : 0 < L) :
    (i + 1) / L ≠ i / L ↔ i % L = L - 1 := by
  let r := i % L
  let q := i / L
  have hr : r < L := Nat.mod_lt _ hL
  have hi : i = L * q + r := (Nat.div_add_mod i L).symm
  have hnext : i + 1 = L * q + (r + 1) := by omega
  change (i + 1) / L ≠ q ↔ r = L - 1
  rw [hnext, Nat.mul_add_div hL]
  by_cases hmax : r = L - 1
  · have hsum : r + 1 = L := by omega
    rw [hsum, Nat.div_self hL]
    simp [hmax]
  · have hsum : r + 1 < L := by omega
    simp [hmax, Nat.div_eq_of_lt hsum]

private theorem shifted_mod_iff {L : Nat} (offset : Fin L) (i : Nat) :
    (i + (L - 1 - offset.val)) % L = L - 1 ↔ i % L = offset.val := by
  have hL := offset.pos
  have hm : i % L < L := Nat.mod_lt i hL
  have ho := offset.isLt
  let shift := L - 1 - offset.val
  have hshift : shift < L := by omega
  change (i + shift) % L = L - 1 ↔ i % L = offset.val
  rw [Nat.add_mod, Nat.mod_eq_of_lt hshift]
  let r := i % L + shift
  change r % L = L - 1 ↔ i % L = offset.val
  by_cases hr : r < L
  · rw [Nat.mod_eq_of_lt hr]
    omega
  · have hsub : r - L < L := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hr), Nat.mod_eq_of_lt hsub]
    omega

/-- The residue-class cuts are exactly the boundaries of the index pieces. -/
theorem pathCut_iff_piece_change (n L : Nat) (offset : Fin L) (arc : Fin (n - 1)) :
    pathCut n L offset arc = true ↔
      pathPieceIndex n L offset (arc.val + 1) ≠ pathPieceIndex n L offset arc.val := by
  by_cases short : n ≤ L
  · simp [pathCut, pathPieceIndex, short]
  · simp only [pathCut, pathPieceIndex, if_neg short, decide_eq_true_iff]
    rw [show arc.val + 1 + (L - 1 - offset.val) = (arc.val + (L - 1 - offset.val)) + 1 by omega]
    rw [next_div_diff_iff offset.pos, shifted_mod_iff]

theorem pathPieceIndex_mono {n L : Nat} (offset : Fin L) {a b : Nat} (h : a ≤ b) :
    pathPieceIndex n L offset a ≤ pathPieceIndex n L offset b := by
  by_cases short : n ≤ L
  · simp [pathPieceIndex, short]
  · simp only [pathPieceIndex, if_neg short]
    exact Nat.div_le_div_right (Nat.add_le_add_right h _)

/-- A piece is a contiguous interval in the linear leaf order. -/
theorem pathPieceIndex_between {n L : Nat} (offset : Fin L) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (ends : pathPieceIndex n L offset a = pathPieceIndex n L offset c) :
    pathPieceIndex n L offset b = pathPieceIndex n L offset a := by
  apply Nat.le_antisymm _ (pathPieceIndex_mono offset hab)
  rw [ends]
  exact pathPieceIndex_mono offset hbc

/-- The leaves in a path segment, in their original order. -/
def pathPiece (n L : Nat) (offset : Fin L) (piece : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun leaf => decide (pathPieceIndex n L offset leaf.val = piece))

@[simp] theorem mem_pathPiece {n L : Nat} (offset : Fin L) (piece : Nat) (leaf : Fin n) :
    leaf ∈ pathPiece n L offset piece ↔ pathPieceIndex n L offset leaf.val = piece := by
  simp [pathPiece]

private theorem length_le_of_injective_labels {n L : Nat} (xs : List (Fin n)) (nodup : xs.Nodup)
    (label : Fin n → Fin L) (distinct : ∀ a ∈ xs, ∀ b ∈ xs, label a = label b → a = b) :
    xs.length ≤ L := by
  have hattach : xs.attach.Nodup := by
    have hn : (xs.attach.map Subtype.val).Nodup := by simpa using nodup
    exact hn.of_map Subtype.val (fun _ _ ne heq => ne (congrArg Subtype.val heq))
  let labels := xs.attach.map (fun leaf => label leaf.val)
  have hn : labels.Nodup := hattach.map _ (fun a b ne heq => ne (Subtype.ext
    (distinct a.val a.property b.val b.property heq)))
  have hle := hn.length_le_of_subset (l₂ := List.finRange L) (fun label _ => List.mem_finRange label)
  simpa [labels] using hle

private theorem eq_of_piece_and_residue {n L : Nat} (offset : Fin L) (long : ¬n ≤ L) {a b : Nat}
    (hpiece : pathPieceIndex n L offset a = pathPieceIndex n L offset b)
    (hresidue : (a + (L - 1 - offset.val)) % L = (b + (L - 1 - offset.val)) % L) : a = b := by
  let shift := L - 1 - offset.val
  simp only [pathPieceIndex, if_neg long] at hpiece
  have ha := Nat.div_add_mod (a + shift) L
  have hb := Nat.div_add_mod (b + shift) L
  change (a + shift) / L = (b + shift) / L at hpiece
  change (a + shift) % L = (b + shift) % L at hresidue
  rw [hpiece] at ha
  omega

/-- Every residue-class segment contains at most `L` leaves. -/
theorem pathPiece_length_le (n L : Nat) (offset : Fin L) (piece : Nat) :
    (pathPiece n L offset piece).length ≤ L := by
  by_cases short : n ≤ L
  · exact Nat.le_trans (List.length_filter_le ..) (by simpa using short)
  · let shift := L - 1 - offset.val
    let label := fun leaf : Fin n => (⟨(leaf.val + shift) % L, Nat.mod_lt _ offset.pos⟩ : Fin L)
    apply length_le_of_injective_labels _ ((List.nodup_finRange n).filter _) label
    intro a ha b hb heq
    have ha' := (mem_pathPiece offset piece a).mp ha
    have hb' := (mem_pathPiece offset piece b).mp hb
    exact Fin.ext (eq_of_piece_and_residue offset short (ha'.trans hb'.symm) (congrArg Fin.val heq))

private theorem residue_mass (L : Nat) (hL : 0 < L) (i : Nat) :
    (FiniteProbability.uniformFin L hL).mass (fun offset => decide (i % L = offset.val)) =
      1 / (L : Rat) := by
  let residue : Fin L := ⟨i % L, Nat.mod_lt _ hL⟩
  have hevent : (fun offset : Fin L => decide (i % L = offset.val)) =
      (fun offset : Fin L => decide (offset = residue)) := by
    funext offset
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun eq => Fin.ext eq.symm, fun eq => (congrArg Fin.val eq).symm⟩
  rw [hevent, FiniteProbability.uniformFin_mass_eq]

/-- For a long path, every arc is in its cut residue with exact probability `1 / L`.
    The construction leaves short paths intact. -/
theorem pathCut_mass (n L : Nat) (hL : 0 < L) (arc : Fin (n - 1)) :
    (FiniteProbability.uniformFin L hL).mass (fun offset => pathCut n L offset arc) =
      if n ≤ L then 0 else 1 / (L : Rat) := by
  by_cases short : n ≤ L
  · simp only [pathCut, if_pos short, FiniteProbability.mass_const, Bool.false_eq_true, if_false]
  · simpa only [pathCut, if_neg short] using residue_mass L hL arc.val

/-- The linear order of a cycle after cutting `opening → opening + 1`. -/
def openedIndex {n : Nat} (opening leaf : Fin n) : Nat :=
  if leaf.val ≤ opening.val then n - (opening.val + 1) + leaf.val else leaf.val - (opening.val + 1)

def cycleNext {n : Nat} (leaf : Fin n) : Fin n :=
  if h : leaf.val + 1 < n then ⟨leaf.val + 1, h⟩ else ⟨0, leaf.pos⟩

theorem openedIndex_lt {n : Nat} (opening leaf : Fin n) : openedIndex opening leaf < n := by
  have ho := opening.isLt
  have hl := leaf.isLt
  unfold openedIndex
  split <;> omega

theorem openedIndex_injective {n : Nat} (opening : Fin n) : Function.Injective (openedIndex opening) := by
  intro a b heq
  have ho := opening.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold openedIndex at heq
  apply Fin.ext
  split at heq <;> split at heq <;> omega

theorem openedIndex_opening {n : Nat} (opening : Fin n) : openedIndex opening opening = n - 1 := by
  have ho := opening.isLt
  simp [openedIndex]
  omega

theorem openedIndex_after_opening {n : Nat} (opening : Fin n) : openedIndex opening (cycleNext opening) = 0 := by
  have ho := opening.isLt
  unfold cycleNext
  split <;> unfold openedIndex <;> simp only <;> split <;> omega

theorem openedIndex_next {n : Nat} (opening arc : Fin n) (other : opening ≠ arc) :
    openedIndex opening (cycleNext arc) = openedIndex opening arc + 1 := by
  have ho := opening.isLt
  have ha := arc.isLt
  have hne : opening.val ≠ arc.val := fun heq => other (Fin.ext heq)
  unfold cycleNext
  split <;> unfold openedIndex <;> simp only <;> split <;> split <;> omega

/-- Convert a leaf index along the opened path back to its original cycle index. -/
def restoreIndex {n : Nat} (opening index : Fin n) : Fin n :=
  if h : opening.val + 1 + index.val < n then ⟨opening.val + 1 + index.val, h⟩
  else ⟨opening.val + 1 + index.val - n, by
    have ho := opening.isLt
    have hi := index.isLt
    omega⟩

theorem openedIndex_restoreIndex {n : Nat} (opening index : Fin n) :
    openedIndex opening (restoreIndex opening index) = index.val := by
  have ho := opening.isLt
  have hi := index.isLt
  unfold restoreIndex
  split <;> unfold openedIndex <;> simp only <;> split <;> omega

theorem restoreIndex_openedIndex {n : Nat} (opening leaf : Fin n) :
    restoreIndex opening ⟨openedIndex opening leaf, openedIndex_lt opening leaf⟩ = leaf :=
  openedIndex_injective opening (openedIndex_restoreIndex opening _)

theorem restoreIndex_injective {n : Nat} (opening : Fin n) : Function.Injective (restoreIndex opening) := by
  intro a b heq
  have hi := congrArg (openedIndex opening) heq
  rw [openedIndex_restoreIndex, openedIndex_restoreIndex] at hi
  exact Fin.ext hi

theorem cycleNext_restoreIndex {n : Nat} (opening index : Fin n) (h : index.val + 1 < n) :
    cycleNext (restoreIndex opening index) = restoreIndex opening ⟨index.val + 1, h⟩ := by
  have hne : opening ≠ restoreIndex opening index := by
    intro heq
    have hi := congrArg (openedIndex opening) heq
    rw [openedIndex_opening, openedIndex_restoreIndex] at hi
    omega
  apply openedIndex_injective opening
  rw [openedIndex_next opening _ hne, openedIndex_restoreIndex, openedIndex_restoreIndex]

def cyclePieceIndex {n L : Nat} (opening : Fin n) (offset : Fin L) (leaf : Fin n) : Nat :=
  pathPieceIndex n L offset (openedIndex opening leaf)

/-- The leaves of a cycle piece in the order starting immediately after the opening. -/
def cyclePiece {n L : Nat} (opening : Fin n) (offset : Fin L) (piece : Nat) : List (Fin n) :=
  (pathPiece n L offset piece).map (restoreIndex opening)

@[simp] theorem mem_cyclePiece {n L : Nat} (opening : Fin n) (offset : Fin L) (piece : Nat) (leaf : Fin n) :
    leaf ∈ cyclePiece opening offset piece ↔ cyclePieceIndex opening offset leaf = piece := by
  rw [cyclePiece, List.mem_map]
  constructor
  · rintro ⟨index, hm, rfl⟩
    rw [cyclePieceIndex, openedIndex_restoreIndex]
    exact (mem_pathPiece offset piece index).mp hm
  · intro hm
    let index : Fin n := ⟨openedIndex opening leaf, openedIndex_lt opening leaf⟩
    exact ⟨index, (mem_pathPiece offset piece index).mpr hm, restoreIndex_openedIndex opening leaf⟩

/-- Opening and cutting a cycle gives bounded pieces. A short cycle is one piece. -/
theorem cyclePiece_length_le {n L : Nat} (opening : Fin n) (offset : Fin L) (piece : Nat) :
    (cyclePiece opening offset piece).length ≤ L := by
  rw [cyclePiece, List.length_map]
  exact pathPiece_length_le n L offset piece

def cycleCut {n L : Nat} (opening : Fin n) (offset : Fin L) (arc : Fin n) : Bool :=
  if n ≤ L then false else if opening = arc then true else decide (openedIndex opening arc % L = offset.val)

/-- A cut cycle has its opening boundary and the residue-class boundaries of the opened path. -/
theorem cycleCut_iff_piece_change {n L : Nat} (opening : Fin n) (offset : Fin L) (arc : Fin n) :
    cycleCut opening offset arc = true ↔
      cyclePieceIndex opening offset (cycleNext arc) ≠ cyclePieceIndex opening offset arc := by
  by_cases short : n ≤ L
  · simp [cycleCut, cyclePieceIndex, pathPieceIndex, short]
  · by_cases same : opening = arc
    · subst arc
      simp only [cycleCut, if_neg short, eq_self, if_true, true_iff]
      unfold cyclePieceIndex
      rw [openedIndex_after_opening, openedIndex_opening]
      simp only [pathPieceIndex, if_neg short, Nat.zero_add]
      have h := offset.isLt
      have hshift : L - 1 - offset.val < L := by omega
      rw [Nat.div_eq_of_lt hshift]
      have hpos := Nat.div_pos (show L ≤ n - 1 + (L - 1 - offset.val) by omega) offset.pos
      exact Nat.ne_of_lt hpos
    · have han := openedIndex_lt opening arc
      have hnonLast : openedIndex opening arc ≠ n - 1 := fun heq =>
        same (openedIndex_injective opening ((openedIndex_opening opening).trans heq.symm))
      have hidx : openedIndex opening arc < n - 1 := by omega
      let localArc : Fin (n - 1) := ⟨openedIndex opening arc, hidx⟩
      simpa only [cycleCut, if_neg same, if_neg short, cyclePieceIndex, openedIndex_next opening arc same,
        pathCut, localArc] using pathCut_iff_piece_change n L offset localArc

private theorem cycleCut_conditional_mass {n L : Nat} (hL : 0 < L) (long : ¬n ≤ L)
    (opening arc : Fin n) : (FiniteProbability.uniformFin L hL).mass (fun offset => cycleCut opening offset arc) =
      if opening = arc then 1 else 1 / (L : Rat) := by
  by_cases same : opening = arc
  · simp only [cycleCut, if_neg long, if_pos same, FiniteProbability.mass_univ]
  · simpa only [cycleCut, if_neg long, if_neg same] using residue_mass L hL (openedIndex opening arc)

/-- For a long cycle, the opening has probability `1/n`, and the independent residue cut has
    probability `1/L` conditional on any other opening. -/
theorem cycleCut_mass {n L : Nat} (hL : 0 < L) (arc : Fin n) :
    ((FiniteProbability.uniformFin n arc.pos).product (FiniteProbability.uniformFin L hL)).mass
      (fun draw => cycleCut draw.1 draw.2 arc) =
      if n ≤ L then 0 else 1 / (L : Rat) + (1 / (n : Rat)) * (1 - 1 / (L : Rat)) := by
  by_cases short : n ≤ L
  · simp only [cycleCut, if_pos short, FiniteProbability.mass_const, Bool.false_eq_true, if_false]
  · rw [if_neg short, FiniteProbability.mass_product]
    let p : Rat := 1 / (L : Rat)
    let hit : Fin n → Bool := fun opening => decide (opening = arc)
    have hw : (fun opening => (FiniteProbability.uniformFin L hL).mass
          (fun offset => cycleCut opening offset arc)) =
        fun opening => p + (if hit opening then 1 else 0) * (1 - p) := by
      funext opening
      rw [cycleCut_conditional_mass hL short opening arc]
      by_cases same : opening = arc
      · have hh : hit opening = true := decide_eq_true same
        rw [if_pos same, if_pos hh, Rat.one_mul, Rat.add_comm, Rat.sub_add_cancel]
      · have hh : hit opening ≠ true := fun h => same (of_decide_eq_true h)
        rw [if_neg same, if_neg hh, Rat.zero_mul, Rat.add_zero]
    rw [hw, FiniteProbability.expectation_add, FiniteProbability.expectation_const,
      FiniteProbability.expectation_mul_right, FiniteProbability.expectation_indicator]
    change p + (FiniteProbability.uniformFin n arc.pos).mass (fun opening => decide (opening = arc)) * (1 - p) = _
    rw [FiniteProbability.uniformFin_mass_eq]

private theorem one_div_nonneg (n : Nat) (hn : 0 < n) : 0 ≤ (1 : Rat) / (n : Rat) := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn))

theorem pathCut_mass_le_one_div (n L : Nat) (hL : 0 < L) (arc : Fin (n - 1)) :
    (FiniteProbability.uniformFin L hL).mass (fun offset => pathCut n L offset arc) ≤ 1 / (L : Rat) := by
  rw [pathCut_mass]
  by_cases short : n ≤ L
  · rw [if_pos short]
    exact one_div_nonneg L hL
  · rw [if_neg short]
    exact Rat.le_refl

private theorem one_div_le_of_le {n L : Nat} (hL : 0 < L) (h : L ≤ n) :
    (1 : Rat) / (n : Rat) ≤ (1 : Rat) / (L : Rat) := by
  have npos : 0 < n := Nat.lt_of_lt_of_le hL h
  have hLpos := Rat.natCast_pos.mpr hL
  have hnpos := Rat.natCast_pos.mpr npos
  apply Rat.le_of_mul_le_mul_right (c := (n : Rat)) _ hnpos
  rw [Rat.div_mul_cancel (a := (1 : Rat)) (Rat.ne_of_gt hnpos)]
  calc
    (1 : Rat) = (1 / (L : Rat)) * (L : Rat) := (Rat.div_mul_cancel (Rat.ne_of_gt hLpos)).symm
    _ ≤ (1 / (L : Rat)) * (n : Rat) := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr h) (one_div_nonneg L hL)

/-- Every arc is cut with probability at most `2/L`; short cycles are left intact. -/
theorem cycleCut_mass_le_two_div {n L : Nat} (hL : 0 < L) (arc : Fin n) :
    ((FiniteProbability.uniformFin n arc.pos).product (FiniteProbability.uniformFin L hL)).mass
      (fun draw => cycleCut draw.1 draw.2 arc) ≤ (2 : Rat) / (L : Rat) := by
  rw [cycleCut_mass]
  by_cases short : n ≤ L
  · rw [if_pos short, Rat.div_def]
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hL)))
  · rw [if_neg short]
    let p : Rat := 1 / (L : Rat)
    let t : Rat := 1 / (n : Rat)
    have hp : 0 ≤ p := one_div_nonneg L hL
    have htp : t ≤ p := one_div_le_of_le hL (by omega)
    have hsurvival : 1 - p ≤ 1 := Rat.sub_right_le_iff_le_add.mpr (by
      have h : (1 : Rat) + 0 ≤ 1 + p := Rat.add_le_add_left.mpr hp
      simpa only [Rat.add_zero] using h)
    have ht : t * (1 - p) ≤ t := by
      simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hsurvival (one_div_nonneg n arc.pos)
    have htwo : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
    change p + t * (1 - p) ≤ (2 : Rat) / (L : Rat)
    calc
      p + t * (1 - p) ≤ p + t := Rat.add_le_add_left.mpr ht
      _ ≤ p + p := Rat.add_le_add_left.mpr htp
      _ = (2 : Rat) / (L : Rat) := by
        simp only [p, Rat.div_def, ← Rat.add_mul, htwo]

end WeakTotalColoring.StarSegmentation
