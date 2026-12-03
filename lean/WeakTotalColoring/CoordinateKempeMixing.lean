import WeakTotalColoring.BinaryCoordinateMixing
import WeakTotalColoring.DependencyColoring
import WeakTotalColoring.MixingPotentials

namespace WeakTotalColoring.CoordinateKempeMixing

open FiniteProbability BinaryCoordinateMixing

universe u v

/-- The nonzero bits of the palette size, listed from greatest to least. -/
def binaryExponents (q : Nat) : List Nat :=
  if h : q = 0 then [] else q.log2 :: binaryExponents (q - 2 ^ q.log2)
termination_by q
decreasing_by
  have hp := Nat.two_pow_pos q.log2
  omega

private def paletteSize : List Nat → Nat
  | [] => 0
  | e :: es => 2 ^ e + paletteSize es

private theorem paletteSize_binaryExponents (q : Nat) : paletteSize (binaryExponents q) = q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rw [binaryExponents]
    split
    · simp_all [paletteSize]
    · rename_i nonzero
      have hp := Nat.two_pow_pos q.log2
      simp only [paletteSize, ih (q - 2 ^ q.log2) (by omega)]
      have h := Nat.log2_self_le nonzero
      omega

private theorem binaryExponents_bound {q e : Nat} (mem : e ∈ binaryExponents q) : 2 ^ e ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rw [binaryExponents] at mem
    split at mem
    · simp at mem
    · rename_i nonzero
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Nat.log2_self_le nonzero
      · have hp := Nat.two_pow_pos q.log2
        exact Nat.le_trans (ih (q - 2 ^ q.log2) (by omega) rest) (Nat.sub_le _ _)

theorem binaryExponents_nodup (q : Nat) : (binaryExponents q).Nodup := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rw [binaryExponents]
    split
    · exact List.nodup_nil
    · rename_i nonzero
      have hp := Nat.two_pow_pos q.log2
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (q - 2 ^ q.log2) (by omega)⟩
      intro repeated
      have h := binaryExponents_bound repeated
      have hi := Nat.lt_log2_self (n := q)
      rw [Nat.pow_succ] at hi
      omega

theorem binaryExponents_length_le (q : Nat) : (binaryExponents q).length ≤ q.log2 + 1 := by
  have sub : binaryExponents q ⊆ List.range (q.log2 + 1) := by
    intro e h
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    have hPow := binaryExponents_bound h
    have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos e) hPow
    exact (Nat.le_log2 (Nat.ne_of_gt pos)).mpr hPow
  simpa only [List.length_range] using (binaryExponents_nodup q).length_le_of_subset sub

theorem binaryExponents_sum_pow (q : Nat) : ((binaryExponents q).map (fun k => 2 ^ k)).sum = q := by
  have general : ∀ es : List Nat, (es.map (fun k => 2 ^ k)).sum = paletteSize es := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih => simp [paletteSize, ih]
  rw [general, paletteSize_binaryExponents]

/-- The group at the head of the list is distinguished from all remaining groups.
Its local labels occupy precisely the interval `Fin (2^e)`. -/
private abbrev Label : List Nat → Type
  | [] => Empty
  | e :: es => Fin (2 ^ e) ⊕ Label es

private def decode : (exponents : List Nat) → Fin (paletteSize exponents) → Label exponents
  | [], x => x.elim0
  | e :: es, x =>
    if hp : x.val < 2 ^ e then .inl ⟨x.val, hp⟩ else
      .inr (decode es ⟨x.val - 2 ^ e, by
        have hx := x.isLt
        change x.val < 2 ^ e + paletteSize es at hx
        omega⟩)

private def encode : (exponents : List Nat) → Label exponents → Fin (paletteSize exponents)
  | [], x => x.elim
  | e :: es, .inl x => ⟨x.val, by have hx := x.isLt; change x.val < 2 ^ e + paletteSize es; omega⟩
  | e :: es, .inr x => ⟨2 ^ e + (encode es x).val, by
      have hx := (encode es x).isLt
      change 2 ^ e + (encode es x).val < 2 ^ e + paletteSize es
      omega⟩

private theorem decode_encode (exponents : List Nat) (label : Label exponents) :
    decode exponents (encode exponents label) = label := by
  induction exponents with
  | nil => exact label.elim
  | cons e es ih =>
    change Fin (2 ^ e) ⊕ Label es at label
    cases label with
    | inl label => simp [encode, decode, label.isLt] <;> rfl
    | inr label =>
      have h : ¬ 2 ^ e + (encode es label).val < 2 ^ e := by omega
      simp only [decode, encode, dif_neg h, Nat.add_sub_cancel_left]
      exact congrArg Sum.inr (ih label)

private theorem encode_decode (exponents : List Nat) (color : Fin (paletteSize exponents)) :
    encode exponents (decode exponents color) = color := by
  induction exponents with
  | nil => exact color.elim0
  | cons e es ih =>
    by_cases row : color.val < 2 ^ e
    · rw [decode, dif_pos row]
      rfl
    · rw [decode, dif_neg row, encode]
      apply Fin.ext
      simp only [ih]
      change 2 ^ e + (color.val - 2 ^ e) = color.val
      omega

private def labelWidth : {es : List Nat} → Label es → Nat
  | [], x => x.elim
  | e :: _, .inl _ => e
  | _ :: _, .inr label => labelWidth label

private def labelRank : {es : List Nat} → Label es → Nat
  | [], x => x.elim
  | _ :: _, .inl x => x.val
  | _ :: _, .inr label => labelRank label

private theorem labelWidth_mem {es : List Nat} (label : Label es) : labelWidth label ∈ es := by
  induction es with
  | nil => exact label.elim
  | cons e es ih =>
    change Fin (2 ^ e) ⊕ Label es at label
    cases label with
    | inl label => exact List.mem_cons_self
    | inr label => exact List.mem_cons_of_mem _ (ih label)

private theorem labelRank_lt {es : List Nat} (label : Label es) :
    labelRank label < 2 ^ labelWidth label := by
  induction es with
  | nil => exact label.elim
  | cons e es ih =>
    change Fin (2 ^ e) ⊕ Label es at label
    cases label with
    | inl label => exact label.isLt
    | inr label => exact ih label

private theorem label_eq_of_width_rank {es : List Nat} (nd : es.Nodup) {a b : Label es}
    (sameWidth : labelWidth a = labelWidth b) (sameRank : labelRank a = labelRank b) : a = b := by
  induction es with
  | nil => exact a.elim
  | cons e es ih =>
    obtain ⟨away, tail⟩ := List.nodup_cons.mp nd
    change Fin (2 ^ e) ⊕ Label es at a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.ext sameRank)
      | inr b =>
        change e = labelWidth b at sameWidth
        exact False.elim (away (sameWidth.symm ▸ labelWidth_mem b))
    | inr a =>
      cases b with
      | inl b =>
        change labelWidth a = e at sameWidth
        exact False.elim (away (sameWidth ▸ labelWidth_mem a))
      | inr b => exact congrArg Sum.inr (ih tail sameWidth sameRank)

variable {q : Nat}

private def label (color : Fin q) : Label (binaryExponents q) :=
  decode (binaryExponents q) (Fin.cast (paletteSize_binaryExponents q).symm color)

private def colorOf (label : Label (binaryExponents q)) : Fin q :=
  Fin.cast (paletteSize_binaryExponents q) (encode (binaryExponents q) label)

private theorem colorOf_label (color : Fin q) : colorOf (label color) = color := by
  simp [colorOf, label, encode_decode]

private theorem label_colorOf (value : Label (binaryExponents q)) : label (colorOf value) = value := by
  simp [colorOf, label, decode_encode]

/-- Colors belong to the same group exactly when their widths agree. -/
def width (color : Fin q) : Nat := labelWidth (label color)

/-- Numerical label within a power-of-two group. Its binary expansion is the word. -/
def rank (color : Fin q) : Nat := labelRank (label color)

theorem width_mem (color : Fin q) : width color ∈ binaryExponents q :=
  labelWidth_mem (label color)

theorem width_le_log2 (color : Fin q) : width color ≤ q.log2 :=
  (Nat.le_log2 (Nat.ne_of_gt color.pos)).mpr (binaryExponents_bound (width_mem color))

theorem rank_lt (color : Fin q) : rank color < 2 ^ width color :=
  labelRank_lt (label color)

theorem color_eq_of_width_rank {a b : Fin q} (sameWidth : width a = width b)
    (sameRank : rank a = rank b) : a = b := by
  have equal := label_eq_of_width_rank (binaryExponents_nodup q) sameWidth sameRank
  simpa [colorOf_label] using congrArg colorOf equal

private def labelAt : (es : List Nat) → (w : Nat) → w ∈ es → Fin (2 ^ w) → Label es
  | [], _, listed, _ => False.elim (List.not_mem_nil listed)
  | e :: es, w, listed, j =>
    if same : w = e then .inl (Fin.cast (congrArg (fun x : Nat => 2 ^ x) same) j)
    else .inr (labelAt es w ((List.mem_cons.mp listed).resolve_left same) j)

private theorem labelAt_width (es : List Nat) (w : Nat) (listed : w ∈ es) (j : Fin (2 ^ w)) :
    labelWidth (labelAt es w listed j) = w := by
  induction es with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons e es ih =>
    by_cases same : w = e
    · rw [labelAt, dif_pos same]
      exact same.symm
    · rw [labelAt, dif_neg same]
      exact ih _

private theorem labelAt_rank (es : List Nat) (w : Nat) (listed : w ∈ es) (j : Fin (2 ^ w)) :
    labelRank (labelAt es w listed j) = j.val := by
  induction es with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons e es ih =>
    by_cases same : w = e
    · rw [labelAt, dif_pos same]
      rfl
    · rw [labelAt, dif_neg same]
      exact ih _

/-- All colors of one binary group, in rank order. -/
def groupColors (w : Nat) (listed : w ∈ binaryExponents q) : List (Fin q) :=
  (List.finRange (2 ^ w)).map (fun j => colorOf (labelAt (binaryExponents q) w listed j))

theorem groupColors_length (w : Nat) (listed : w ∈ binaryExponents q) :
    (groupColors w listed).length = 2 ^ w := by
  simp [groupColors]

theorem groupColors_nodup (w : Nat) (listed : w ∈ binaryExponents q) :
    (groupColors w listed).Nodup := by
  unfold groupColors
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange _).imp
  intro a b different equal
  have rankEq := congrArg rank equal
  simp only [rank, label_colorOf, labelAt_rank] at rankEq
  exact different (Fin.ext rankEq)

theorem mem_groupColors_iff (w : Nat) (listed : w ∈ binaryExponents q) (c : Fin q) :
    c ∈ groupColors w listed ↔ width c = w := by
  constructor
  · intro member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    simp [width, label_colorOf, labelAt_width]
  · intro same
    let j : Fin (2 ^ w) := ⟨rank c, same ▸ rank_lt c⟩
    apply List.mem_map.mpr
    refine ⟨j, List.mem_finRange j, color_eq_of_width_rank ?_ ?_⟩
    · simpa only [width, label_colorOf, labelAt_width] using same.symm
    · simp [rank, label_colorOf, labelAt_rank, j]

private def flipLabel (coordinate : Nat) : {es : List Nat} → Label es → Label es
  | [], value => value.elim
  | e :: _, .inl value =>
    if active : coordinate < e then
      .inl ⟨value.val ^^^ 2 ^ coordinate,
        Nat.xor_lt_two_pow value.isLt (Nat.pow_lt_pow_right (by decide) active)⟩
    else .inl value
  | _ :: _, .inr value => .inr (flipLabel coordinate value)

private theorem flipLabel_width (coordinate : Nat) {es : List Nat} (value : Label es) :
    labelWidth (flipLabel coordinate value) = labelWidth value := by
  induction es with
  | nil => exact value.elim
  | cons e es ih =>
    change Fin (2 ^ e) ⊕ Label es at value
    cases value with
    | inl value => by_cases h : coordinate < e <;> simp [flipLabel, labelWidth, h]
    | inr value => exact ih value

private theorem flipLabel_rank (coordinate : Nat) {es : List Nat} (value : Label es) :
    labelRank (flipLabel coordinate value) =
      if coordinate < labelWidth value then labelRank value ^^^ 2 ^ coordinate else labelRank value := by
  induction es with
  | nil => exact value.elim
  | cons e es ih =>
    change Fin (2 ^ e) ⊕ Label es at value
    cases value with
    | inl value => by_cases h : coordinate < e <;> simp [flipLabel, labelWidth, labelRank, h]
    | inr value => exact ih value

/-- Toggle the indicated coordinate inside every group where it exists. -/
def partner (coordinate : Nat) (color : Fin q) : Fin q :=
  colorOf (flipLabel coordinate (label color))

@[simp] theorem partner_width (coordinate : Nat) (color : Fin q) :
    width (partner coordinate color) = width color := by
  simp [width, partner, label_colorOf, flipLabel_width]

theorem partner_rank (coordinate : Nat) (color : Fin q) :
    rank (partner coordinate color) =
      if coordinate < width color then rank color ^^^ 2 ^ coordinate else rank color := by
  simp [width, rank, partner, label_colorOf, flipLabel_rank] <;> rfl

@[simp] theorem partner_involutive (coordinate : Nat) (color : Fin q) :
    partner coordinate (partner coordinate color) = color := by
  apply color_eq_of_width_rank
  · simp
  · rw [partner_rank, partner_width, partner_rank]
    by_cases h : coordinate < width color
    · simp [h, Nat.xor_assoc]
    · simp [h]

theorem partner_eq_self_of_inactive {coordinate : Nat} {color : Fin q}
    (inactive : width color ≤ coordinate) : partner coordinate color = color := by
  apply color_eq_of_width_rank
  · simp
  · rw [partner_rank, if_neg (Nat.not_lt.mpr inactive)]

def bit (color : Fin q) (coordinate : Nat) : Bool := (rank color).testBit coordinate

theorem partner_bit (coordinate k : Nat) (color : Fin q) (active : coordinate < width color) :
    bit (partner coordinate color) k = (bit color k ^^ decide (coordinate = k)) := by
  rw [bit, partner_rank, if_pos active, Nat.testBit_xor, Nat.testBit_two_pow]
  rfl

theorem partner_ne_self_of_active {coordinate : Nat} {color : Fin q}
    (active : coordinate < width color) : partner coordinate color ≠ color := by
  intro h
  have opposite := partner_bit coordinate coordinate color active
  rw [h] at opposite
  cases bitCase : bit color coordinate <;> simp [bitCase] at opposite

private def chooseColor (coordinate : Nat) (color : Fin q) (coin : Bool) : Fin q :=
  if coin then partner coordinate color else color

private theorem chooseColor_width (coordinate : Nat) (color : Fin q) (coin : Bool) :
    width (chooseColor coordinate color coin) = width color := by
  cases coin <;> simp [chooseColor]

private theorem chooseColor_bit_other {coordinate k : Nat} (different : coordinate ≠ k)
    (color : Fin q) (coin : Bool) : bit (chooseColor coordinate color coin) k = bit color k := by
  cases coin
  · rfl
  · by_cases active : coordinate < width color
    · simp [chooseColor, partner_bit coordinate k color active, different]
    · simp [chooseColor, partner_eq_self_of_inactive (Nat.le_of_not_gt active)]

private theorem chooseColor_bit_current {coordinate : Nat} {color : Fin q}
    (active : coordinate < width color) (coin : Bool) :
    bit (chooseColor coordinate color coin) coordinate = (bit color coordinate ^^ coin) := by
  cases coin
  · simp [chooseColor]
  · simp [chooseColor, partner_bit coordinate coordinate color active]

/-- Agreement on the already exposed low-order coordinates of a palette group. -/
def prefixAgreement (exposed : Nat) (a b : Fin q) : Bool :=
  (List.range (min exposed (width a))).all fun j => decide (bit a j = bit b j)

/-- The final equality probability when the remaining bits at both vertices
are independently fair, conditional on the present group and prefix. -/
def kernel (exposed : Nat) (a b : Fin q) : Rat :=
  if width a = width b then collisionKernel (width a - exposed) (prefixAgreement exposed a b) else 0

theorem kernel_eq_equality (exposed : Nat) (a b : Fin q) (all : q.log2 ≤ exposed) :
    kernel exposed a b = if a = b then 1 else 0 := by
  have ha := Nat.le_trans (width_le_log2 a) all
  unfold kernel
  by_cases same : width a = width b
  · rw [if_pos same, Nat.sub_eq_zero_of_le ha, collisionKernel, remainingWeight_zero]
    have check : prefixAgreement exposed a b = true ↔ a = b := by
      unfold prefixAgreement
      rw [Nat.min_eq_right ha, List.all_eq_true]
      constructor
      · intro checks
        apply color_eq_of_width_rank same
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases below : j < width a
        · exact of_decide_eq_true (checks j (List.mem_range.mpr below))
        · have aSmall := Nat.lt_of_lt_of_le (rank_lt a)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
          have bSmall := Nat.lt_of_lt_of_le (rank_lt b)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt (same ▸ below)))
          rw [Nat.testBit_lt_two_pow aSmall, Nat.testBit_lt_two_pow bSmall]
      · rintro rfl j _
        exact decide_eq_true rfl
    simp only [check]
  · rw [if_neg same, if_neg (fun h => same (congrArg width h))]

private theorem kernel_chooseColor_active {coordinate : Nat} {a b : Fin q}
    (same : width a = width b) (active : coordinate < width a) (coinA coinB : Bool) :
    kernel (coordinate + 1) (chooseColor coordinate a coinA) (chooseColor coordinate b coinB) =
      afterRound (width a - (coordinate + 1)) (prefixAgreement coordinate a b)
        (bit a coordinate) (bit b coordinate) coinA coinB := by
  have activeB : coordinate < width b := same ▸ active
  have prefixStep : prefixAgreement (coordinate + 1) (chooseColor coordinate a coinA)
      (chooseColor coordinate b coinB) =
    (prefixAgreement coordinate a b &&
      decide ((bit a coordinate ^^ coinA) = (bit b coordinate ^^ coinB))) := by
    unfold prefixAgreement
    rw [chooseColor_width, Nat.min_eq_left (Nat.succ_le_of_lt active),
      Nat.min_eq_left (Nat.le_of_lt active), List.range_succ, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true,
      chooseColor_bit_current active, chooseColor_bit_current activeB]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have eqOn (j : Nat) (hj : j ∈ List.range coordinate) :
        decide (bit (chooseColor coordinate a coinA) j = bit (chooseColor coordinate b coinB) j) =
          decide (bit a j = bit b j) := by
      have dif : coordinate ≠ j := fun he => (Nat.ne_of_lt (List.mem_range.mp hj)) he.symm
      rw [chooseColor_bit_other dif, chooseColor_bit_other dif]
    exact ⟨fun h j hj => by simpa only [eqOn j hj] using h j hj,
      fun h j hj => by simpa only [eqOn j hj] using h j hj⟩
  simp [kernel, chooseColor_width, same, prefixStep, afterRound]

private theorem kernel_chooseColor_inactive {coordinate : Nat} {a b : Fin q}
    (same : width a = width b) (inactive : width a ≤ coordinate) (coinA coinB : Bool) :
    kernel (coordinate + 1) (chooseColor coordinate a coinA) (chooseColor coordinate b coinB) =
      kernel coordinate a b := by
  have inaB : width b ≤ coordinate := same ▸ inactive
  have hw : width b ≤ coordinate + 1 := Nat.le_trans inaB (Nat.le_succ _)
  simp [chooseColor, partner_eq_self_of_inactive inactive, partner_eq_self_of_inactive inaB,
    kernel, same, prefixAgreement, Nat.sub_eq_zero_of_le inaB, Nat.sub_eq_zero_of_le hw,
    Nat.min_eq_right inaB, Nat.min_eq_right hw]

private theorem fair_xor_pair_mass {n : Nat} {i j : Fin n} (distinct : i ≠ j) (a b : Bool) :
    (RandomCut.law n).mass (fun bits => decide ((a ^^ bits i) = (b ^^ bits j))) = 1 / 2 := by
  have opposed := RandomCut.opposite_mass distinct
  have equal (c : Bool) :
      (fun bits : Fin n → Bool => decide ((c ^^ bits i) = (c ^^ bits j))) =
        fun bits => !(bits i != bits j) := by
    funext bits
    cases c <;> cases bits i <;> cases bits j <;> rfl
  have unequal (c : Bool) :
      (fun bits : Fin n → Bool => decide ((c ^^ bits i) = ((!c) ^^ bits j))) =
        fun bits => bits i != bits j := by
    funext bits
    cases c <;> cases bits i <;> cases bits j <;> rfl
  have complement : (RandomCut.law n).mass (fun bits => !(bits i != bits j)) = 1 / 2 := by
    rw [(RandomCut.law n).mass_not, opposed]
    grind [Rat.div_def]
  cases a <;> cases b
  · rw [equal, complement]
  · exact (congrArg (RandomCut.law n).mass (unequal false)).trans opposed
  · exact (congrArg (RandomCut.law n).mass (unequal true)).trans opposed
  · rw [equal, complement]

private theorem expectation_round_kernel_distinct {n : Nat} {i j : Fin n} (distinct : i ≠ j)
    (remaining : Nat) (agree a b : Bool) :
    (RandomCut.law n).expectation (fun bits => afterRound remaining agree a b (bits i) (bits j)) =
      collisionKernel (remaining + 1) agree := by
  cases agree
  · simp [afterRound, collisionKernel]
  · have form : (fun bits : Fin n → Bool => afterRound remaining true a b (bits i) (bits j)) =
        fun bits => (if decide ((a ^^ bits i) = (b ^^ bits j)) then (1 : Rat) else 0) *
          remainingWeight remaining := by
      funext bits
      by_cases h : (a ^^ bits i) = (b ^^ bits j) <;> simp [afterRound, collisionKernel, h]
    rw [form, expectation_mul_right, expectation_indicator, fair_xor_pair_mass distinct]
    change 1 / 2 * remainingWeight remaining = remainingWeight (remaining + 1)
    rw [remainingWeight_succ]
    grind [Rat.div_def]

private theorem expectation_round_kernel_shared {n : Nat} (i : Fin n) (remaining : Nat) (agree a b : Bool) :
    (RandomCut.law n).expectation (fun bits => afterRound remaining agree a b (bits i) (bits i)) =
      collisionKernel remaining (agree && decide (a = b)) := by
  have same : (fun bits : Fin n → Bool => afterRound remaining agree a b (bits i) (bits i)) =
      fun _ => collisionKernel remaining (agree && decide (a = b)) := by
    funext bits
    cases a <;> cases b <;> cases bits i <;> rfl
  rw [same, expectation_const]

section ActualRound

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (coordinate : Nat)

/-- Realize one coordinate step by the independent Kempe component coins. -/
def recolor (bits : MixingPotentials.Coin G D → Bool) : EdgeColoring G (Fin (D + 1)) :=
  KempeRound.recolor old (partner coordinate) (partner_involutive coordinate) bits

noncomputable def missingCoin (x : V) : MixingPotentials.Coin G D :=
  KempeRound.coinIndex old (partner coordinate) x (old.missingColor regular x)

private theorem recolor_missing (bits : MixingPotentials.Coin G D → Bool) (x : V) :
    (recolor old coordinate bits).missingColor regular x =
      chooseColor coordinate (old.missingColor regular x) (bits (missingCoin old regular coordinate x)) :=
  KempeRound.recolor_missingColor old (partner coordinate) (partner_involutive coordinate) bits regular x

theorem recolor_preserves_group (bits : MixingPotentials.Coin G D → Bool) (x : V) :
    width ((recolor old coordinate bits).missingColor regular x) = width (old.missingColor regular x) := by
  rw [recolor_missing, chooseColor_width]

/-- Exact conditional mean for a pair with independent component coins. -/
theorem expected_kernel_distinct (x y : V)
    (distinct : missingCoin old regular coordinate x ≠ missingCoin old regular coordinate y) :
    (KempeRound.law G (D + 1)).expectation (fun bits =>
      kernel (coordinate + 1) ((recolor old coordinate bits).missingColor regular x)
        ((recolor old coordinate bits).missingColor regular y)) =
      kernel coordinate (old.missingColor regular x) (old.missingColor regular y) := by
  let a := old.missingColor regular x
  let b := old.missingColor regular y
  simp only [recolor_missing, KempeRound.law]
  change (RandomCut.law _).expectation (fun bits =>
    kernel (coordinate + 1) (chooseColor coordinate a (bits (missingCoin old regular coordinate x)))
      (chooseColor coordinate b (bits (missingCoin old regular coordinate y)))) = _
  by_cases same : width a = width b
  · by_cases active : coordinate < width a
    · simp only [kernel_chooseColor_active same active]
      rw [expectation_round_kernel_distinct distinct]
      have remaining : width a - (coordinate + 1) + 1 = width a - coordinate := by omega
      rw [remaining]
      simp [kernel, a, b, same]
    · simp only [kernel_chooseColor_inactive same (Nat.le_of_not_gt active), expectation_const]
      rfl
  · simp [kernel, chooseColor_width, a, b, same]

/-- The exact conditional mean when a pair in an active group shares a coin. -/
theorem expected_kernel_shared (x y : V)
    (sameGroup : width (old.missingColor regular x) = width (old.missingColor regular y))
    (active : coordinate < width (old.missingColor regular x))
    (shared : missingCoin old regular coordinate x = missingCoin old regular coordinate y) :
    (KempeRound.law G (D + 1)).expectation (fun bits =>
      kernel (coordinate + 1) ((recolor old coordinate bits).missingColor regular x)
        ((recolor old coordinate bits).missingColor regular y)) =
      collisionKernel (width (old.missingColor regular x) - (coordinate + 1))
        (prefixAgreement coordinate (old.missingColor regular x) (old.missingColor regular y) &&
          decide (bit (old.missingColor regular x) coordinate = bit (old.missingColor regular y) coordinate)) := by
  simp only [recolor_missing, kernel_chooseColor_active sameGroup active, KempeRound.law]
  rw [shared, expectation_round_kernel_shared]

end ActualRound

/-- The maximum extra mean from one shared coin at this coordinate. -/
def stepWeight (width coordinate : Nat) : Rat :=
  if coordinate < width then remainingWeight (width - (coordinate + 1)) / 2 else 0

theorem stepWeight_nonneg (width coordinate : Nat) : 0 ≤ stepWeight width coordinate := by
  unfold stepWeight
  split
  · rw [← remainingWeight_succ]
    exact Rat.le_of_lt (remainingWeight_pos _)
  · exact Rat.le_refl

private theorem stepWeight_telescope (width coordinate : Nat) :
    stepWeight width coordinate = remainingWeight (width - (coordinate + 1)) -
      remainingWeight (width - coordinate) := by
  unfold stepWeight
  split
  · rename_i active
    have he : width - coordinate = (width - (coordinate + 1)) + 1 := by omega
    rw [he, remainingWeight_succ]
    grind [Rat.div_def]
  · have h₁ : width - coordinate = 0 := by omega
    have h₂ : width - (coordinate + 1) = 0 := by omega
    simp [h₁, h₂, Rat.sub_self]

theorem remainingWeight_le_one (n : Nat) : remainingWeight n ≤ 1 := by
  induction n with
  | zero => rw [remainingWeight_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [remainingWeight_succ]
    apply Rat.not_lt.mp
    intro beyond
    have h := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mp beyond
    rw [Rat.one_mul] at h
    exact Rat.not_lt.mpr (Rat.le_trans ih (by decide)) h

theorem kernel_unit (coordinate : Nat) (target color : Fin q) :
    0 ≤ kernel coordinate target color ∧ kernel coordinate target color ≤ 1 := by
  unfold kernel collisionKernel
  split
  · split
    · exact ⟨Rat.le_of_lt (remainingWeight_pos _), remainingWeight_le_one _⟩
    · exact ⟨Rat.le_refl, by decide⟩
  · exact ⟨Rat.le_refl, by decide⟩

/-- Singleton future potentials are averaged exactly through a coordinate round. -/
theorem kernel_average_partner (coordinate : Nat) (target color : Fin (D + 1)) :
    MixingPotentials.average (kernel (coordinate + 1) target) (partner coordinate) color =
      kernel coordinate target color := by
  have average : MixingPotentials.average (kernel (coordinate + 1) target) (partner coordinate) color =
      RandomCut.fairBit.expectation (fun coin => kernel (coordinate + 1) target (chooseColor coordinate color coin)) := by
    rw [expectation_fairBit]
    simp [chooseColor, MixingPotentials.average, Rat.add_comm]
  rw [average]
  by_cases widthEq : width target = width color
  · by_cases active : coordinate < width target
    · have one (coin : Bool) : kernel (coordinate + 1) target (chooseColor coordinate color coin) =
          afterRound (width target - (coordinate + 1)) (prefixAgreement coordinate target color)
            (bit target coordinate) (bit color coordinate) false coin :=
        kernel_chooseColor_active widthEq active false coin
      simp only [one]
      have remainder : width target - (coordinate + 1) + 1 = width target - coordinate := by omega
      by_cases prefixOK : prefixAgreement coordinate target color = true
      · have expand : (fun coin => afterRound (width target - (coordinate + 1))
            (prefixAgreement coordinate target color) (bit target coordinate) (bit color coordinate) false coin) =
          fun coin => collisionKernel (width target - (coordinate + 1))
            (decide ((bit color coordinate ^^ coin) = bit target coordinate)) := by
          funext coin
          simp only [afterRound, prefixOK, Bool.true_and, Bool.xor_false]
          apply congrArg (collisionKernel (width target - (coordinate + 1)))
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact eq_comm
        rw [expand, expected_equality_weight, remainder]
        simp [kernel, widthEq, prefixOK, collisionKernel]
      · have no : prefixAgreement coordinate target color = false := Bool.eq_false_iff.mpr prefixOK
        simp [afterRound, collisionKernel, kernel, widthEq, no]
    · have one (coin : Bool) : kernel (coordinate + 1) target (chooseColor coordinate color coin) =
          kernel coordinate target color := kernel_chooseColor_inactive widthEq (Nat.le_of_not_gt active) false coin
      simp only [one, expectation_const]
  · simp [kernel, chooseColor_width, widthEq]

theorem total_stepWeight (width rounds : Nat) :
    ((List.range rounds).map (stepWeight width)).sum =
      remainingWeight (width - rounds) - remainingWeight width := by
  induction rounds with
  | zero => simp [Rat.sub_self]
  | succ rounds ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    rw [stepWeight_telescope]
    grind

theorem total_stepWeight_le_one (width rounds : Nat) :
    ((List.range rounds).map (stepWeight width)).sum ≤ 1 := by
  rw [total_stepWeight]
  have left := remainingWeight_le_one (width - rounds)
  have right := Rat.le_of_lt (remainingWeight_pos width)
  grind

section Corrections

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (coordinate : Nat)

/-- The pair is in an active group and both endpoints use one component coin. -/
def sharesActive (x y : V) : Prop :=
  width (old.missingColor regular x) = width (old.missingColor regular y) ∧
    coordinate < width (old.missingColor regular x) ∧
      missingCoin old regular coordinate x = missingCoin old regular coordinate y

noncomputable def pairCorrection (x y : V) : Rat :=
  open Classical in
  if sharesActive old regular coordinate x y then stepWeight (width (old.missingColor regular x)) coordinate else 0

/-- The exact pair means differ from the independent future kernel by at most
the shared-coin correction. Inactive groups and distinct coins have no loss. -/
theorem expected_kernel_le_add_correction (x y : V) :
    (KempeRound.law G (D + 1)).expectation (fun bits =>
      kernel (coordinate + 1) ((recolor old coordinate bits).missingColor regular x)
        ((recolor old coordinate bits).missingColor regular y)) ≤
      kernel coordinate (old.missingColor regular x) (old.missingColor regular y) +
        pairCorrection old regular coordinate x y := by
  classical
  let a := old.missingColor regular x
  let b := old.missingColor regular y
  have form : (fun bits => kernel (coordinate + 1) ((recolor old coordinate bits).missingColor regular x)
      ((recolor old coordinate bits).missingColor regular y)) =
      fun bits => kernel (coordinate + 1) (chooseColor coordinate a (bits (missingCoin old regular coordinate x)))
        (chooseColor coordinate b (bits (missingCoin old regular coordinate y))) := by
    funext bits
    rw [recolor_missing, recolor_missing]
  by_cases same : width a = width b
  · by_cases active : coordinate < width a
    · by_cases shared : missingCoin old regular coordinate x = missingCoin old regular coordinate y
      · rw [expected_kernel_shared old regular coordinate x y same active shared]
        have activeB : coordinate < width b := same ▸ active
        have corr := shared_round_correction_le (width a - (coordinate + 1)) (prefixAgreement coordinate a b)
          (bit a coordinate) (bit b coordinate)
        rw [shared_round_kernel, independent_round_kernel] at corr
        have expand : width a - (coordinate + 1) + 1 = width a - coordinate := by omega
        rw [expand] at corr
        simpa [pairCorrection, sharesActive, stepWeight, kernel, a, b, same, activeB, shared] using corr
      · rw [expected_kernel_distinct old regular coordinate x y shared]
        simp [pairCorrection, sharesActive, shared, Rat.add_zero]
    · rw [form]
      simp [kernel_chooseColor_inactive same (Nat.le_of_not_gt active), expectation_const,
        pairCorrection, sharesActive, a, b, active, Rat.add_zero] <;> exact Rat.le_refl
  · rw [form]
    simp [kernel, chooseColor_width, expectation_const, pairCorrection, sharesActive, a, b, same, Rat.add_zero]

private def neighbors (G : Graph V) (x : V) : List V := G.vertices.filter (G.adj x)

/-- Actual neighbors whose collision contribution can have a positive correction. -/
private noncomputable def sharingNeighbors (x : V) : List V :=
  open Classical in
  (neighbors G x).filter (fun y => decide (sharesActive old regular coordinate x y))

private theorem sharingNeighbors_length_le_one (x : V) :
    (sharingNeighbors old regular coordinate x).length ≤ 1 := by
  classical
  let row := sharingNeighbors old regular coordinate x
  let c := old.missingColor regular x
  let p := partner (q := D + 1) coordinate
  change row.length ≤ 1
  by_cases active : coordinate < width c
  · obtain ⟨cover, _, sz, covers⟩ :=
      KempeRound.coin_affects_at_most_two old p (partner_involutive coordinate) regular
        (missingCoin old regular coordinate x)
    have hRoot : x ∈ cover := covers x rfl (partner_ne_self_of_active active)
    have tailNodup : row.Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup G.vertices_nodup)
    have away : x ∉ row := by
      intro h
      have self : G.Adj x x := (List.mem_filter.mp (List.mem_filter.mp h).1).2
      exact (G.adj_ne self) rfl
    have subset : x :: row ⊆ cover := by
      intro y hy
      rcases List.mem_cons.mp hy with h | member
      · exact h.symm ▸ hRoot
      · obtain ⟨same, _, coin⟩ : sharesActive old regular coordinate x y :=
          of_decide_eq_true (List.mem_filter.mp member).2
        exact covers y coin.symm (partner_ne_self_of_active (same ▸ active))
    have bound := (List.nodup_cons.mpr ⟨away, tailNodup⟩).length_le_of_subset subset
    simp only [List.length_cons] at bound
    omega
  · have empty : row = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y _ hy
      have share : sharesActive old regular coordinate x y := of_decide_eq_true hy
      exact active share.2.1
    simp [empty]

private def total {A : Type u} (items : List A) (f : A → Rat) : Rat := (items.map f).sum

private theorem total_mono {A : Type u} (items : List A) {f g : A → Rat}
    (bound : ∀ x ∈ items, f x ≤ g x) : total items f ≤ total items g := by
  induction items with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have a := bound x List.mem_cons_self
    have b := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    exact Rat.le_trans (Rat.add_le_add_right.mpr a) (Rat.add_le_add_left.mpr b)

private theorem total_const {A : Type u} (items : List A) (a : Rat) :
    total items (fun _ => a) = (items.length : Rat) * a := by
  induction items with
  | nil => simp [total]
  | cons x xs ih =>
    change a + total xs (fun _ => a) = ((xs.length + 1 : Nat) : Rat) * a
    simp only [ih, Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
    exact Rat.add_comm _ _

private theorem total_filter {A : Type u} (items : List A) (pred : A → Bool) (f : A → Rat) :
    total (items.filter pred) f = total items (fun x => if pred x then f x else 0) := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    cases checked : pred x <;>
      simp [checked, total, Rat.zero_add] at ih ⊢ <;> rw [ih]

private theorem total_add {A : Type u} (items : List A) (f g : A → Rat) :
    total items (fun x => f x + g x) = total items f + total items g := by
  induction items with
  | nil => simp [total, Rat.add_zero]
  | cons x xs ih =>
    change (f x + g x) + total xs (fun y => f y + g y) =
      (f x + total xs f) + (g x + total xs g)
    rw [ih]
    grind

private theorem total_swap {A : Type u} {B : Type v} (as : List A) (bs : List B) (f : A → B → Rat) :
    total as (fun a => total bs (f a)) = total bs (fun b => total as (fun a => f a b)) := by
  induction as with
  | nil =>
    change 0 = total bs (fun _ => 0)
    rw [total_const]
    simp
  | cons a as ih =>
    change total bs (f a) + total as (fun a => total bs (f a)) =
      total bs (fun b => f a b + total as (fun a => f a b))
    rw [total_add, ih]

private theorem rowCorrection_le (x : V) :
    total (neighbors G x) (pairCorrection old regular coordinate x) ≤
      stepWeight (width (old.missingColor regular x)) coordinate := by
  classical
  let w := stepWeight (width (old.missingColor regular x)) coordinate
  change total (neighbors G x) (fun y => if sharesActive old regular coordinate x y then w else 0) ≤ w
  rw [← show total (sharingNeighbors old regular coordinate x) (fun _ => w) =
      total (neighbors G x) (fun y => if sharesActive old regular coordinate x y then w else 0) by
    simpa only [sharingNeighbors, decide_eq_true_eq] using total_filter (neighbors G x)
      (fun y => decide (sharesActive old regular coordinate x y)) (fun _ => w),
    total_const]
  have h := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (sharingNeighbors_length_le_one old regular coordinate x))
    (stepWeight_nonneg (width (old.missingColor regular x)) coordinate)
  simpa only [Rat.natCast_ofNat, Rat.one_mul] using h

/-- The sum of equality kernels over the rooted two-edge walks in the manuscript. -/
noncomputable def localPotential (v : V) : Rat :=
  total (neighbors G v) fun x =>
    total (neighbors G x) fun y =>
      kernel coordinate (old.missingColor regular x) (old.missingColor regular y)

/-- The additive allowance for all shared-component pairs in a local test. -/
noncomputable def localCorrection (v : V) : Rat :=
  total (neighbors G v) fun x => total (neighbors G x) (pairCorrection old regular coordinate x)

private theorem expectation_total {A : Type u} {Ω : Type v} (P : FiniteProbability Ω)
    (items : List A) (f : A → Ω → Rat) :
    P.expectation (fun ω => total items (fun x => f x ω)) =
      total items (fun x => P.expectation (f x)) := by
  induction items with
  | nil => exact P.expectation_const 0
  | cons x xs ih =>
    change P.expectation (fun ω => f x ω + total xs (fun a => f a ω)) =
      P.expectation (f x) + total xs (fun a => P.expectation (f a))
    rw [expectation_add, ih]

theorem expected_localPotential_le (v : V) :
    (KempeRound.law G (D + 1)).expectation (fun bits =>
      localPotential (recolor old coordinate bits) regular (coordinate + 1) v) ≤
      localPotential old regular coordinate v + localCorrection old regular coordinate v := by
  unfold localPotential localCorrection
  rw [expectation_total, ← total_add]
  apply total_mono
  intro x _
  rw [expectation_total, ← total_add]
  apply total_mono
  intro y _
  exact expected_kernel_le_add_correction old regular coordinate x y

end Corrections

section History

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (regular : G.Regular D)

/-- A concrete history of chosen component bits, in physical coordinate order. -/
def coloringAfter (old : EdgeColoring G (Fin (D + 1)))
    (history : Nat → MixingPotentials.Coin G D → Bool) : Nat → EdgeColoring G (Fin (D + 1))
  | 0 => old
  | j + 1 => recolor (coloringAfter old history j) j (history j)

theorem coloringAfter_preserves_group (old : EdgeColoring G (Fin (D + 1)))
    (history : Nat → MixingPotentials.Coin G D → Bool) (x : V) (rounds : Nat) :
    width ((coloringAfter old history rounds).missingColor regular x) =
      width (old.missingColor regular x) := by
  induction rounds with
  | zero => rfl
  | succ j ih =>
    exact (recolor_preserves_group (coloringAfter old history j) regular j (history j) x).trans ih

/-- Across all physical rounds, the cumulative shared-coin correction of a
rooted neighborhood test is at most its degree, independently of the history. -/
theorem total_localCorrection_le_degree (old : EdgeColoring G (Fin (D + 1)))
    (history : Nat → MixingPotentials.Coin G D → Bool) (v : V) (rounds : Nat) :
    total (List.range rounds) (fun j => localCorrection (coloringAfter old history j) regular j v) ≤
      (G.degree v : Rat) := by
  let initial := fun x => width (old.missingColor regular x)
  calc
    _ ≤ total (List.range rounds) (fun j => total (neighbors G v) (fun x => stepWeight (initial x) j)) := by
      apply total_mono
      intro j _
      unfold localCorrection
      apply total_mono
      intro x _
      have h := rowCorrection_le (coloringAfter old history j) regular j x
      rwa [coloringAfter_preserves_group regular old history x j] at h
    _ = total (neighbors G v) (fun x => total (List.range rounds) (stepWeight (initial x))) :=
      total_swap (List.range rounds) (neighbors G v) _
    _ ≤ total (neighbors G v) (fun _ => 1) := total_mono _ (fun x _ => total_stepWeight_le_one (initial x) rounds)
    _ = _ := by simp [total_const, neighbors, Graph.degree, Rat.mul_one]

end History

section CollisionTests

variable {V : Type u} {G : Graph V} {D : Nat} [DecidableEq V]
variable (old : EdgeColoring G (Fin (D + 1))) (regular : G.Regular D) (coordinate group : Nat)

/-- Eligible terms are the ordered two-edge walks whose endpoints already
agree on the exposed prefix within the tested group. -/
noncomputable def eligiblePair (x y : V) : Bool :=
  let a := old.missingColor regular x
  let b := old.missingColor regular y
  decide (width a = group ∧ width b = group) && prefixAgreement coordinate a b

private theorem prefixAgreement_symm {a b : Fin q} (same : width a = width b) (coordinate : Nat) :
    prefixAgreement coordinate a b = prefixAgreement coordinate b a := by
  unfold prefixAgreement
  rw [same]
  apply List.all_congr rfl
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact eq_comm

omit [DecidableEq V] in
private theorem eligiblePair_symm (x y : V) :
    eligiblePair old regular coordinate group x y = eligiblePair old regular coordinate group y x := by
  classical
  let a := old.missingColor regular x
  let b := old.missingColor regular y
  by_cases same : width a = group ∧ width b = group
  · have sym : width b = group ∧ width a = group := ⟨same.2, same.1⟩
    change (decide (width a = group ∧ width b = group) && prefixAgreement coordinate a b) =
      (decide (width b = group ∧ width a = group) && prefixAgreement coordinate b a)
    rw [decide_eq_true same, decide_eq_true sym, Bool.true_and, Bool.true_and]
    exact prefixAgreement_symm (same.1.trans same.2.symm) coordinate
  · have sym : ¬ (width b = group ∧ width a = group) := fun ⟨b, a⟩ => same ⟨a, b⟩
    change (decide (width a = group ∧ width b = group) && prefixAgreement coordinate a b) =
      (decide (width b = group ∧ width a = group) && prefixAgreement coordinate b a)
    rw [decide_eq_false same, decide_eq_false sym, Bool.false_and, Bool.false_and]

noncomputable def groupNeighbors (x : V) : List V :=
  (neighbors G x).filter (eligiblePair old regular coordinate group x)

noncomputable def groupPairs (v : V) : List (V × V) :=
  (neighbors G v).flatMap fun x => (groupNeighbors old regular coordinate group x).map (x, ·)

omit [DecidableEq V] in
private theorem groupNeighbors_nodup (x : V) : (groupNeighbors old regular coordinate group x).Nodup :=
  List.filter_sublist.nodup (List.filter_sublist.nodup G.vertices_nodup)

omit [DecidableEq V] in
theorem groupPairs_nodup (v : V) : (groupPairs old regular coordinate group v).Nodup := by
  let row := fun x => (groupNeighbors old regular coordinate group x).map (x, ·)
  have one (x : V) : (row x).Nodup := by
    apply List.pairwise_map.mpr
    exact (groupNeighbors_nodup old regular coordinate group x).imp
      (fun h eq => h (congrArg Prod.snd eq))
  have each : ∀ xs : List V, xs.Nodup → (xs.flatMap row).Nodup := by
    intro xs nd
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨away, ndTail⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨one x, ih ndTail, ?_⟩
      intro a ha b hb relation
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z, hz, hzPair⟩ := List.mem_flatMap.mp hb
      obtain ⟨w, _, heq⟩ := List.mem_map.mp hzPair
      apply away
      have same : z = x := congrArg Prod.fst (heq.trans relation.symm)
      exact same ▸ hz
  exact each _ (List.filter_sublist.nodup G.vertices_nodup)

omit [DecidableEq V] in
private theorem mem_groupPairs {v x y : V} :
    (x, y) ∈ groupPairs old regular coordinate group v ↔
      x ∈ neighbors G v ∧ y ∈ groupNeighbors old regular coordinate group x := by
  constructor
  · intro h
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hm
    have ha' : a = x := congrArg Prod.fst eq
    have hb' : b = y := congrArg Prod.snd eq
    exact ⟨ha' ▸ ha, ha' ▸ hb' ▸ hb⟩
  · rintro ⟨hx, hy⟩
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

omit [DecidableEq V] in
private theorem groupNeighbors_symm {x y : V} (member : y ∈ groupNeighbors old regular coordinate group x) :
    x ∈ groupNeighbors old regular coordinate group y := by
  obtain ⟨adjacent, eligible⟩ := List.mem_filter.mp member
  have edge : G.Adj x y := (List.mem_filter.mp adjacent).2
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.mem_vertices x, G.adj_symm edge⟩,
    eligiblePair_symm old regular coordinate group x y ▸ eligible⟩

omit [DecidableEq V] in
private theorem groupNeighbors_widths {x y : V} (member : y ∈ groupNeighbors old regular coordinate group x) :
    width (old.missingColor regular x) = group ∧ width (old.missingColor regular y) = group :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).1

/-- The active collision indicator is a function of the two endpoint coins. -/
noncomputable def collisionHit (pair : V × V) (bits : MixingPotentials.Coin G D → Bool) : Bool :=
  let a := bit (old.missingColor regular pair.1) coordinate
  let b := bit (old.missingColor regular pair.2) coordinate
  decide ((a ^^ bits (missingCoin old regular coordinate pair.1)) =
    (b ^^ bits (missingCoin old regular coordinate pair.2)))

def collisionReads (pair : V × V) (coin : MixingPotentials.Coin G D) : Prop :=
  missingCoin old regular coordinate pair.1 = coin ∨ missingCoin old regular coordinate pair.2 = coin

theorem collisionHit_depends (pair : V × V) :
    FiniteProbability.DependsOn (collisionHit old regular coordinate pair)
      (collisionReads old regular coordinate pair) := by
  intro a b agree
  unfold collisionHit
  rw [agree _ (.inl rfl), agree _ (.inr rfl)]

private theorem flatMap_length_le {A : Type u} {B : Type v} (xs : List A) (f : A → List B)
    (cap : Nat) (short : ∀ a ∈ xs, (f a).length ≤ cap) :
    (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have aBound := short a List.mem_cons_self
    have tail := ih (fun x hx => short x (List.mem_cons_of_mem _ hx))
    omega

private noncomputable def touchingPairs (x : V) : List (V × V) :=
  (groupNeighbors old regular coordinate group x).map (x, ·) ++
    (groupNeighbors old regular coordinate group x).map (·, x)

omit [DecidableEq V] in
private theorem touchingPairs_length (x : V) (cap : Nat)
    (h : (groupNeighbors old regular coordinate group x).length ≤ cap) :
    (touchingPairs old regular coordinate group x).length ≤ 2 * cap := by
  simp only [touchingPairs, List.length_append, List.length_map]
  omega

private theorem coverPairs_for_coin (v : V) (active : coordinate < group) (cap : Nat)
    (bounded : ∀ x, (groupNeighbors old regular coordinate group x).length ≤ cap)
    (coin : MixingPotentials.Coin G D) :
    ∃ covered : List (V × V), covered.length ≤ 4 * cap ∧
      ∀ p ∈ groupPairs old regular coordinate group v, collisionReads old regular coordinate p coin → p ∈ covered := by
  obtain ⟨cover, _, bound, covers⟩ := KempeRound.coin_affects_at_most_two old (partner coordinate)
    (partner_involutive coordinate) regular coin
  refine ⟨cover.flatMap (touchingPairs old regular coordinate group), ?_, ?_⟩
  · have h := flatMap_length_le cover (touchingPairs old regular coordinate group) (2 * cap)
      (fun x _ => touchingPairs_length old regular coordinate group x cap (bounded x))
    exact Nat.le_trans h (by
      have t := Nat.mul_le_mul_right (2 * cap) bound
      simpa only [← Nat.mul_assoc, show 2 * 2 = 4 from rfl] using t)
  · rintro ⟨x,y⟩ inList shared
    have edge := ((mem_groupPairs old regular coordinate group).mp inList).2
    have hwidth := groupNeighbors_widths old regular coordinate group edge
    rcases shared with xc | yc
    · have hx := covers x xc (partner_ne_self_of_active (hwidth.1.symm ▸ active))
      exact List.mem_flatMap.mpr ⟨x, hx, List.mem_append_left _ (List.mem_map.mpr ⟨y, edge, rfl⟩)⟩
    · have hy := covers y yc (partner_ne_self_of_active (hwidth.2.symm ▸ active))
      have edge' := groupNeighbors_symm old regular coordinate group edge
      exact List.mem_flatMap.mpr ⟨y, hy, List.mem_append_right _ (List.mem_map.mpr ⟨x, edge', rfl⟩)⟩

/-- If a prefix class has at most `cap` candidates in each neighborhood,
the dependency degree of the group indicators is at most `8 * cap`. -/
theorem groupPair_dependency_degree_le (v : V) (active : coordinate < group) (cap : Nat)
    (bounded : ∀ x, (groupNeighbors old regular coordinate group x).length ≤ cap)
    (p : V × V) :
    ((groupPairs old regular coordinate group v).filter
      (DependencyColoring.adjacent (collisionReads old regular coordinate) p)).length ≤ 8 * cap := by
  obtain ⟨left, nleft, hleft⟩ := coverPairs_for_coin old regular coordinate group v active cap bounded
    (missingCoin old regular coordinate p.1)
  obtain ⟨right, nright, hright⟩ := coverPairs_for_coin old regular coordinate group v active cap bounded
    (missingCoin old regular coordinate p.2)
  apply Nat.le_trans _ (show (left ++ right).length ≤ 8 * cap by simp only [List.length_append]; omega)
  apply (List.filter_sublist.nodup (groupPairs_nodup old regular coordinate group v)).length_le_of_subset
  intro z hz
  obtain ⟨inList, adjacent⟩ := List.mem_filter.mp hz
  have overlap : DependencyColoring.Overlap (collisionReads old regular coordinate) p z :=
    ((DependencyColoring.adjacent_iff _ _ _).mp adjacent).2
  obtain ⟨coin, loc | loc, other⟩ := overlap
  · exact List.mem_append_left _ (hleft z inList (loc.symm ▸ other))
  · exact List.mem_append_right _ (hright z inList (loc.symm ▸ other))

/-- The singleton-color potential in the neighborhood of a vertex. -/
noncomputable def singletonNeighborhoodPotential (x : V) (target : Fin (D + 1)) : Rat :=
  total (neighbors G x) (fun y => kernel coordinate target (old.missingColor regular y))

omit [DecidableEq V] in
theorem singletonNeighborhoodPotential_eq_groupNeighbors {x : V}
    (widthX : width (old.missingColor regular x) = group) :
    singletonNeighborhoodPotential old regular coordinate x (old.missingColor regular x) =
      ((groupNeighbors old regular coordinate group x).length : Rat) * remainingWeight (group - coordinate) := by
  rw [← total_const]
  unfold singletonNeighborhoodPotential groupNeighbors
  rw [total_filter]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have widthEq : group = width (old.missingColor regular y) ↔
      width (old.missingColor regular y) = group := eq_comm
  by_cases other : width (old.missingColor regular y) = group <;>
    cases mask : prefixAgreement coordinate (old.missingColor regular x) (old.missingColor regular y) <;>
    simp [kernel, widthEq, other, widthX, eligiblePair, mask, collisionKernel]

omit [DecidableEq V] in
/-- A neighborhood singleton-potential cap bounds the number of possible
collision partners in every active prefix class. -/
theorem groupNeighbors_length_le_of_singletons (K : Rat) (cap : Nat)
    (singletons : ∀ x target, singletonNeighborhoodPotential old regular coordinate x target ≤ K)
    (rounded : K ≤ (cap : Rat) * remainingWeight (group - coordinate)) (x : V) :
    (groupNeighbors old regular coordinate group x).length ≤ cap := by
  by_cases hx : width (old.missingColor regular x) = group
  · have bound := Rat.le_trans (singletons x (old.missingColor regular x)) rounded
    rw [singletonNeighborhoodPotential_eq_groupNeighbors old regular coordinate group hx] at bound
    apply Nat.le_of_not_gt
    intro tooMany
    have larger := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr tooMany)
      (remainingWeight_pos (group - coordinate))
    exact Rat.not_lt.mpr bound larger
  · have gone : groupNeighbors old regular coordinate group x = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy he
      exact hx (groupNeighbors_widths old regular coordinate group (List.mem_filter.mpr ⟨hy, he⟩)).1
    simp [gone]

/-- The group-restricted collision potential summed over rooted two-edge walks. -/
noncomputable def groupScore (v : V) : Rat :=
  total (neighbors G v) fun x => total (neighbors G x) fun y =>
    let a := old.missingColor regular x
    let b := old.missingColor regular y
    if width a = group ∧ width b = group then kernel coordinate a b else 0

private theorem total_flatMap {A : Type u} {B : Type v} (xs : List A) (rows : A → List B) (f : B → Rat) :
    total (xs.flatMap rows) f = total xs (fun x => total (rows x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *
    rw [ih]

private theorem total_filter_count {A : Type u} (xs : List A) (hit : A → Bool) :
    total xs (fun a => if hit a then (1 : Rat) else 0) = ((xs.filter hit).length : Rat) := by
  rw [← total_filter, total_const, Rat.mul_one]

private theorem total_mul_const {A : Type u} (xs : List A) (f : A → Rat) (w : Rat) :
    total xs (fun a => f a * w) = total xs f * w := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x * w + total xs (fun y => f y * w) = (f x + total xs f) * w
    rw [ih, Rat.add_mul]

/-- A coordinate round's actual active-group score is its common kernel
weight times the count of the eligible indicator terms. -/
theorem groupScore_recolor_eq_count (v : V) (active : coordinate < group)
    (bits : MixingPotentials.Coin G D → Bool) :
    groupScore (recolor old coordinate bits) regular (coordinate + 1) group v =
      (((groupPairs old regular coordinate group v).filter (fun p => collisionHit old regular coordinate p bits)).length : Rat) *
        remainingWeight (group - (coordinate + 1)) := by
  let weight := remainingWeight (group - (coordinate + 1))
  let tested := groupPairs old regular coordinate group v
  let hit := fun p => collisionHit old regular coordinate p bits
  have inner (x y : V) :
      (let a := (recolor old coordinate bits).missingColor regular x
       let b := (recolor old coordinate bits).missingColor regular y
       if width a = group ∧ width b = group then kernel (coordinate + 1) a b else 0) =
      if eligiblePair old regular coordinate group x y then (if hit (x,y) then (1 : Rat) else 0) * weight else 0 := by
    let a := old.missingColor regular x
    let b := old.missingColor regular y
    simp only [recolor_missing, chooseColor_width]
    by_cases same : width a = group ∧ width b = group
    · have hG := same.1.trans same.2.symm
      have hActive : coordinate < width a := same.1.symm ▸ active
      change (if width a = group ∧ width b = group then _ else 0) = _
      rw [if_pos same, kernel_chooseColor_active hG hActive]
      have hA : width (old.missingColor regular x) = group := same.1
      have hB : width (old.missingColor regular y) = group := same.2
      simp only [afterRound, collisionKernel, eligiblePair, hit, collisionHit, a, b, weight]
      simp only [hA, hB]
      cases prefixAgreement coordinate (old.missingColor regular x) (old.missingColor regular y) <;>
        by_cases hHit : (bit (old.missingColor regular x) coordinate ^^ bits (missingCoin old regular coordinate x)) =
          (bit (old.missingColor regular y) coordinate ^^ bits (missingCoin old regular coordinate y)) <;>
        simp [hHit]
    · change (if width a = group ∧ width b = group then _ else 0) = _
      rw [if_neg same]
      simp [eligiblePair, a, b, same]
  change _ = (((tested.filter hit).length : Rat) * weight)
  rw [← total_filter_count, ← total_mul_const]
  unfold groupScore tested groupPairs
  rw [total_flatMap]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change total (neighbors G x) (fun y =>
    let a := (recolor old coordinate bits).missingColor regular x
    let b := (recolor old coordinate bits).missingColor regular y
    if width a = group ∧ width b = group then kernel (coordinate + 1) a b else 0) = _
  simp only [inner, groupNeighbors, total, List.map_map, Function.comp_def]
  exact (total_filter (neighbors G x) (eligiblePair old regular coordinate group x)
    (fun y => (if hit (x,y) then (1 : Rat) else 0) * weight)).symm

/-- A tested group's score examines endpoints on at most two-edge walks from the root. -/
def scoreScope (G : Graph V) (v : V) : List V :=
  neighbors G v ++ (neighbors G v).flatMap (neighbors G)

omit [DecidableEq V] in
theorem scoreScope_length (regular : G.Regular D) (v : V) : (scoreScope G v).length ≤ D + D * D := by
  unfold scoreScope
  rw [List.length_append]
  have len (x : V) : (neighbors G x).length = D := regular x
  rw [len]
  exact Nat.add_le_add_left (by
    have bound := flatMap_length_le (neighbors G v) (neighbors G) D (fun x _ => Nat.le_of_eq (len x))
    rwa [len] at bound) D

omit [DecidableEq V] in
theorem scoreScope_symm {a b : V} (h : a ∈ scoreScope G b) : b ∈ scoreScope G a := by
  have reverse {x y : V} (mem : x ∈ neighbors G y) : y ∈ neighbors G x :=
    List.mem_filter.mpr ⟨G.mem_vertices y, G.adj_symm (List.mem_filter.mp mem).2⟩
  rcases List.mem_append.mp h with direct | indirect
  · exact List.mem_append_left _ (reverse direct)
  · obtain ⟨c, fromB, toA⟩ := List.mem_flatMap.mp indirect
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, reverse toA, reverse fromB⟩)

/-- The finite event for an active group's score exceeding a specified bound. -/
noncomputable def groupScoreExceeds (v : V) (bound : Rat) (bits : MixingPotentials.Coin G D → Bool) : Bool :=
  decide (bound < groupScore (recolor old coordinate bits) regular (coordinate + 1) group v)

/-- A collision test reads only coins with active endpoints in its two-step scope. -/
theorem groupScoreExceeds_depends (v : V) (active : coordinate < group) (bound : Rat) :
    FiniteProbability.DependsOn (groupScoreExceeds old regular coordinate group v bound)
      (fun coin => ∃ x ∈ scoreScope G v, x ∈ MixingPotentials.endpoints old regular (partner coordinate) coin) := by
  intro a b agree
  unfold groupScoreExceeds
  rw [groupScore_recolor_eq_count old regular coordinate group v active a,
    groupScore_recolor_eq_count old regular coordinate group v active b]
  have same (p : V × V) (member : p ∈ groupPairs old regular coordinate group v) :
      collisionHit old regular coordinate p a = collisionHit old regular coordinate p b := by
    obtain ⟨x, y⟩ := p
    obtain ⟨fromV, toY⟩ := (mem_groupPairs old regular coordinate group).mp member
    obtain ⟨wx, wy⟩ := groupNeighbors_widths old regular coordinate group toY
    have atY : y ∈ neighbors G x := (List.mem_filter.mp toY).1
    apply collisionHit_depends old regular coordinate (x,y) a b
    intro coin used
    apply agree
    rcases used with left | right
    · exact ⟨x, List.mem_append_left _ fromV, (MixingPotentials.mem_endpoints old regular _).mpr
        ⟨left, partner_ne_self_of_active (wx.symm ▸ active)⟩⟩
    · exact ⟨y, List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, fromV, atY⟩),
        (MixingPotentials.mem_endpoints old regular _).mpr ⟨right, partner_ne_self_of_active (wy.symm ▸ active)⟩⟩
  rw [List.filter_congr same]

omit [DecidableEq V] in
/-- The singleton neighborhood test is the corresponding weighted potential. -/
theorem singletonNeighborhoodPotential_eq_potential (x : V) (target : Fin (D + 1)) :
    singletonNeighborhoodPotential old regular coordinate x target =
      MixingPotentials.potential regular (fun y => if G.Adj x y then 1 else 0)
        (kernel coordinate target) old := by
  unfold singletonNeighborhoodPotential MixingPotentials.potential neighbors
  rw [total_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  by_cases has : G.adj x y = true <;> simp [Graph.Adj, has]

private theorem total_congr {A : Type u} (items : List A) {f g : A → Rat}
    (eq : ∀ x ∈ items, f x = g x) : total items f = total items g :=
  congrArg List.sum (List.map_congr_left eq)

private theorem total_only_one {A : Type u} [DecidableEq A] (items : List A) (nd : items.Nodup)
    (x : A) (inside : x ∈ items) (value : Rat) :
    total items (fun y => if y = x then value else 0) = value := by
  induction items with
  | nil => contradiction
  | cons y tail ih =>
    obtain ⟨away, ndTail⟩ := List.nodup_cons.mp nd
    by_cases same : y = x
    · subst y
      have zero : total tail (fun y => if y = x then value else 0) = 0 := by
        rw [total_congr tail (f := fun y => if y = x then value else 0) (g := fun _ => 0)
          (fun y hy => if_neg (fun he : y = x => away (he ▸ hy))), total_const, Rat.mul_zero]
      change (if x = x then value else 0) + total tail (fun y => if y = x then value else 0) = value
      simp [zero, Rat.add_zero]
    · have tailMem := (List.mem_cons.mp inside).resolve_left (Ne.symm same)
      change (if y = x then value else 0) + total tail (fun y => if y = x then value else 0) = value
      simp [same, ih ndTail tailMem, Rat.zero_add]

private theorem kernel_eq_group_sum (coordinate : Nat) (a b : Fin (D + 1)) :
    kernel coordinate a b = total (binaryExponents (D + 1)) (fun group =>
      if width a = group ∧ width b = group then kernel coordinate a b else 0) := by
  by_cases same : width a = width b
  · refine (total_only_one _ (binaryExponents_nodup _) _ (width_mem a) _).symm.trans ?_
    apply total_congr
    intro group _
    by_cases hg : group = width a
    · subst group
      simp [same]
    · have no : ¬ (width a = group ∧ width b = group) := fun eq => hg eq.1.symm
      simp [no, hg]
  · have zero : kernel coordinate a b = 0 := if_neg same
    rw [zero]
    have h := total_congr (binaryExponents (D + 1)) (g := fun _ => 0)
      (f := fun group => if width a = group ∧ width b = group then 0 else 0)
      (fun _ _ => ite_self _)
    rw [h, total_const, Rat.mul_zero]

omit [DecidableEq V] in
/-- The total two-step kernel is the sum of its tested group scores. -/
theorem localPotential_eq_group_sum (v : V) :
    localPotential old regular coordinate v =
      total (binaryExponents (D + 1)) (fun group => groupScore old regular coordinate group v) := by
  unfold localPotential groupScore
  rw [total_swap]
  apply total_congr
  intro x _
  rw [total_swap]
  apply total_congr
  intro y _
  exact kernel_eq_group_sum coordinate _ _

omit [DecidableEq V] in
theorem groupScore_nonneg (v : V) : 0 ≤ groupScore old regular coordinate group v := by
  unfold groupScore
  have h := total_mono (neighbors G v) (f := fun _ => 0) (g := fun x =>
    total (neighbors G x) fun y =>
      if width (old.missingColor regular x) = group ∧ width (old.missingColor regular y) = group then
        kernel coordinate (old.missingColor regular x) (old.missingColor regular y) else 0) (by
      intro x _
      have h := total_mono (neighbors G x) (f := fun _ => 0) (g := fun y =>
        if width (old.missingColor regular x) = group ∧ width (old.missingColor regular y) = group then
          kernel coordinate (old.missingColor regular x) (old.missingColor regular y) else 0) (by
          intro y _
          split
          · exact (kernel_unit coordinate _ _).1
          · exact Rat.le_refl)
      simpa only [total_const, Rat.mul_zero] using h)
  simpa only [total_const, Rat.mul_zero] using h

/-- Inactive groups have identical scores before and after the round. -/
theorem groupScore_unchanged_of_inactive (v : V) (inactive : group ≤ coordinate)
    (bits : MixingPotentials.Coin G D → Bool) :
    groupScore (recolor old coordinate bits) regular (coordinate + 1) group v =
      groupScore old regular coordinate group v := by
  unfold groupScore
  apply total_congr
  intro x _
  apply total_congr
  intro y _
  simp only [recolor_missing, chooseColor_width]
  by_cases same : width (old.missingColor regular x) = group ∧ width (old.missingColor regular y) = group
  · rw [if_pos same, if_pos same]
    exact kernel_chooseColor_inactive (same.1.trans same.2.symm) (same.1.symm ▸ inactive) _ _
  · rw [if_neg same, if_neg same]

/-- A single group mean is bounded by the mean of the full nonnegative score. -/
theorem expected_groupScore_le_expected_total (v : V) (listed : group ∈ binaryExponents (D + 1)) :
    (KempeRound.law G (D + 1)).expectation
        (fun bits => groupScore (recolor old coordinate bits) regular (coordinate + 1) group v) ≤
      (KempeRound.law G (D + 1)).expectation
        (fun bits => localPotential (recolor old coordinate bits) regular (coordinate + 1) v) := by
  apply expectation_mono
  intro bits
  rw [localPotential_eq_group_sum]
  rw [← total_only_one (binaryExponents (D + 1)) (binaryExponents_nodup _) group listed
    (groupScore (recolor old coordinate bits) regular (coordinate + 1) group v)]
  apply total_mono
  intro g _
  by_cases same : g = group
  · subst g
    rw [if_pos (Eq.refl group)]
    exact Rat.le_refl
  · rw [if_neg same]
    exact groupScore_nonneg _ _ _ _ _

/-- If every active-group test stays near its mean, the full collision score
increases by at most its shared-coin correction and one error per group. -/
theorem localPotential_update (v : V) (bits : MixingPotentials.Coin G D → Bool)
    (error : Rat) (herror : 0 ≤ error)
    (groupsGood : ∀ group ∈ binaryExponents (D + 1), coordinate < group →
      groupScore (recolor old coordinate bits) regular (coordinate + 1) group v ≤
        (KempeRound.law G (D + 1)).expectation
          (fun draw => groupScore (recolor old coordinate draw) regular (coordinate + 1) group v) + error) :
    localPotential (recolor old coordinate bits) regular (coordinate + 1) v ≤
      localPotential old regular coordinate v + localCorrection old regular coordinate v +
        ((binaryExponents (D + 1)).length : Rat) * error := by
  let P := KempeRound.law G (D + 1)
  let f := fun (g : Nat) draw => groupScore (recolor old coordinate draw) regular (coordinate + 1) g v
  let count := ((binaryExponents (D + 1)).length : Rat)
  have hexpect : P.expectation (fun draw => localPotential (recolor old coordinate draw) regular (coordinate + 1) v) =
      total (binaryExponents (D + 1)) (fun g => P.expectation (f g)) := by
    simp only [localPotential_eq_group_sum]
    exact expectation_total P _ f
  have hbound : localPotential (recolor old coordinate bits) regular (coordinate + 1) v ≤
      P.expectation (fun draw => localPotential (recolor old coordinate draw) regular (coordinate + 1) v) + count * error := by
    rw [localPotential_eq_group_sum, hexpect, ← total_const (binaryExponents (D + 1)) error, ← total_add]
    apply total_mono
    intro g hg
    by_cases active : coordinate < g
    · exact groupsGood g hg active
    · have one (draw : MixingPotentials.Coin G D → Bool) :
          f g draw = groupScore old regular coordinate g v :=
        groupScore_unchanged_of_inactive old regular coordinate g v (Nat.le_of_not_gt active) draw
      change f g bits ≤ P.expectation (f g) + error
      rw [one bits, funext one, P.expectation_const]
      have h := (Rat.add_le_add_left (c := groupScore old regular coordinate g v)).mpr herror
      simpa only [Rat.add_zero] using h
  exact Rat.le_trans hbound (Rat.add_le_add_right.mpr (expected_localPotential_le old regular coordinate v))

/-- The number of missing colors from a palette group in a neighborhood. -/
noncomputable def groupNeighborhoodSize (x : V) : Nat :=
  ((neighbors G x).filter (fun y => decide (width (old.missingColor regular y) = group))).length

omit [DecidableEq V] in
private theorem groupScore_initial_eq (v : V) :
    groupScore old regular 0 group v =
      total ((neighbors G v).filter (fun x => decide (width (old.missingColor regular x) = group))) (fun x =>
        ((groupNeighborhoodSize old regular group x : Nat) : Rat) * remainingWeight group) := by
  unfold groupScore
  rw [total_filter]
  apply total_congr
  intro x _
  by_cases hx : width (old.missingColor regular x) = group
  · simp only [decide_eq_true hx, if_true]
    have hRow : (fun y =>
        if width (old.missingColor regular x) = group ∧ width (old.missingColor regular y) = group then
          kernel 0 (old.missingColor regular x) (old.missingColor regular y) else 0) =
        fun y => if decide (width (old.missingColor regular y) = group) then remainingWeight group else 0 := by
      funext y
      by_cases hy : width (old.missingColor regular y) = group
      · simp [kernel, prefixAgreement, collisionKernel, hx, hy]
      · simp [hx, hy]
    rw [hRow, ← total_filter, total_const]
    rfl
  · simp only [hx, false_and, if_false, decide_false, Bool.false_eq_true]
    rw [total_const, Rat.mul_zero]

omit [DecidableEq V] in
theorem groupScore_initial_le (v : V) (cap : Rat)
    (bounded : ∀ x, (groupNeighborhoodSize old regular group x : Rat) ≤ cap) :
    groupScore old regular 0 group v ≤ (cap * cap) * remainingWeight group := by
  rw [groupScore_initial_eq]
  have nonneg : 0 ≤ cap := Rat.le_trans Rat.natCast_nonneg (bounded v)
  have weightNonneg := Rat.le_of_lt (remainingWeight_pos group)
  calc
    _ ≤ total ((neighbors G v).filter (fun y => decide (width (old.missingColor regular y) = group)))
        (fun _ => cap * remainingWeight group) :=
      total_mono _ (fun x _ => Rat.mul_le_mul_of_nonneg_right (bounded x) weightNonneg)
    _ = (groupNeighborhoodSize old regular group v : Rat) * (cap * remainingWeight group) := total_const _ _
    _ ≤ _ := by
      rw [Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_right (bounded v) (Rat.mul_nonneg nonneg weightNonneg)

omit [DecidableEq V] in
/-- The initial two-step score is controlled by the squared neighborhood
group totals, weighted by the inverse group sizes. -/
theorem localPotential_initial_le (v : V) (cap : Nat → Rat)
    (bounded : ∀ group ∈ binaryExponents (D + 1), ∀ x,
      (groupNeighborhoodSize old regular group x : Rat) ≤ cap group) :
    localPotential old regular 0 v ≤
      ((binaryExponents (D + 1)).map (fun group => (cap group * cap group) * remainingWeight group)).sum := by
  rw [localPotential_eq_group_sum]
  exact total_mono _ (fun group hg => groupScore_initial_le old regular group v (cap group) (bounded group hg))

omit [DecidableEq V] in
/-- Before coordinate mixing, a weighted singleton test is the weighted
mass of its whole group times the reciprocal of that group's cardinality. -/
theorem initial_singleton_eq_group (weights : V → Rat) (target : Fin (D + 1)) :
    MixingPotentials.potential regular weights (kernel 0 target) old =
      MixingPotentials.potential regular weights
        (fun color => if color ∈ groupColors (width target) (width_mem target) then 1 else 0) old *
          remainingWeight (width target) := by
  unfold MixingPotentials.potential
  let f := fun x =>
    weights x * (if old.missingColor regular x ∈ groupColors (width target) (width_mem target) then 1 else 0)
  change total G.vertices (fun x => weights x * kernel 0 target (old.missingColor regular x)) =
    total G.vertices f * remainingWeight (width target)
  rw [← total_mul_const G.vertices f (remainingWeight (width target))]
  apply total_congr
  intro x _
  by_cases same : width target = width (old.missingColor regular x)
  · simp [kernel, prefixAgreement, collisionKernel, same, mem_groupColors_iff, f]
  · have diff := Ne.symm same
    simp [kernel, same, diff, mem_groupColors_iff, f, Rat.mul_zero, Rat.zero_mul]

omit [DecidableEq V] in
theorem neighborhoodWeightMass (regular : G.Regular D) (v : V) :
    MixingPotentials.weightMass G (fun y => if G.Adj v y then 1 else 0) = (D : Rat) := by
  change total G.vertices (fun y => if G.adj v y then 1 else 0) = _
  rw [total_filter_count]
  exact congrArg (fun n : Nat => (n : Rat)) (regular v)

omit [DecidableEq V] in
theorem groupNeighborhoodSize_eq_potential (v : V) (listed : group ∈ binaryExponents (D + 1)) :
    (groupNeighborhoodSize old regular group v : Rat) =
      MixingPotentials.potential regular (fun y => if G.Adj v y then 1 else 0)
        (fun color => if color ∈ groupColors group listed then 1 else 0) old := by
  unfold groupNeighborhoodSize neighbors
  rw [← total_filter_count, total_filter]
  change _ = total G.vertices (fun y => (if G.Adj v y then 1 else 0) *
    (if old.missingColor regular y ∈ groupColors group listed then 1 else 0))
  apply total_congr
  intro y _
  by_cases e : G.adj v y = true <;>
    by_cases g : width (old.missingColor regular y) = group <;>
      simp [Graph.Adj, e, g, mem_groupColors_iff]

/-- The original manuscript's number of adjacent equal missing colors along
all rooted two-edge walks. -/
noncomputable def equalMissingCount (v : V) : Nat :=
  ((neighbors G v).map fun x => ((neighbors G x).filter
    (fun y => decide (old.missingColor regular x = old.missingColor regular y))).length).sum

private theorem cast_list_nat_sum {A : Type u} (xs : List A) (f : A → Nat) :
    ((xs.map f).sum : Rat) = total xs (fun x => (f x : Rat)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Rat.natCast_add] at *
    rw [ih]

omit [DecidableEq V] in
theorem localPotential_eq_equalMissingCount (v : V) (finished : (D + 1).log2 ≤ coordinate) :
    localPotential old regular coordinate v = (equalMissingCount old regular v : Rat) := by
  unfold localPotential equalMissingCount
  rw [cast_list_nat_sum]
  apply total_congr
  intro x _
  rw [← total_filter_count]
  apply total_congr
  intro y _
  rw [kernel_eq_equality _ _ _ finished]
  by_cases eq : old.missingColor regular x = old.missingColor regular y <;> simp [eq]

end CollisionTests

end WeakTotalColoring.CoordinateKempeMixing
