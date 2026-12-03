import WeakTotalColoring.FiniteTrials
import WeakTotalColoring.Mixing

namespace WeakTotalColoring.ModularPairing

private def partnerValue (q shift color : Nat) : Nat :=
  if color ≤ shift then shift - color else shift + q - color

/-- The unique partner with sum equal to `shift` modulo the palette size. -/
def partner {q : Nat} (shift color : Fin q) : Fin q :=
  ⟨partnerValue q shift.val color.val, by
    have hs := shift.isLt
    have hc := color.isLt
    unfold partnerValue
    split <;> omega⟩

/-- The shift at which `first` and `second` are partners. -/
def pairingIndex {q : Nat} (first second : Fin q) : Fin q :=
  if h : first.val + second.val < q then ⟨first.val + second.val, h⟩
  else ⟨first.val + second.val - q, by have h₁ := first.isLt; have h₂ := second.isLt; omega⟩

@[simp] theorem partner_involution {q : Nat} (shift color : Fin q) :
    partner shift (partner shift color) = color := by
  have hs := shift.isLt
  have hc := color.isLt
  apply Fin.ext
  change partnerValue q shift.val (partnerValue q shift.val color.val) = color.val
  unfold partnerValue
  split <;> split <;> omega

@[simp] theorem partner_pairingIndex {q : Nat} (first second : Fin q) :
    partner (pairingIndex first second) first = second := by
  have hf := first.isLt
  have hs := second.isLt
  apply Fin.ext
  change partnerValue q (pairingIndex first second).val first.val = second.val
  unfold pairingIndex
  split <;> unfold partnerValue <;> simp only <;> split <;> omega

theorem shift_partner_injective {q : Nat} (color : Fin q) :
    Function.Injective (fun shift => partner shift color) := by
  intro first second heq
  have hf := first.isLt
  have hs := second.isLt
  have hc := color.isLt
  have hv := congrArg Fin.val heq
  change partnerValue q first.val color.val = partnerValue q second.val color.val at hv
  unfold partnerValue at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

@[simp] theorem pairingIndex_partner {q : Nat} (shift color : Fin q) :
    pairingIndex color (partner shift color) = shift :=
  shift_partner_injective color (partner_pairingIndex color (partner shift color))

/-- Each unordered pair of distinct colors appears in a unique shift, and the same identity
    describes the singleton case. -/
theorem partner_eq_iff_shift {q : Nat} (shift first second : Fin q) :
    partner shift first = second ↔ shift = pairingIndex first second := by
  constructor
  · intro heq
    rw [← heq, pairingIndex_partner]
  · rintro rfl
    exact partner_pairingIndex first second

theorem partner_eq_iff_reciprocal {q : Nat} (shift first second : Fin q) :
    partner shift first = second ↔ partner shift second = first := by
  constructor <;> intro heq <;> rw [← heq, partner_involution]

theorem shift_partner_bijective {q : Nat} (color : Fin q) :
    Function.Injective (fun shift => partner shift color) ∧ Function.Surjective (fun shift => partner shift color) :=
  ⟨shift_partner_injective color, fun y => ⟨pairingIndex color y, partner_pairingIndex color y⟩⟩

private theorem finRange_map_perm {q : Nat} (f : Fin q → Fin q)
    (oneToOne : Function.Injective f) (onto : Function.Surjective f) :
    ((List.finRange q).map f).Perm (List.finRange q) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange q).map _
    (fun _ _ ne eq => ne (oneToOne eq))) (List.nodup_finRange q)).mpr
  intro c
  refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
  obtain ⟨x, hx⟩ := onto c
  exact List.mem_map.mpr ⟨x, List.mem_finRange _, hx⟩

/-- For a fixed shift, the partner function permutes the palette. -/
theorem map_partner_fixed_shift_perm {q : Nat} (shift : Fin q) :
    ((List.finRange q).map (partner shift)).Perm (List.finRange q) := by
  apply finRange_map_perm
  · intro a b eq
    have e := congrArg (partner shift) eq
    simpa only [partner_involution] using e
  · intro a
    exact ⟨partner shift a, partner_involution shift a⟩

/-- Fixing one color and enumerating all shifts enumerates the entire palette once. -/
theorem map_partner_fixed_color_perm {q : Nat} (color : Fin q) :
    ((List.finRange q).map (fun shift => partner shift color)).Perm (List.finRange q) :=
  finRange_map_perm _ (shift_partner_bijective color).1 (shift_partner_bijective color).2

/-- Sampling a shift uniformly, any specified color is the partner of a fixed color with
    probability `1/q`, for even and odd palette sizes alike. -/
theorem partner_mass {q : Nat} (first second : Fin q) :
    (FiniteProbability.uniformFin q first.pos).mass (fun shift => decide (partner shift first = second)) =
      1 / (q : Rat) := by
  have hevent : (fun shift => decide (partner shift first = second)) =
      (fun shift => decide (shift = pairingIndex first second)) := by
    funext shift
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact partner_eq_iff_shift shift first second
  rw [hevent, FiniteProbability.uniformFin_mass_eq]

private def partsAt {q : Nat} (shift color : Fin q) : List (Mixing.Part (Fin q)) :=
  let mate := partner shift color
  if color.val < mate.val then [.pair color mate]
  else if color = mate then [.singleton color] else []

private def colorsAt {q : Nat} (shift color : Fin q) : List (Fin q) :=
  (partsAt shift color).flatMap Mixing.Part.colors

private theorem colorsAt_nodup {q : Nat} (shift color : Fin q) : (colorsAt shift color).Nodup := by
  unfold colorsAt partsAt
  dsimp only
  split
  · rename_i hlt
    have hne : color ≠ partner shift color := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
    simp [Mixing.Part.colors, hne]
  · split <;> simp [Mixing.Part.colors]

private theorem mem_colorsAt {q : Nat} (shift color leaf : Fin q) :
    leaf ∈ colorsAt shift color ↔ color.val ≤ (partner shift color).val ∧
      (leaf = color ∨ leaf = partner shift color) := by
  by_cases hlt : color.val < (partner shift color).val
  · have hle := Nat.le_of_lt hlt
    simp [colorsAt, partsAt, hlt, hle, Mixing.Part.colors]
  · by_cases hsame : color = partner shift color
    · have hval := congrArg Fin.val hsame
      have hle : color.val ≤ (partner shift color).val := by omega
      simp only [colorsAt, partsAt, if_neg hlt, if_pos hsame, List.flatMap_cons, Mixing.Part.colors,
        List.flatMap_nil, List.append_nil, List.mem_singleton, hle, true_and]
      exact ⟨Or.inl, fun hp => hp.elim id (fun e => e.trans hsame.symm)⟩
    · have hval : color.val ≠ (partner shift color).val := fun heq => hsame (Fin.ext heq)
      have hle : ¬color.val ≤ (partner shift color).val := by omega
      simp [colorsAt, partsAt, hlt, hsame, hle]

private theorem representative_eq {q : Nat} (shift : Fin q) {a b leaf : Fin q}
    (ha : leaf ∈ colorsAt shift a) (hb : leaf ∈ colorsAt shift b) : a = b := by
  obtain ⟨haLe, ha | ha⟩ := (mem_colorsAt shift a leaf).mp ha
  · obtain ⟨hbLe, hb | hb⟩ := (mem_colorsAt shift b leaf).mp hb
    · exact ha.symm.trans hb
    · have hab := ha.symm.trans hb
      have hba : b = partner shift a := (partner_eq_iff_reciprocal shift b a).mp hab.symm |>.symm
      have va := congrArg Fin.val hab
      have vb := congrArg Fin.val hba
      exact Fin.ext (by omega)
  · obtain ⟨hbLe, hb | hb⟩ := (mem_colorsAt shift b leaf).mp hb
    · have hba := hb.symm.trans ha
      have hab : a = partner shift b := (partner_eq_iff_reciprocal shift a b).mp hba.symm |>.symm
      have va := congrArg Fin.val hab
      have vb := congrArg Fin.val hba
      exact Fin.ext (by omega)
    · have heq := congrArg (partner shift) (ha.symm.trans hb)
      simpa only [partner_involution] using heq

private theorem colorsAt_flatMap_nodup {q : Nat} (shift : Fin q) (xs : List (Fin q)) (hnd : xs.Nodup) :
    (xs.flatMap (colorsAt shift)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨colorsAt_nodup shift a, ih hxs, ?_⟩
    intro c hc d hd heq
    subst d
    obtain ⟨b, hb, hcb⟩ := List.mem_flatMap.mp hd
    exact ha (representative_eq shift hc hcb ▸ hb)

private theorem flatMap_parts_colors {q : Nat} (shift : Fin q) (xs : List (Fin q)) :
    (xs.flatMap (partsAt shift)).flatMap Mixing.Part.colors = xs.flatMap (colorsAt shift) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_append, colorsAt, ih]

/-- Turn the modular involution into the palette partition used by the energy lemma. -/
def pairing {q : Nat} (shift : Fin q) : Mixing.Pairing (List.finRange q) where
  parts := (List.finRange q).flatMap (partsAt shift)
  covers := by
    rw [flatMap_parts_colors]
    apply (List.perm_ext_iff_of_nodup (colorsAt_flatMap_nodup shift _ (List.nodup_finRange q))
      (List.nodup_finRange q)).mpr
    intro leaf
    refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
    by_cases hle : leaf.val ≤ (partner shift leaf).val
    · exact List.mem_flatMap.mpr ⟨leaf, List.mem_finRange _, (mem_colorsAt shift leaf leaf).mpr ⟨hle, .inl rfl⟩⟩
    · have hmate : (partner shift leaf).val ≤ (partner shift (partner shift leaf)).val := by
        rw [partner_involution]
        exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
      exact List.mem_flatMap.mpr ⟨partner shift leaf, List.mem_finRange _,
        (mem_colorsAt shift _ leaf).mpr ⟨hmate, .inr (partner_involution shift leaf).symm⟩⟩

theorem pair_mem_pairing_iff {q : Nat} (shift first second : Fin q) :
    Mixing.Part.pair first second ∈ (pairing shift).parts ↔
      first.val < second.val ∧ partner shift first = second := by
  change Mixing.Part.pair first second ∈ (List.finRange q).flatMap (partsAt shift) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨color, _, hpart⟩
    unfold partsAt at hpart
    dsimp only at hpart
    split at hpart
    · rename_i hlt
      simp only [List.mem_singleton, Mixing.Part.pair.injEq] at hpart
      obtain ⟨rfl, heq⟩ := hpart
      exact ⟨heq ▸ hlt, heq.symm⟩
    · split at hpart <;> simp at hpart
  · rintro ⟨hlt, hmate⟩
    refine ⟨first, List.mem_finRange _, ?_⟩
    simp [partsAt, hmate, hlt]

theorem singleton_mem_pairing_iff {q : Nat} (shift color : Fin q) :
    Mixing.Part.singleton color ∈ (pairing shift).parts ↔ partner shift color = color := by
  change Mixing.Part.singleton color ∈ (List.finRange q).flatMap (partsAt shift) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hpart⟩
    unfold partsAt at hpart
    dsimp only at hpart
    split at hpart
    · simp at hpart
    · split at hpart
      · rename_i heq
        simp only [List.mem_singleton, Mixing.Part.singleton.injEq] at hpart
        subst a
        exact heq.symm
      · simp at hpart
  · intro mate
    have notLower : ¬color.val < (partner shift color).val := by rw [mate]; omega
    refine ⟨color, List.mem_finRange _, ?_⟩
    simp only [partsAt, if_neg notLower, if_pos mate.symm, List.mem_singleton]

/-- The matching distribution obtained by drawing a uniform modular shift. -/
def randomPairing (q : Nat) (hq : 0 < q) : FiniteProbability (Mixing.Pairing (List.finRange q)) :=
  (FiniteProbability.uniformFin q hq).map pairing

/-- The squared difference from a color to its modular partner. -/
def partnerDifference {q : Nat} (shift : Fin q) (z : Fin q → Rat) (c : Fin q) : Rat :=
  (z c - z (partner shift c)) * (z c - z (partner shift c))

private theorem part_partner_sum {q : Nat} (shift : Fin q) (z : Fin q → Rat) (part : Mixing.Part (Fin q))
    (mem : part ∈ (pairing shift).parts) :
    (part.colors.map (partnerDifference shift z)).sum = 2 * part.difference z := by
  cases part with
  | singleton c =>
    have mate := (singleton_mem_pairing_iff shift c).mp mem
    simp [Mixing.Part.colors, Mixing.Part.difference, partnerDifference, mate, Rat.sub_self, Rat.add_zero]
  | pair a b =>
    have mate := ((pair_mem_pairing_iff shift a b).mp mem).2
    have reverse := (partner_eq_iff_reciprocal shift a b).mp mate
    simp only [Mixing.Part.colors, Mixing.Part.difference, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.add_zero, partnerDifference, mate, reverse]
    grind

/-- The partner sum counts each non-singleton pair twice and each singleton contributes zero. -/
theorem twice_matchedEnergy_eq_partner_sum {q : Nat} (shift : Fin q) (z : Fin q → Rat) :
    2 * Mixing.matchedEnergy (pairing shift) z =
      ((List.finRange q).map (partnerDifference shift z)).sum := by
  let parts := (pairing shift).parts
  have hsum := Mixing.sum_eq_of_perm ((pairing shift).covers.map (partnerDifference shift z))
  have hlocal (ps : List (Mixing.Part (Fin q))) (sub : ps ⊆ parts) :
      (((ps.flatMap Mixing.Part.colors).map (partnerDifference shift z)).sum) =
        2 * (ps.map (Mixing.Part.difference z)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have cur := part_partner_sum shift z p (sub List.mem_cons_self)
      have rest := ih (fun _ hp => sub (List.mem_cons_of_mem _ hp))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [cur, rest, Rat.mul_add]
  change 2 * (parts.map (Mixing.Part.difference z)).sum = _
  exact (hlocal parts (fun _ h => h)).symm.trans hsum

end WeakTotalColoring.ModularPairing
