import Std

namespace WeakTotalColoring.EntropyCompression

/-- A log with one erasure count per step and a digit for each unit of erasure cost. -/
structure ErasureLog (t R : Nat) where
  sizes : List Nat
  digits : List (Fin R)
  steps : sizes.length = t
  totalCost : sizes.sum ≤ t
  digitsCost : digits.length = sizes.sum

private def digitsOfFin {R : Nat} (hR : 0 < R) : (n : Nat) → Fin (R ^ n) → List (Fin R)
  | 0, _ => []
  | n + 1, x =>
    ⟨x.val % R, Nat.mod_lt _ hR⟩ :: digitsOfFin hR n
      ⟨x.val / R, (Nat.div_lt_iff_lt_mul hR).mpr (by simpa [Nat.pow_succ] using x.isLt)⟩

private def readDigits {R : Nat} : List (Fin R) → Nat
  | [] => 0
  | x :: xs => x.val + R * readDigits xs

private theorem digitsOfFin_length {R : Nat} (hR : 0 < R) (n : Nat) (x : Fin (R ^ n)) :
    (digitsOfFin hR n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digitsOfFin, ih]

private theorem readDigits_ofFin {R : Nat} (hR : 0 < R) (n : Nat) (x : Fin (R ^ n)) :
    readDigits (digitsOfFin hR n x) = x.val := by
  induction n with
  | zero =>
    have hx := x.isLt
    simp at hx
    change 0 = x.val
    omega
  | succ n ih =>
    simp only [digitsOfFin, readDigits, ih]
    exact Nat.mod_add_div x.val R

/-- A step erasing `j` assignments admits up to `R^j` possible records. For `j = 0` the
    unique code represents a step with no erasure. -/
structure StepRecord (R : Nat) where
  size : Nat
  number : Fin (R ^ size)

private def StepRecord.digits {R : Nat} (hR : 0 < R) (record : StepRecord R) : List (Fin R) :=
  digitsOfFin hR record.size record.number

private theorem StepRecord.digits_length {R : Nat} (hR : 0 < R) (record : StepRecord R) :
    (record.digits hR).length = record.size := digitsOfFin_length hR _ _

private theorem StepRecord.eq_of_digits_eq {R : Nat} (hR : 0 < R) {a b : StepRecord R}
    (hs : a.size = b.size) (hd : a.digits hR = b.digits hR) : a = b := by
  have hnums : a.number.val = b.number.val := by
    have h := congrArg readDigits hd
    simpa only [StepRecord.digits, readDigits_ofFin] using h
  obtain ⟨n, i⟩ := a
  obtain ⟨m, j⟩ := b
  change n = m at hs
  subst m
  have heq : i = j := Fin.ext hnums
  subst j
  rfl

/-- Numbered per-step records with the total erasure budget. -/
structure NumberedLog (t R : Nat) where
  records : List (StepRecord R)
  steps : records.length = t
  totalCost : (records.map StepRecord.size).sum ≤ t

private theorem flattenDigits_length {R : Nat} (hR : 0 < R) (records : List (StepRecord R)) :
    (records.flatMap (StepRecord.digits hR)).length = (records.map StepRecord.size).sum := by
  induction records with
  | nil => rfl
  | cons a records ih => simp [a.digits_length hR, ih]

def NumberedLog.toErasureLog {t R : Nat} (hR : 0 < R) (log : NumberedLog t R) : ErasureLog t R where
  sizes := log.records.map StepRecord.size
  digits := log.records.flatMap (StepRecord.digits hR)
  steps := by rw [List.length_map, log.steps]
  totalCost := log.totalCost
  digitsCost := flattenDigits_length hR log.records

private theorem records_eq_of_sizes_digits_eq {R : Nat} (hR : 0 < R) {xs ys : List (StepRecord R)}
    (hs : xs.map StepRecord.size = ys.map StepRecord.size)
    (hd : xs.flatMap (StepRecord.digits hR) = ys.flatMap (StepRecord.digits hR)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hs
    | cons b ys =>
      obtain ⟨hsize, hsizes⟩ := List.cons.inj hs
      have hd' := List.append_inj hd (by rw [a.digits_length hR, b.digits_length hR, hsize])
      rw [StepRecord.eq_of_digits_eq hR hsize hd'.1, ih hsizes hd'.2]

theorem NumberedLog.toErasureLog_injective {t R : Nat} (hR : 0 < R) :
    Function.Injective (NumberedLog.toErasureLog (t := t) hR) := by
  intro a b heq
  have hrecords := records_eq_of_sizes_digits_eq hR
    (congrArg ErasureLog.sizes heq) (congrArg ErasureLog.digits heq)
  cases a
  cases b
  simp_all

private def encodeSizes : List Nat → List Bool
  | [] => []
  | j :: js => List.replicate j true ++ false :: encodeSizes js

private theorem encodeSizes_length (sizes : List Nat) :
    (encodeSizes sizes).length = sizes.length + sizes.sum := by
  induction sizes with
  | nil => rfl
  | cons j js ih => simp [encodeSizes, ih]; omega

private def readSize : List Bool → Nat × List Bool
  | [] => (0, [])
  | false :: rest => (0, rest)
  | true :: rest => let (k, tail) := readSize rest; (k + 1, tail)

private theorem readSize_prefix (j : Nat) (tail : List Bool) :
    readSize (List.replicate j true ++ false :: tail) = (j, tail) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, readSize, ih]

private def readSizes : Nat → List Bool → List Nat
  | 0, _ => []
  | k + 1, code => let (j, tail) := readSize code; j :: readSizes k tail

private theorem readSizes_prefix (sizes : List Nat) (extra : List Bool) :
    readSizes sizes.length (encodeSizes sizes ++ extra) = sizes := by
  induction sizes with
  | nil => rfl
  | cons j js ih =>
    simp only [encodeSizes, List.length_cons, readSizes, List.append_assoc, List.cons_append,
      readSize_prefix, ih]

private def pad {α : Type u} (n : Nat) (fill : α) (xs : List α) : List α :=
  xs ++ List.replicate (n - xs.length) fill

private theorem pad_length {α : Type u} (n : Nat) (fill : α) (xs : List α)
    (hle : xs.length ≤ n) : (pad n fill xs).length = n := by simp [pad]; omega

private def ErasureLog.sizeWord {t R : Nat} (log : ErasureLog t R) : List Bool :=
  pad (2 * t) false (encodeSizes log.sizes)

private theorem ErasureLog.sizeWord_length {t R : Nat} (log : ErasureLog t R) :
    log.sizeWord.length = 2 * t := by
  apply pad_length
  rw [encodeSizes_length, log.steps]
  have h := log.totalCost
  omega

private theorem ErasureLog.sizes_eq_of_sizeWord_eq {t R : Nat} {a b : ErasureLog t R}
    (h : a.sizeWord = b.sizeWord) : a.sizes = b.sizes := by
  have ha : readSizes t a.sizeWord = a.sizes := by
    have hprefix := readSizes_prefix a.sizes (List.replicate (2 * t - (encodeSizes a.sizes).length) false)
    rw [a.steps] at hprefix
    exact hprefix
  have hb : readSizes t b.sizeWord = b.sizes := by
    have hprefix := readSizes_prefix b.sizes (List.replicate (2 * t - (encodeSizes b.sizes).length) false)
    rw [b.steps] at hprefix
    exact hprefix
  exact ha.symm.trans ((congrArg (readSizes t) h).trans hb)

private def ErasureLog.digitWord {t R : Nat} (fill : Fin R) (log : ErasureLog t R) : List (Fin R) :=
  pad t fill log.digits

private theorem ErasureLog.digitWord_length {t R : Nat} (fill : Fin R) (log : ErasureLog t R) :
    (log.digitWord fill).length = t := by
  apply pad_length
  rw [log.digitsCost]
  exact log.totalCost

private theorem ErasureLog.eq_of_words {t R : Nat} {a b : ErasureLog t R} (fill : Fin R)
    (hs : a.sizeWord = b.sizeWord) (hd : a.digitWord fill = b.digitWord fill) : a = b := by
  have hsizes := ErasureLog.sizes_eq_of_sizeWord_eq hs
  have hlen : a.digits.length = b.digits.length := by rw [a.digitsCost, b.digitsCost, hsizes]
  have hdigits := congrArg (List.take a.digits.length) hd
  unfold ErasureLog.digitWord pad at hdigits
  rw [← hlen] at hdigits
  simp only [List.take_left] at hdigits
  cases a
  cases b
  simp_all

private def words {α : Type u} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun a => (words alphabet n).map (List.cons a))

private theorem words_length {α : Type u} (alphabet : List α) (n : Nat) :
    (words alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [words, List.length_flatMap, List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ, Nat.mul_comm]

private theorem mem_words_iff {α : Type u} (alphabet : List α) (n : Nat) (word : List α) :
    word ∈ words alphabet n ↔ word.length = n ∧ ∀ a ∈ word, a ∈ alphabet := by
  induction n generalizing word with
  | zero => cases word <;> simp [words]
  | succ n ih =>
    cases word with
    | nil => simp [words, List.mem_flatMap, List.mem_map]
    | cons a tail =>
      simp only [words, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff, List.forall_mem_cons]
      constructor
      · rintro ⟨b, hb, w, hw, hba, hwt⟩
        subst b
        subst w
        obtain ⟨hℓ, hmem⟩ := (ih tail).mp hw
        exact ⟨hℓ, hb, hmem⟩
      · rintro ⟨hℓ, ha, hmem⟩
        exact ⟨a, ha, tail, (ih tail).mpr ⟨hℓ, hmem⟩, rfl, rfl⟩

private theorem words_nodup {α : Type u} {alphabet : List α} (hnd : alphabet.Nodup) (n : Nat) :
    (words alphabet n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have aux : ∀ xs : List α, xs.Nodup → (xs.flatMap
        (fun a => (words alphabet n).map (List.cons a))).Nodup := by
      intro xs hx
      induction xs with
      | nil => simp
      | cons a xs ihxs =>
        obtain ⟨ha, hx⟩ := List.nodup_cons.mp hx
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨ih.map _ (fun _ _ hne heq => hne (List.cons.inj heq).2), ihxs hx, ?_⟩
        intro z hz w hw heq
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
        obtain ⟨b, hb, hbword⟩ := List.mem_flatMap.mp hw
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hbword
        exact ha ((List.cons.inj heq).1.symm ▸ hb)
    exact aux alphabet hnd

/-- Input words of exactly `t` symbols from an alphabet of size `Q`. -/
abbrev Input (Q t : Nat) := {xs : List (Fin Q) // xs.length = t}

private def inputs (Q t : Nat) : List (Input Q t) :=
  (words (List.finRange Q) t).pmap Subtype.mk (fun _ hw => (mem_words_iff _ _ _).mp hw |>.1)

private theorem inputs_length (Q t : Nat) : (inputs Q t).length = Q ^ t := by
  simp [inputs, words_length]

private theorem inputs_nodup (Q t : Nat) : (inputs Q t).Nodup := by
  unfold inputs
  apply (words_nodup (List.nodup_finRange Q) t).pmap
  intro a b _ _ hne heq
  exact hne (congrArg Subtype.val heq)

private def codes (R F t : Nat) : List (List Bool × List (Fin R) × Fin F) :=
  (words [false, true] (2 * t)).flatMap fun mask =>
    (words (List.finRange R) t).flatMap fun digits =>
      (List.finRange F).map (fun final => (mask, digits, final))

private theorem codes_length (R F t : Nat) : (codes R F t).length = 4 ^ t * R ^ t * F := by
  simp only [codes, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate_nat, words_length, List.length_cons, List.length_nil]
  rw [Nat.pow_mul]
  simp only [show 2 ^ 2 = 4 by decide]
  ac_rfl

private theorem code_mem {R F t : Nat} (fill : Fin R) (log : ErasureLog t R) (final : Fin F) :
    (log.sizeWord, log.digitWord fill, final) ∈ codes R F t := by
  apply List.mem_flatMap.mpr
  refine ⟨log.sizeWord, (mem_words_iff _ _ _).mpr ⟨log.sizeWord_length, ?_⟩, ?_⟩
  · intro b _
    cases b <;> simp
  · apply List.mem_flatMap.mpr
    refine ⟨log.digitWord fill, (mem_words_iff _ _ _).mpr ⟨log.digitWord_length fill, ?_⟩,
      List.mem_map.mpr ⟨final, List.mem_finRange _, rfl⟩⟩
    exact fun i _ => List.mem_finRange i

/-- Padded erasure-count words use at most `4^t` encodings, and the digit stream uses at
    most `R^t`. If the recorded log and final state recover every length-`t` input, then
    the number `Q^t` of inputs is bounded by the number of such encodings. -/
theorem input_count_le_of_recoverable {Q R F t : Nat} (fill : Fin R)
    (record : Input Q t → ErasureLog t R × Fin F) (injective : Function.Injective record) :
    Q ^ t ≤ 4 ^ t * R ^ t * F := by
  let code := fun input : Input Q t =>
    ((record input).1.sizeWord, (record input).1.digitWord fill, (record input).2)
  have hcode : Function.Injective code := by
    intro a b heq
    apply injective
    apply Prod.ext
    · apply ErasureLog.eq_of_words fill
      · exact congrArg Prod.fst heq
      · exact congrArg (Prod.fst ∘ Prod.snd) heq
    · exact congrArg (Prod.snd ∘ Prod.snd) heq
  have hnd : ((inputs Q t).map code).Nodup :=
    (inputs_nodup Q t).map _ (fun _ _ hne heq => hne (hcode heq))
  have hsub : (inputs Q t).map code ⊆ codes R F t := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact code_mem fill (record i).1 (record i).2
  have hle := hnd.length_le_of_subset hsub
  simpa only [List.length_map, inputs_length, codes_length] using hle

private theorem geometric_growth_lower (A Q t : Nat) (h : A < Q) :
    (A + t) * A ^ t ≤ A * Q ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hcoef : (A + (t + 1)) * A ≤ (A + t) * Q := by
      calc
        (A + (t + 1)) * A = (A + t) * A + A := by rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
        _ ≤ (A + t) * A + (A + t) := by omega
        _ = (A + t) * (A + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (A + t) * Q := Nat.mul_le_mul_left _ h
    calc
      (A + (t + 1)) * A ^ (t + 1) = ((A + (t + 1)) * A) * A ^ t := by
        rw [Nat.pow_succ]
        ac_rfl
      _ ≤ ((A + t) * Q) * A ^ t := Nat.mul_le_mul_right _ hcoef
      _ = ((A + t) * A ^ t) * Q := by ac_rfl
      _ ≤ (A * Q ^ t) * Q := Nat.mul_le_mul_right _ ih
      _ = A * Q ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem code_count_lt_input_count {Q R F : Nat} (fill : Fin R) (more : 4 * R < Q) :
    ∃ t, 4 ^ t * R ^ t * F < Q ^ t := by
  let A := 4 * R
  let t := A * F
  have hA : 0 < A := by
    have hR := fill.isLt
    omega
  have hstrict : A * F < A + t := by omega
  have hp : A * F * A ^ t < (A + t) * A ^ t :=
    Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos hA)
  have hcount : A * (A ^ t * F) < A * Q ^ t := by
    calc
      A * (A ^ t * F) = A * F * A ^ t := by ac_rfl
      _ < (A + t) * A ^ t := hp
      _ ≤ A * Q ^ t := geometric_growth_lower A Q t more
  refine ⟨t, ?_⟩
  have h := Nat.lt_of_mul_lt_mul_left hcount
  dsimp only [A] at h
  rw [Nat.mul_pow] at h
  exact h

private theorem exists_success_of_injective_logs {Q R F : Nat} (fill : Fin R) (more : 4 * R < Q)
    (failed : (t : Nat) → Input Q t → Prop)
    (record : (t : Nat) → (input : Input Q t) → failed t input → ErasureLog t R × Fin F)
    (injective : ∀ t a b (ha : failed t a) (hb : failed t b), record t a ha = record t b hb → a = b) :
    ∃ t, ∃ input : Input Q t, ¬failed t input := by
  classical
  obtain ⟨t, hcount⟩ := code_count_lt_input_count (F := F) fill more
  by_cases h : ∃ input : Input Q t, ¬failed t input
  · obtain ⟨input, success⟩ := h
    exact ⟨t, input, success⟩
  · have allFailed : ∀ input, failed t input := by
      intro input
      by_cases hf : failed t input
      · exact hf
      · exact False.elim (h ⟨input, hf⟩)
    have hrecord : Function.Injective (fun input => record t input (allFailed input)) := fun a b =>
      injective t a b (allFailed a) (allFailed b)
    exact False.elim (Nat.not_le_of_gt hcount (input_count_le_of_recoverable fill _ hrecord))

/-- An always-failing procedure cannot have reversible logs when each unit of erasure has
    radix `R` and each step has `Q > 4R` possible inputs. The replay premise says that the
    record and final state determine every input of a failing run. -/
theorem exists_success_of_reversible_logs {Q R F : Nat} (fill : Fin R) (more : 4 * R < Q)
    (failed : (t : Nat) → Input Q t → Prop)
    (record : (t : Nat) → (input : Input Q t) → failed t input → ErasureLog t R × Fin F)
    (recover : (t : Nat) → ErasureLog t R × Fin F → Input Q t)
    (replay : ∀ t input (h : failed t input), recover t (record t input h) = input) :
    ∃ t, ∃ input : Input Q t, ¬failed t input := by
  apply exists_success_of_injective_logs fill more failed record
  intro t a b ha hb heq
  simpa only [replay] using congrArg (recover t) heq

/-- Finite entropy-compression criterion stated directly with step records. With erasure
    count `j`, the step's record takes one of at most `R^j` values. -/
theorem exists_success_of_numbered_logs {Q R F : Nat} (hR : 0 < R) (more : 4 * R < Q)
    (failed : (t : Nat) → Input Q t → Prop)
    (record : (t : Nat) → (input : Input Q t) → failed t input → NumberedLog t R × Fin F)
    (injective : ∀ t a b (ha : failed t a) (hb : failed t b), record t a ha = record t b hb → a = b) :
    ∃ t, ∃ input : Input Q t, ¬failed t input := by
  let encode (t : Nat) (input : Input Q t) (h : failed t input) : ErasureLog t R × Fin F :=
    ((record t input h).1.toErasureLog hR, (record t input h).2)
  apply exists_success_of_injective_logs ⟨0, hR⟩ more failed encode
  intro t a b ha hb heq
  apply injective t a b ha hb
  apply Prod.ext
  · exact NumberedLog.toErasureLog_injective hR (congrArg Prod.fst heq)
  · exact congrArg (fun x : ErasureLog t R × Fin F => x.2) heq

/-- The number of ways to choose `k` positions from `n`, by Pascal's recurrence. -/
def chooseCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseCount n k + chooseCount n (k + 1)

private def chooseSublists {α : Type u} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: xs, k + 1 => (chooseSublists xs k).map (List.cons a) ++ chooseSublists xs (k + 1)

private theorem chooseSublists_length {α : Type u} (xs : List α) (k : Nat) :
    (chooseSublists xs k).length = chooseCount xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih => cases k <;> simp [chooseSublists, chooseCount, ih]

private theorem mem_chooseSublists_of_sublist {α : Type u} {xs ys : List α} (h : List.Sublist ys xs) :
    ys ∈ chooseSublists xs ys.length := by
  induction h with
  | slnil => simp [chooseSublists]
  | @cons ys xs a _ ih =>
    cases ys with
    | nil => simp [chooseSublists]
    | cons y ys =>
      exact List.mem_append_right _ ih
  | @cons_cons ys xs a _ ih =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨ys, ih, rfl⟩

/-- Encoding the other contributors in the fixed order gives at most `chooseCount M (j-1)`
    possibilities when there are `M` candidate marks and `j-1` other contributors. -/
theorem ordered_mark_sets_count {α : Type u} (candidate : List α) (count : Nat) :
    ∃ records : List (List α), records.length = chooseCount candidate.length count ∧
      ∀ marks, List.Sublist marks candidate → marks.length = count → marks ∈ records := by
  refine ⟨chooseSublists candidate count, chooseSublists_length _ _, ?_⟩
  intro ys hsub hcount
  rw [← hcount]
  exact mem_chooseSublists_of_sublist hsub

/-- The possible marks in a dyadic interval with upper endpoint `u` number at most
    `2B/u` when their total weight is bounded by `B`, expressed without division. -/
theorem dyadic_mark_count_le {α : Type u} (marks : List α) (weight : α → Nat) (u B : Nat)
    (hlower : ∀ mark ∈ marks, u ≤ 2 * weight mark) (hbudget : (marks.map weight).sum ≤ B) :
    marks.length * u ≤ 2 * B := by
  have h : marks.length * u ≤ 2 * (marks.map weight).sum := by
    induction marks with
    | nil => simp
    | cons a xs ih =>
      have ha := hlower a List.mem_cons_self
      have ht := ih (fun x hx => hlower x (List.mem_cons_of_mem _ hx))
        (by simpa using Nat.le_trans (Nat.le_add_left (xs.map weight).sum (weight a)) hbudget)
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hbudget)

end WeakTotalColoring.EntropyCompression
