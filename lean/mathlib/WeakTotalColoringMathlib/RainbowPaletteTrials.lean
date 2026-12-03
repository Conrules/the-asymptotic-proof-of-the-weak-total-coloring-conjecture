import WeakTotalColoringMathlib.RainbowCutTails

namespace WeakTotalColoring.Rainbow.PaletteSampling

open FiniteProbability CutSampling

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w} {A : Type a} {n : Nat}

/-- Keeping a single palette class preserves the original head at
every retained cell. -/
def filterHeads (M : Matrix Row Color Head) (keep : Head → Bool) : Matrix Row Color Head :=
  fun r c => (M r c).filter keep

theorem filterHeads_cell (M : Matrix Row Color Head) (keep : Head → Bool) (r : Row) (c : Color) (h : Head) :
    (filterHeads M keep).Cell r c h ↔ M.Cell r c h ∧ keep h = true := by
  unfold filterHeads Matrix.Cell
  cases hm : M r c with
  | none => simp [hm]
  | some x =>
    by_cases eq : x = h
    · subst h
      cases hx : keep x <;> simp [Option.filter, hm, hx]
    · cases hx : keep x <;> simp [Option.filter, hm, hx, eq]

theorem filterHeads_restricts (M : Matrix Row Color Head) (keep : Head → Bool) :
    (filterHeads M keep).Restricts M := fun r c h selected => ((filterHeads_cell M keep r c h).mp selected).1

def trialLaw (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (n : Nat) : FiniteProbability (Fin n → Bool) :=
  independentTrials (fun _ => bernoulli p nonneg leOne)

def sideProbability (p : Rat) (b : Bool) : Rat := if b then p else 1 - p

theorem sideProbability_nonneg (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b : Bool) :
    0 ≤ sideProbability p b := by cases b <;> simp [sideProbability, nonneg, sub_nonneg.mpr leOne]

theorem sideProbability_le_one (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b : Bool) :
    sideProbability p b ≤ 1 := by cases b <;> simp [sideProbability, leOne, nonneg]

private theorem marginal_mass (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b : Bool) :
    (bernoulli p nonneg leOne).mass (fun bit => decide (bit = b)) = sideProbability p b := by
  rw [mass, expectation_bernoulli]
  cases b <;> simp [sideProbability]

private theorem mass_one_color (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b : Bool) (j : Fin n) :
    (trialLaw p nonneg leOne n).mass (fun bits => decide (bits j = b)) = sideProbability p b := by
  exact (mass_coordinate (domain := fun _ => Bool) (fun _ => bernoulli p nonneg leOne) j
    (fun bit => decide (bit = b))).trans (marginal_mass p nonneg leOne b)

private theorem mass_two_colors (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (b : Bool)
    {j k : Fin n} (distinct : j ≠ k) :
    (trialLaw p nonneg leOne n).mass (fun bits => decide (bits j = b) && decide (bits k = b)) =
      sideProbability p b ^ 2 := by
  rw [trialLaw, mass_two_coordinates (domain := fun _ => Bool)
    (fun _ => bernoulli p nonneg leOne) distinct (fun bit => decide (bit = b)) (fun bit => decide (bit = b)),
    marginal_mass, pow_two]

abbrev OneToOneSome (reads : A → Option Head) : Prop :=
  ∀ a b h, reads a = some h → reads b = some h → a = b

private def headRead (index : Head ↪ Fin n) (reads : A → Option Head) (injects : OneToOneSome reads) :
    ReadRole A n where
  coordinate a := (reads a).map index
  injective := by
    intro a b j ha hb
    cases ca : reads a with
    | none => simp [ca] at ha
    | some x =>
      cases cb : reads b with
      | none => simp [cb] at hb
      | some y =>
        have ha' : index x = j := by simpa [ca] using ha
        have hb' : index y = j := by simpa [cb] using hb
        obtain rfl := index.injective (ha'.trans hb'.symm)
        exact injects a b x ca cb

private def chosen (index : Head ↪ Fin n) (b : Bool) (reads : Option Head) (bits : Fin n → Bool) : Bool :=
  reads.any (fun h => decide (bits (index h) = b))

private theorem chosen_congr (index : Head ↪ Fin n) (b : Bool) (reads : Option Head) (x y : Fin n → Bool)
    (agree : ∀ i, reads.map index = some i → x i = y i) :
    chosen index b reads x = chosen index b reads y := by
  cases reads with
  | none => rfl
  | some h =>
    have eq := agree (index h) rfl
    simp [chosen, eq]

def degreeTest (index : Head ↪ Fin n) (b : Bool) (xs : List A) (nd : xs.Nodup) (reads : A → Option Head)
    (injects : OneToOneSome reads) : CountTest A n where
  terms := xs
  nodup := nd
  hit a := chosen index b (reads a)
  first := headRead index reads injects
  second := ReadRole.empty
  third := ReadRole.empty
  term_eq a x y agree _ _ := chosen_congr index b (reads a) x y agree

def codegreeTest (index : Head ↪ Fin n) (b : Bool) (xs : List A) (nd : xs.Nodup)
    (first second : A → Option Head) (injF : OneToOneSome first) (injS : OneToOneSome second) :
    CountTest A n where
  terms := xs
  nodup := nd
  hit a bits := chosen index b (first a) bits && chosen index b (second a) bits
  first := headRead index first injF
  second := headRead index second injS
  third := ReadRole.empty
  term_eq a x y agreeF agreeS _ := by
    rw [chosen_congr index b (first a) x y agreeF, chosen_congr index b (second a) x y agreeS]

private theorem expectation_exact {Ω : Type a} {S : Type u} (P : FiniteProbability Ω) (xs : List S)
    (present : S → Bool) (hit : S → Ω → Bool) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (absent : ∀ x ∈ xs, present x = false → ∀ bits, hit x bits = false)
    (massEq : ∀ x ∈ xs, present x = true → (P.mass (hit x) : ℝ) = q) :
    P.toReal.expectation (fun bits => (xs.countP (fun a => hit a bits) : ℝ)) = q * (xs.countP present : ℝ) := by
  have h := expectation_countP_window P xs present (fun _ => false) hit q lo hi absent (fun x hx hp _ => massEq x hx hp)
  simpa only [List.countP_false, Function.const_apply, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] using h

theorem expectation_degreeTest (index : Head ↪ Fin n) (b : Bool) (xs : List A) (nd : xs.Nodup)
    (reads : A → Option Head) (injects : OneToOneSome reads) (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    (trialLaw p nonneg leOne n).toReal.expectation
      (fun bits => ((degreeTest index b xs nd reads injects).evaluate bits : ℝ)) =
      (sideProbability p b : ℝ) * (xs.countP (fun a => (reads a).isSome) : ℝ) := by
  apply expectation_exact _ _ _ _ _
    (by exact_mod_cast sideProbability_nonneg p nonneg leOne b)
    (by exact_mod_cast sideProbability_le_one p nonneg leOne b)
  · intro a _ absent bits
    cases h : reads a <;> simp_all [degreeTest, chosen]
  · intro a _ present
    cases h : reads a with
    | none => simp [h] at present
    | some head =>
      change ((trialLaw p nonneg leOne n).mass (chosen index b (reads a)) : ℝ) = _
      rw [h, show chosen index b (some head) = (fun bits => decide (bits (index head) = b)) from rfl, mass_one_color]

theorem expectation_codegreeTest (index : Head ↪ Fin n) (b : Bool) (xs : List A) (nd : xs.Nodup)
    (first second : A → Option Head) (injF : OneToOneSome first) (injS : OneToOneSome second)
    (distinct : ∀ a h k, first a = some h → second a = some k → h ≠ k)
    (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    (trialLaw p nonneg leOne n).toReal.expectation
      (fun bits => ((codegreeTest index b xs nd first second injF injS).evaluate bits : ℝ)) =
      (sideProbability p b : ℝ) ^ 2 * (xs.countP (fun a => (first a).isSome && (second a).isSome) : ℝ) := by
  have low : (0 : ℝ) ≤ (sideProbability p b : ℝ) := by exact_mod_cast sideProbability_nonneg p nonneg leOne b
  have high : (sideProbability p b : ℝ) ≤ 1 := by exact_mod_cast sideProbability_le_one p nonneg leOne b
  apply expectation_exact _ _ _ _ _ (sq_nonneg _) (by nlinarith only [low, high])
  · intro a _ absent bits
    cases h : first a <;> cases k : second a <;> simp_all [codegreeTest, chosen]
  · intro a _ present
    cases h : first a <;> cases k : second a <;> try simp [h, k] at present
    rename_i aHead bHead
    have diff : index aHead ≠ index bHead := fun eq => distinct a _ _ h k (index.injective eq)
    change ((trialLaw p nonneg leOne n).mass
      (fun bits => chosen index b (first a) bits && chosen index b (second a) bits) : ℝ) = _
    rw [h, k]
    simpa only [chosen, Option.any_some, Rat.cast_pow] using congrArg (fun x : Rat => (x : ℝ))
      (mass_two_colors p nonneg leOne b diff)

private theorem chosen_as_presence (index : Head ↪ Fin n) (b : Bool) (reads : Option Head) (bits : Fin n → Bool) :
    chosen index b reads bits = (reads.filter (fun h => decide (bits (index h) = b))).isSome := by
  cases reads with
  | none => rfl
  | some h =>
    by_cases yes : bits (index h) = b <;> simp [chosen, Option.filter, yes]

theorem degreeTest_evaluate (index : Head ↪ Fin n) (b : Bool) (xs : List A) (nd : xs.Nodup)
    (reads : A → Option Head) (injects : OneToOneSome reads) (bits : Fin n → Bool) :
    (degreeTest index b xs nd reads injects).evaluate bits =
      xs.countP (fun a => ((reads a).filter (fun h => decide (bits (index h) = b))).isSome) := by
  simp only [CountTest.evaluate, degreeTest, chosen_as_presence]

theorem codegreeTest_evaluate (index : Head ↪ Fin n) (b : Bool) (xs : List A) (nd : xs.Nodup)
    (first second : A → Option Head) (injF : OneToOneSome first) (injS : OneToOneSome second)
    (bits : Fin n → Bool) :
    (codegreeTest index b xs nd first second injF injS).evaluate bits =
      xs.countP (fun a => ((first a).filter (fun h => decide (bits (index h) = b))).isSome &&
        ((second a).filter (fun h => decide (bits (index h) = b))).isSome) := by
  simp only [CountTest.evaluate, codegreeTest, chosen_as_presence]

end WeakTotalColoring.Rainbow.PaletteSampling
