import WeakTotalColoring.ConflictCleanup
import WeakTotalColoring.Conditioning
import WeakTotalColoring.Options

namespace WeakTotalColoring
namespace CleanupSampling

open FiniteProbability

universe u

variable {S : Type u} {n : Nat}

/-- Enumerate each pair by its order in the underlying list. -/
def pairs {A : Type _} : List A → List (A × A)
  | [] => []
  | a :: as => as.map (fun b => (a,b)) ++ pairs as

private theorem pairs_mem {A : Type _} {xs : List A} {p : A × A} (h : p ∈ pairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ha⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private theorem pairs_unequal {A : Type _} {xs : List A} (nd : xs.Nodup)
    {p : A × A} (h : p ∈ pairs xs) : p.1 ≠ p.2 := by
  induction xs with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      intro he
      change x = a at he
      exact hnd.1 (he.symm ▸ ha)
    · exact ih hnd.2 h

private theorem pairs_cover {A : Type _} {xs : List A} {a b : A}
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    (a,b) ∈ pairs xs ∨ (b,a) ∈ pairs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with hax | haTail
    · subst x
      rcases List.mem_cons.mp hb with hba | hbTail
      · exact False.elim (ne hba.symm)
      · exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨b,hbTail,rfl⟩))
    · rcases List.mem_cons.mp hb with hbx | hbTail
      · subst x
        exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨a,haTail,rfl⟩))
      · rcases ih haTail hbTail with h | h
        · exact .inl (List.mem_append_right _ h)
        · exact .inr (List.mem_append_right _ h)

/-- The number of unordered pairs is n(n-1)/2, expressed without division. -/
theorem twice_pairs_length {A : Type _} (xs : List A) :
    2 * (pairs xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons]
    have balance : (xs.length+1) * (xs.length+1-1) =
        2 * xs.length + xs.length * (xs.length-1) := by
      cases h : xs.length with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; grind
    omega

private theorem length_filterMap_mono {A : Type _} (xs : List A) (f : A → Rat) (B : Rat)
    (h : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ (xs.length : Rat) * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change f a + (xs.map f).sum ≤ ((xs.length+1 : Nat) : Rat) * B
    simp only [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
    have h₁ := (Rat.add_le_add_right (c := (xs.map f).sum)).mpr ha
    have h₂ := (Rat.add_le_add_left (c := B)).mpr hs
    have h₁₂ := Rat.le_trans h₁ h₂
    rw [Rat.add_comm B] at h₁₂
    exact h₁₂

/-- A common Bernoulli rate for the independently sampled host items. -/
def law (n : Nat) (p : Rat) (nonneg : 0 ≤ p) (leOne : p ≤ 1) :
    FiniteProbability (Fin n → Bool) :=
  independentTrials (fun _ => bernoulli p nonneg leOne)

private theorem pair_true_mass {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    {a b : Fin n} (ne : a ≠ b) :
    (law n p nonneg leOne).mass (fun bits => bits a && bits b) = p * p := by
  exact (mass_two_coordinates (fun _ : Fin n => bernoulli p nonneg leOne) ne id id).trans
    (by rw [mass_bernoulli_true])

/-- The event that some unordered pair of the listed items was sampled. -/
def pairedSample (items : List (Fin n)) (bits : Fin n → Bool) : Bool :=
  (pairs items).any (fun pair => bits pair.1 && bits pair.2)

/-- The exact union bound by the number of unordered witnessing pairs. -/
theorem pairedSample_mass_le {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (items : List (Fin n)) (distinct : items.Nodup) :
    (law n p nonneg leOne).mass (pairedSample items) ≤
      ((pairs items).length : Rat) * (p * p) := by
  let P := law n p nonneg leOne
  let tests := (pairs items).map (fun pair (bits : Fin n → Bool) => bits pair.1 && bits pair.2)
  have hSum := P.mass_any_le tests
  simp only [tests, List.any_map] at hSum
  have hu : P.mass (pairedSample items) ≤ (tests.map P.mass).sum := hSum
  apply Rat.le_trans hu
  unfold tests
  rw [List.map_map]
  apply length_filterMap_mono
  intro a ha
  change (law n p nonneg leOne).mass (fun bits => bits a.1 && bits a.2) ≤ p * p
  rw [pair_true_mass nonneg leOne (pairs_unequal distinct ha)]
  exact Rat.le_refl

variable (H : MultiHypergraph S (Fin n))

def otherItems (root : Fin n) (s t : S) : List (Fin n) :=
  H.items.filter (fun j => decide (j ≠ root) && (H.contains j s && H.contains j t))

theorem otherItems_subset_length (root : Fin n) (s t : S) :
    (otherItems H root s t).length ≤ H.codegree s t := by
  apply (List.filter_sublist.nodup H.items_nodup).length_le_of_subset
  intro j hj
  obtain ⟨hm, hs⟩ := List.mem_filter.mp hj
  obtain ⟨hS,hT⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm,hS⟩,hT⟩

private theorem otherItems_disjoint_root (root : Fin n) (s t : S) :
    root ∉ otherItems H root s t := by
  intro h
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1) rfl

/-- If rule (6) can mark a root through the said slots, at least two
distinct other items in that slot-pair row are sampled. -/
theorem slotCodegree_implies_witness (root : Fin n) (s t : S) (bits : Fin n → Bool)
    (large : 2 < ConflictCleanup.slotCodegree (H := H) bits s t) :
    pairedSample (otherItems H root s t) bits = true := by
  let sampled := H.items.filter (fun i => bits i && (H.contains i s && H.contains i t))
  let others := (otherItems H root s t).filter bits
  have hSub : sampled ⊆ root :: others := by
    intro j h
    have hm := List.mem_filter.mp h
    have hb := Bool.and_eq_true_iff.mp hm.2
    by_cases he : j = root
    · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨hm.1,Bool.and_eq_true_iff.mpr ⟨decide_eq_true he,hb.2⟩⟩,hb.1⟩))
  have hnd : sampled.Nodup := List.filter_sublist.nodup H.items_nodup
  have hle := hnd.length_le_of_subset hSub
  have hl : 2 < sampled.length := large
  have more : 1 < others.length := by simp only [List.length_cons] at hle; omega
  cases hg : others with
  | nil => simp [hg] at more
  | cons a tail =>
    cases tail with
    | nil => simp [hg] at more
    | cons b tail =>
      have ha : a ∈ others := by simp [hg]
      have hb : b ∈ others := by simp [hg]
      have hond : others.Nodup := List.filter_sublist.nodup
        (List.filter_sublist.nodup H.items_nodup)
      have diff : a ≠ b := by
        rw [hg, List.nodup_cons] at hond
        exact fun he => hond.1 (he.symm ▸ List.mem_cons_self)
      obtain ⟨ha, haBit⟩ := List.mem_filter.mp ha
      obtain ⟨hb, hbBit⟩ := List.mem_filter.mp hb
      apply List.any_eq_true.mpr
      rcases pairs_cover ha hb diff with h | h
      · exact ⟨(a,b),h,Bool.and_eq_true_iff.mpr ⟨haBit,hbBit⟩⟩
      · exact ⟨(b,a),h,Bool.and_eq_true_iff.mpr ⟨hbBit,haBit⟩⟩

/-- The joint witness event ignores the root's own sampling bit. -/
theorem pairedSample_depends {items : List (Fin n)} {root : Fin n} (away : root ∉ items) :
    DependsOn (pairedSample items) (fun i => i ≠ root) := by
  intro a b eqs
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro htrue
    obtain ⟨p,hp,hpBool⟩ := List.any_eq_true.mp htrue
    have hm := pairs_mem hp
    have h₁ : p.1 ≠ root := fun he => away (he ▸ hm.1)
    have h₂ : p.2 ≠ root := fun he => away (he ▸ hm.2)
    apply List.any_eq_true.mpr
    exact ⟨p,hp,by rw [←eqs p.1 h₁, ←eqs p.2 h₂]; exact hpBool⟩
  · intro htrue
    obtain ⟨p,hp,hpBool⟩ := List.any_eq_true.mp htrue
    have hm := pairs_mem hp
    have h₁ : p.1 ≠ root := fun he => away (he ▸ hm.1)
    have h₂ : p.2 ≠ root := fun he => away (he ▸ hm.2)
    apply List.any_eq_true.mpr
    exact ⟨p,hp,by rw [eqs p.1 h₁, eqs p.2 h₂]; exact hpBool⟩


theorem root_sample_mass {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1) (root : Fin n) :
    (law n p nonneg leOne).mass (fun bits => bits root) = p :=
  (mass_coordinate (fun _ : Fin n => bernoulli p nonneg leOne) root id).trans
    (mass_bernoulli_true _ _ _)

theorem root_sample_pos {p : Rat} (positive : 0 < p) (leOne : p ≤ 1) (root : Fin n) :
    0 < (law n p (Rat.le_of_lt positive) leOne).mass (fun bits => bits root) :=
  (root_sample_mass (Rat.le_of_lt positive) leOne root).symm ▸ positive

theorem mass_condition_root_of_depends {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) (event : (Fin n → Bool) → Bool)
    (independent : DependsOn event (fun i => i ≠ root)) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass event =
      (law n p (Rat.le_of_lt positive) leOne).mass event := by
  let P := law n p (Rat.le_of_lt positive) leOne
  have hfactor : P.mass (fun bits => bits root && event bits) =
      P.mass (fun bits => bits root) * P.mass event :=
    mass_and_of_disjoint_coordinates (fun _ : Fin n => bernoulli p (Rat.le_of_lt positive) leOne)
      (fun bits => bits root) event (fun i => i = root) (fun i => i ≠ root)
      (fun _ _ h => h root rfl) independent (fun _ eq ne => ne eq)
  rw [mass_condition, hfactor, Rat.mul_comm (P.mass (fun bits => bits root)),
    Rat.mul_div_cancel (Rat.ne_of_gt (root_sample_pos positive leOne root))]

/-- The exact unordered-pair union bound through a specified slot pair,
conditional on the root item being sampled. -/
theorem conditional_pairWitness_bound {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) (s t : S) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (pairedSample (otherItems H root s t)) ≤
      ((pairs (otherItems H root s t)).length : Rat) * (p * p) := by
  rw [mass_condition_root_of_depends positive leOne root _ (pairedSample_depends
    (otherItems_disjoint_root H root s t))]
  exact pairedSample_mass_le (Rat.le_of_lt positive) leOne _
    (List.filter_sublist.nodup H.items_nodup)

private theorem pairCount_le_square {A : Type _} {items : List A} {B : Nat}
    (bound : items.length ≤ B) : ((pairs items).length : Rat) ≤ ((B : Rat) * (B : Rat)) / 2 := by
  have hN : 2 * (pairs items).length ≤ B * B := by
    rw [twice_pairs_length]
    exact Nat.mul_le_mul bound (Nat.le_trans (Nat.sub_le _ _) bound)
  have hR := Rat.natCast_le_natCast.mpr hN
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at hR
  apply Rat.not_lt.mp
  intro tooLarge
  have hToo := (Rat.div_lt_iff (by decide : (0 : Rat) < 2)).mp tooLarge
  rw [Rat.mul_comm _ 2] at hToo
  exact Rat.not_lt.mpr hR hToo

/-- A pair contained in at most B old items contributes at most
(Bp)^2 / 2 to the deletion probability. -/
theorem pairWitness_bound_of_codegree {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (root : Fin n) (s t : S) {B : Nat} (bound : H.codegree s t ≤ B) :
    (law n p nonneg leOne).mass (pairedSample (otherItems H root s t)) ≤
      ((B : Rat) * p) * ((B : Rat) * p) / 2 := by
  have hPair := pairedSample_mass_le nonneg leOne (otherItems H root s t)
    (List.filter_sublist.nodup H.items_nodup)
  have hCount := pairCount_le_square (Nat.le_trans (otherItems_subset_length H root s t) bound)
  calc
    _ ≤ ((pairs (otherItems H root s t)).length : Rat) * (p * p) := hPair
    _ ≤ (((B : Rat) * (B : Rat)) / 2) * (p * p) :=
      Rat.mul_le_mul_of_nonneg_right hCount (Rat.mul_nonneg nonneg nonneg)
    _ = _ := by grind [Rat.div_def]

/-- The root's possible slot pairs, listed once each. -/
def rootSlotPairs (root : Fin n) : List (S × S) :=
  pairs (H.slots.filter (H.contains root))

theorem rootSlotPairs_length {k : Nat} (uniform : H.IsUniform k) (root : Fin n) :
    (rootSlotPairs H root).length = k * (k - 1) / 2 := by
  have h := twice_pairs_length (H.slots.filter (H.contains root))
  rw [uniform root] at h
  have hdiv := congrArg (fun x : Nat => x / 2) h
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hdiv
  exact hdiv

/-- Some slot pair of the root has two sampled other items. -/
def rootWitness (root : Fin n) (bits : Fin n → Bool) : Bool :=
  (rootSlotPairs H root).any (fun q => pairedSample (otherItems H root q.1 q.2) bits)

theorem rootWitness_depends (root : Fin n) :
    DependsOn (rootWitness H root) (fun i => i ≠ root) := by
  intro a b he
  unfold rootWitness
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,(pairedSample_depends (otherItems_disjoint_root H root q.1 q.2) a b he) ▸ h⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,(pairedSample_depends (otherItems_disjoint_root H root q.1 q.2) a b he).symm ▸ h⟩

/-- Rule (6) marks a sampled item if at least three sampled items
contain one of its slot pairs. -/
noncomputable def ruleSix (root : Fin n) (bits : Fin n → Bool) : Bool :=
  open Classical in bits root && decide (∃ s t : S, s ≠ t ∧
    H.contains root s = true ∧ H.contains root t = true ∧
    2 < ConflictCleanup.slotCodegree (H := H) bits s t)

private theorem slotCodegree_comm (bits : Fin n → Bool) (s t : S) :
    ConflictCleanup.slotCodegree (H := H) bits s t =
      ConflictCleanup.slotCodegree (H := H) bits t s := by
  change (H.items.filter (fun i => bits i && (H.contains i s && H.contains i t))).length =
    (H.items.filter (fun i => bits i && (H.contains i t && H.contains i s))).length
  simp [Bool.and_comm]

theorem ruleSix_imp_rootWitness (root : Fin n) (bits : Fin n → Bool)
    (marked : ruleSix H root bits = true) : rootWitness H root bits = true := by
  classical
  have hp := (Bool.and_eq_true_iff.mp marked).2
  obtain ⟨s,t,hne,hs,ht,hLarge⟩ := of_decide_eq_true hp
  have hS : s ∈ H.slots.filter (H.contains root) := List.mem_filter.mpr ⟨H.mem_slots s,hs⟩
  have hT : t ∈ H.slots.filter (H.contains root) := List.mem_filter.mpr ⟨H.mem_slots t,ht⟩
  apply List.any_eq_true.mpr
  rcases pairs_cover hS hT hne with h | h
  · exact ⟨(s,t),h,slotCodegree_implies_witness H root s t bits hLarge⟩
  · rw [slotCodegree_comm H bits s t] at hLarge
    exact ⟨(t,s),h,slotCodegree_implies_witness H root t s bits hLarge⟩

/-- The rule-(6) conditional bound, summed over all unordered slot
pairs of a root. This is the manuscript's binom(k,2)·(Bp)^2/2 bound. -/
theorem conditional_ruleSix_mass_le {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) (B : Nat)
    (bound : ∀ s t, s ≠ t → H.codegree s t ≤ B) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (ruleSix H root) ≤
      ((rootSlotPairs H root).length : Rat) * (((B : Rat) * p) * ((B : Rat) * p) / 2) := by
  let P := law n p (Rat.le_of_lt positive) leOne
  let Q := P.condition (fun bits => bits root) (root_sample_pos positive leOne root)
  have hmono : Q.mass (ruleSix H root) ≤ Q.mass (rootWitness H root) :=
    Q.mass_mono (ruleSix_imp_rootWitness H root)
  apply Rat.le_trans hmono
  rw [show Q.mass (rootWitness H root) = P.mass (rootWitness H root) from
    mass_condition_root_of_depends positive leOne root _ (rootWitness_depends H root)]
  let tests := (rootSlotPairs H root).map (fun q => pairedSample (otherItems H root q.1 q.2))
  have hSum := P.mass_any_le tests
  simp only [tests, List.any_map] at hSum
  have hu : P.mass (rootWitness H root) ≤ (tests.map P.mass).sum := hSum
  apply Rat.le_trans hu
  unfold tests
  rw [List.map_map]
  apply length_filterMap_mono
  intro q hq
  change P.mass (pairedSample (otherItems H root q.1 q.2)) ≤ _
  have hne := pairs_unequal (List.filter_sublist.nodup H.slots_nodup) hq
  exact pairWitness_bound_of_codegree H (Rat.le_of_lt positive) leOne root q.1 q.2 (bound _ _ hne)

theorem conditional_ruleSix_uniform_mass_le {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) {k B : Nat} (uniform : H.IsUniform k)
    (bound : ∀ s t, s ≠ t → H.codegree s t ≤ B) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (ruleSix H root) ≤
      ((k * (k - 1) / 2 : Nat) : Rat) * (((B : Rat) * p) * ((B : Rat) * p) / 2) := by
  have h := conditional_ruleSix_mass_le H positive leOne root B bound
  rw [rootSlotPairs_length H uniform root] at h
  exact h


/-- The single-item version of the finite union bound. -/
theorem someSample_mass_le {p : Rat} (nonneg : 0 ≤ p) (leOne : p ≤ 1)
    (items : List (Fin n)) :
    (law n p nonneg leOne).mass (fun bits => items.any bits) ≤ (items.length : Rat) * p := by
  let P := law n p nonneg leOne
  let tests := items.map (fun i (bits : Fin n → Bool) => bits i)
  have hSum := P.mass_any_le tests
  simp only [tests, List.any_map] at hSum
  have hu : P.mass (fun bits => items.any bits) ≤ (tests.map P.mass).sum := hSum
  apply Rat.le_trans hu
  unfold tests
  rw [List.map_map]
  apply length_filterMap_mono
  intro i _
  change (law n p nonneg leOne).mass (fun bits => bits i) ≤ p
  rw [root_sample_mass]
  exact Rat.le_refl

private theorem someSample_depends {items : List (Fin n)} {root : Fin n} (away : root ∉ items) :
    DependsOn (fun bits => items.any bits) (fun i => i ≠ root) := by
  intro a b he
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  have hn : ∀ j ∈ items, j ≠ root := fun j hj eq => away (eq ▸ hj)
  constructor
  · rintro ⟨j,hj,ha⟩
    exact ⟨j,hj,(he j (hn j hj)) ▸ ha⟩
  · rintro ⟨j,hj,hb⟩
    exact ⟨j,hj,(he j (hn j hj)).symm ▸ hb⟩

variable {H} (d : ConflictCleanup H)

/-- Items whose being sampled triggers the heavy-partner clause of rule (3). -/
noncomputable def heavyPartners (root : Fin n) : List (Fin n) :=
  open Classical in H.items.filter (fun j => decide (d.HeavyPartners root j))

/-- Other items heavy for the indicated slot of a root. -/
noncomputable def heavyAtSlot (root : Fin n) (s : S) : List (Fin n) :=
  open Classical in H.items.filter (fun j => decide (j ≠ root ∧ d.HeavyFor j s))

/-- A union-bound list of the heavy items and heavy partners of the root.
An item can occur repeatedly through different slots, which is harmless. -/
noncomputable def ruleThreeWitnesses (root : Fin n) : List (Fin n) :=
  heavyPartners d root ++
    (H.slots.filter (H.contains root)).flatMap (heavyAtSlot d root)

private theorem ruleThreeWitnesses_root_absent (root : Fin n) :
    root ∉ ruleThreeWitnesses d root := by
  classical
  intro h
  rcases List.mem_append.mp h with h | h
  · have he : d.HeavyPartners root root := of_decide_eq_true (List.mem_filter.mp h).2
    exact he.1 rfl
  · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h
    have he : root ≠ root ∧ d.HeavyFor root s := of_decide_eq_true (List.mem_filter.mp hs).2
    exact he.1 rfl

/-- Rule (3) marks a sampled root if any of its heavy witnesses is sampled. -/
noncomputable def ruleThree (root : Fin n) (bits : Fin n → Bool) : Bool :=
  bits root && (ruleThreeWitnesses d root).any bits

/-- A rule-(3) event produces an actual marking in the sampled host. -/
theorem ruleThree_marks (root : Fin n) (marked : ruleThree d root d.sampled = true) :
    d.Marked root := by
  classical
  obtain ⟨j,hj,hsample⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp marked).2
  rcases List.mem_append.mp hj with hp | hh
  · have h := of_decide_eq_true (List.mem_filter.mp hp).2
    exact .partners hsample h
  · obtain ⟨s,hSlot,hHeavy⟩ := List.mem_flatMap.mp hh
    have h : j ≠ root ∧ d.HeavyFor j s := of_decide_eq_true (List.mem_filter.mp hHeavy).2
    exact .heavyOther h.1 hsample (List.mem_filter.mp hSlot).2 h.2

private theorem flatMap_length_le {A : Type _} {B : Type _} (rows : List A) (f : A → List B)
    (cap : Nat) (bounded : ∀ a ∈ rows, (f a).length ≤ cap) :
    (rows.flatMap f).length ≤ rows.length * cap := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    have ha := bounded a List.mem_cons_self
    have hs := ih (fun a h => bounded a (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Rule (3)'s O(p) conditional bound, with explicit heavy-partner
and per-slot heavy-item counts. -/
theorem conditional_ruleThree_mass_le {p : Rat} (positive : 0 < p) (leOne : p ≤ 1)
    (root : Fin n) {k partnerCap heavyCap : Nat}
    (uniform : H.IsUniform k) (partnerBound : (heavyPartners d root).length ≤ partnerCap)
    (heavyBound : ∀ s, H.contains root s = true → (heavyAtSlot d root s).length ≤ heavyCap) :
    ((law n p (Rat.le_of_lt positive) leOne).condition (fun bits => bits root)
      (root_sample_pos positive leOne root)).mass (ruleThree d root) ≤
      ((partnerCap + k * heavyCap : Nat) : Rat) * p := by
  let P := law n p (Rat.le_of_lt positive) leOne
  let Q := P.condition (fun bits => bits root) (root_sample_pos positive leOne root)
  let witnesses := ruleThreeWitnesses d root
  let event : (Fin n → Bool) → Bool := fun bits => witnesses.any bits
  have hmono : Q.mass (ruleThree d root) ≤ Q.mass event :=
    Q.mass_mono (fun _ h => (Bool.and_eq_true_iff.mp h).2)
  have hcond : Q.mass event = P.mass event :=
    mass_condition_root_of_depends positive leOne root event
      (someSample_depends (ruleThreeWitnesses_root_absent d root))
  have hlen : witnesses.length ≤ partnerCap + k * heavyCap := by
    change (ruleThreeWitnesses d root).length ≤ _
    rw [ruleThreeWitnesses, List.length_append]
    apply Nat.add_le_add partnerBound
    have h := flatMap_length_le (H.slots.filter (H.contains root)) (heavyAtSlot d root)
      heavyCap (fun s hs => heavyBound s (List.mem_filter.mp hs).2)
    rw [uniform root] at h
    exact h
  calc
    _ ≤ Q.mass event := hmono
    _ = P.mass event := hcond
    _ ≤ (witnesses.length : Rat) * p := someSample_mass_le (Rat.le_of_lt positive) leOne witnesses
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hlen) (Rat.le_of_lt positive)

end CleanupSampling
end WeakTotalColoring
