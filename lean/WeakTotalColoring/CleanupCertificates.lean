import WeakTotalColoring.ConflictCleanup
import WeakTotalColoring.NibbleLocality

namespace WeakTotalColoring.ConflictCleanup

universe u v

variable {S : Type u} {I : Type v} {H : MultiHypergraph S I}

theorem heavyPartners_symm (d : ConflictCleanup H) {i j : I}
    (h : d.HeavyPartners i j) : d.HeavyPartners j i := by
  refine ⟨Ne.symm h.1, ?_⟩
  simpa [Bool.and_comm] using h.2

/-- The graph used to localize the six marking rules, restricted to the
sampled endpoints. Its self-steps allow padding a walk to a fixed radius. -/
def sampledRelations (d : ConflictCleanup H) (bits : I → Bool) : Nibble.Relations I where
  intersects i j := i = j ∨ (bits i = true ∧ bits j = true ∧
    ((∃ s, H.contains i s = true ∧ H.contains j s = true) ∨
      d.HeavyPartners i j ∨
      (∃ s, (H.contains i s = true ∧ d.HeavyFor j s) ∨
        (H.contains j s = true ∧ d.HeavyFor i s))))
  conflicts i j := bits i = true ∧ bits j = true ∧ d.conflict.adjacent i j = true
  intersects_refl _ := .inl rfl
  intersects_symm h := by
    rcases h with eq | ⟨hi, hj, common | partners | heavy⟩
    · exact .inl eq.symm
    · obtain ⟨s, left, right⟩ := common
      exact .inr ⟨hj, hi, .inl ⟨s, right, left⟩⟩
    · exact .inr ⟨hj, hi, .inr (.inl (d.heavyPartners_symm partners))⟩
    · obtain ⟨s, hs⟩ := heavy
      exact .inr ⟨hj, hi, .inr (.inr ⟨s, hs.symm⟩)⟩
  conflicts_symm {i j} h := ⟨h.2.1, h.1, by simpa [d.conflict.symmetric j i] using h.2.2⟩

theorem sampled_neighbor_static (d : ConflictCleanup H) {bits : I → Bool} {i j : I}
    (near : (d.sampledRelations bits).Neighbor i j) :
    (d.sampledRelations (fun _ => true)).Neighbor i j := by
  rcases near with (eq | ⟨_, _, overlap⟩) | ⟨_, _, conflict⟩
  · exact .inl (.inl eq)
  · exact .inl (.inr ⟨rfl, rfl, overlap⟩)
  · exact .inr ⟨rfl, rfl, conflict⟩

theorem sampled_within_static (d : ConflictCleanup H) {bits : I → Bool} {r : Nat} {i j : I}
    (near : (d.sampledRelations bits).Within r i j) :
    (d.sampledRelations (fun _ => true)).Within r i j := by
  induction r generalizing i with
  | zero => exact near
  | succ r ih =>
    obtain ⟨middle, first, rest⟩ := near
    exact ⟨middle, d.sampled_neighbor_static first, ih rest⟩

def Marks (d : ConflictCleanup H) (bits : I → Bool) (i : I) : Prop :=
  bits i = true ∧ ({d with sampled := bits} : ConflictCleanup H).Marked i

def markingCertificateSize (d : ConflictCleanup H) : Nat :=
  max 4 (max (d.degreeLimit + 2) (max (d.conflictLimit + 2) (d.mixedLimit + 2)))

private theorem witness_of_count (d : ConflictCleanup H) (bits : I → Bool)
    (root : I) {P : I → Bool} {k : Nat} (rootSampled : bits root = true)
    (threshold : k < (H.items.filter fun j => bits j && P j).length)
    (near : ∀ j, bits j = true → P j = true → (d.sampledRelations bits).Neighbor root j) :
    ∃ cert : List I, cert.length = k + 2 ∧
      (∀ j ∈ cert, bits j = true ∧ (d.sampledRelations bits).Within 2 root j) ∧
      ∀ other : I → Bool, (∀ j ∈ cert, other j = true) →
        other root = true ∧ k < (H.items.filter fun j => other j && P j).length := by
  let good := H.items.filter fun j => bits j && P j
  let picked := good.take (k + 1)
  have plen : picked.length = k + 1 := List.length_take_of_le (Nat.succ_le_of_lt threshold)
  have pickedGood : picked ⊆ good := List.take_subset _ _
  refine ⟨root :: picked, by simp [plen], ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hp
    · exact ⟨rootSampled, (d.sampledRelations bits).within_self _ _⟩
    · obtain ⟨sample, property⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp (pickedGood hp)).2
      exact ⟨sample, (d.sampledRelations bits).within_two (near j sample property)
        ((d.sampledRelations bits).neighbor_refl j)⟩
  · intro other sample
    refine ⟨sample _ List.mem_cons_self, ?_⟩
    have subset : picked ⊆ H.items.filter (fun j => other j && P j) := by
      intro j hj
      obtain ⟨hMem, original⟩ := List.mem_filter.mp (pickedGood hj)
      exact List.mem_filter.mpr ⟨hMem, Bool.and_eq_true_iff.mpr
        ⟨sample j (List.mem_cons_of_mem _ hj), (Bool.and_eq_true_iff.mp original).2⟩⟩
    have nodup : picked.Nodup :=
      (List.take_sublist _ _).nodup (List.filter_sublist.nodup H.items_nodup)
    have finite := nodup.length_le_of_subset subset
    omega

private def nextOfCycle {m : Nat} (h : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ h⟩

private theorem short_cycle_positions {m : Nat} (h : 0 < m) (lower : 3 ≤ m) (upper : m ≤ 4)
    (a b : Fin m) : b = a ∨ b = nextOfCycle h a ∨ a = nextOfCycle h b ∨
      b = nextOfCycle h (nextOfCycle h a) := by
  have av := a.isLt
  have bv := b.isLt
  simp only [Fin.ext_iff, nextOfCycle]
  have cuts : m = 3 ∨ m = 4 := by omega
  rcases cuts with rfl | rfl <;> omega

private theorem short_cycle_region (d : ConflictCleanup H) {bits : I → Bool}
    {m : Nat} (h : 0 < m) (cycle : Fin m → I)
    (lower : 3 ≤ m) (upper : m ≤ 4) (isCycle : d.IsCycle h cycle)
    (sample : ∀ j, bits (cycle j) = true) (a b : Fin m) :
    (d.sampledRelations bits).Within 2 (cycle a) (cycle b) := by
  let R := d.sampledRelations bits
  have next (j : Fin m) : R.Neighbor (cycle j) (cycle (nextOfCycle h j)) :=
    .inr ⟨sample j, sample _, isCycle.2 j⟩
  rcases short_cycle_positions h lower upper a b with eq | eq | eq | eq
  · subst b
    exact R.within_self _ _
  · rw [eq]
    exact R.within_two (next a) (R.neighbor_refl _)
  · rw [eq]
    exact R.within_two (.inr (R.conflicts_symm ⟨sample b, sample _, isCycle.2 b⟩)) (R.neighbor_refl _)
  · rw [eq]
    exact R.within_two (next a) (next (nextOfCycle h a))

/-- Each of the six marking rules has a positive certificate of bounded
size. All its entries are sampled and are within two sampled steps of the
marked item. Keeping them sampled preserves the mark. -/
theorem exists_marking_certificate (d : ConflictCleanup H) {bits : I → Bool} {i : I}
    (mark : d.Marks bits i) :
    ∃ cert : List I, cert.length ≤ d.markingCertificateSize ∧
      (∀ j ∈ cert, bits j = true ∧ (d.sampledRelations bits).Within 2 i j) ∧
      ∀ other : I → Bool, (∀ j ∈ cert, other j = true) → d.Marks other i := by
  obtain ⟨root, reason⟩ := mark
  let R := d.sampledRelations bits
  cases reason with
  | @degree s contains excess =>
    obtain ⟨cert, hlen, region, keeps⟩ :=
      witness_of_count d bits i root excess (fun j hj hs => .inl (.inr
        ⟨root, hj, .inl ⟨s, contains, hs⟩⟩))
    refine ⟨cert, by rw [hlen]; simp only [markingCertificateSize]; omega, region, ?_⟩
    intro other sample
    exact ⟨(keeps other sample).1, .degree contains (keeps other sample).2⟩
  | conflict excess =>
    obtain ⟨cert, hlen, region, keeps⟩ :=
      witness_of_count d bits i root excess (fun j hj conflict => .inr ⟨root, hj, conflict⟩)
    refine ⟨cert, by rw [hlen]; simp only [markingCertificateSize]; omega, region, ?_⟩
    intro other sample
    exact ⟨(keeps other sample).1, .conflict (keeps other sample).2⟩
  | @partners j sampled partners =>
    have near : R.Neighbor i j := .inl (.inr ⟨root, sampled, .inr (.inl partners)⟩)
    refine ⟨[i, j], by simp only [List.length_cons, List.length_nil, markingCertificateSize]; omega, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact ⟨root, R.within_self _ _⟩
      · obtain rfl := List.mem_singleton.mp tail
        exact ⟨sampled, R.within_two near (R.neighbor_refl _)⟩
    · intro other sample
      exact ⟨sample _ (by simp), .partners (sample _ (by simp)) partners⟩
  | @heavyOther j s ne sampled contains heavy =>
    have near : R.Neighbor i j := .inl (.inr ⟨root, sampled, .inr (.inr
      ⟨s, .inl ⟨contains, heavy⟩⟩)⟩)
    refine ⟨[i, j], by simp only [List.length_cons, List.length_nil, markingCertificateSize]; omega, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact ⟨root, R.within_self _ _⟩
      · obtain rfl := List.mem_singleton.mp tail
        exact ⟨sampled, R.within_two near (R.neighbor_refl _)⟩
    · intro other sample
      exact ⟨sample _ (by simp), .heavyOther ne (sample _ (by simp)) contains heavy⟩
  | @mixed s light excess =>
    obtain ⟨cert, hlen, region, keeps⟩ :=
      witness_of_count d bits i root excess (fun j hj mixed =>
        .inr ⟨root, hj, (Bool.and_eq_true_iff.mp mixed).1⟩)
    refine ⟨cert, by rw [hlen]; simp only [markingCertificateSize]; omega, region, ?_⟩
    intro other sample
    exact ⟨(keeps other sample).1, .mixed light (keeps other sample).2⟩
  | @shortCycle m positive cycle lower upper isCycle picked light contains =>
    obtain ⟨a, ra⟩ := contains
    refine ⟨List.ofFn cycle, by simp only [List.length_ofFn, markingCertificateSize]; omega, ?_, ?_⟩
    · intro j hj
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hj
      exact ⟨picked b, ra ▸ short_cycle_region d positive cycle lower upper isCycle picked a b⟩
    · intro other sample
      have all (b : Fin m) : other (cycle b) = true := sample _ (List.mem_ofFn.mpr ⟨b, rfl⟩)
      exact ⟨ra ▸ all a, .shortCycle positive cycle lower upper isCycle all light ⟨a, ra⟩⟩
  | @codegree s t ne containsS containsT excess =>
    obtain ⟨cert, hlen, region, keeps⟩ :=
      witness_of_count d bits i root excess (fun j hj pair => .inl (.inr
        ⟨root, hj, .inl ⟨s, containsS, (Bool.and_eq_true_iff.mp pair).1⟩⟩))
    refine ⟨cert, by rw [hlen]; simp only [markingCertificateSize]; omega, region, ?_⟩
    intro other sample
    exact ⟨(keeps other sample).1, .codegree ne containsS containsT (keeps other sample).2⟩

/-- Marking reads only bits in the two-step neighborhood of the item in
the original host graph. -/
theorem marks_congr_of_agrees (d : ConflictCleanup H) {a b : I → Bool} {i : I}
    (same : ∀ j, (d.sampledRelations (fun _ => true)).Within 2 i j → a j = b j) :
    d.Marks a i ↔ d.Marks b i := by
  constructor
  · intro marked
    obtain ⟨cert, _, witness, preserves⟩ := d.exists_marking_certificate marked
    apply preserves
    intro j listed
    obtain ⟨sampled, close⟩ := witness j listed
    exact (same j (d.sampled_within_static close)).symm.trans sampled
  · intro marked
    obtain ⟨cert, _, witness, preserves⟩ := d.exists_marking_certificate marked
    apply preserves
    intro j listed
    obtain ⟨sampled, close⟩ := witness j listed
    exact (same j (d.sampled_within_static close)).trans sampled

end WeakTotalColoring.ConflictCleanup
