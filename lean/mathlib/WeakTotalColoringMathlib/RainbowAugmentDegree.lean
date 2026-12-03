import WeakTotalColoringMathlib.RainbowAugmentCandidates

namespace WeakTotalColoring.Rainbow.PartialMatching

open scoped Classical
noncomputable section

universe u v w a
variable {Row : Type u} {Color : Type v} {Head : Type w}
variable {M reserve : Matrix Row Color Head} (matching : PartialMatching M)

def rows : Finset Row := matching.entries.image Entry.row
def columns : Finset Color := matching.entries.image Entry.column
def heads : Finset Head := matching.entries.image Entry.head

theorem rows_card : matching.rows.card = matching.entries.card := Finset.card_image_of_injOn matching.row_inj
theorem columns_card : matching.columns.card = matching.entries.card := Finset.card_image_of_injOn matching.column_inj
theorem heads_card : matching.heads.card = matching.entries.card := Finset.card_image_of_injOn matching.head_inj

theorem freeRow_iff (r : Row) : matching.freeRow r ↔ r ∉ matching.rows := by
  constructor
  · intro free hit
    obtain ⟨e, he, h⟩ := Finset.mem_image.mp hit
    exact free e he h
  · intro free e he h
    exact free (Finset.mem_image.mpr ⟨e, he, h⟩)

theorem freeColumn_iff (c : Color) : matching.freeColumn c ↔ c ∉ matching.columns := by
  constructor
  · intro free hit
    obtain ⟨e, he, h⟩ := Finset.mem_image.mp hit
    exact free e he h
  · intro free e he h
    exact free (Finset.mem_image.mpr ⟨e, he, h⟩)

theorem freeHead_iff (h : Head) : matching.freeHead h ↔ h ∉ matching.heads := by
  constructor
  · intro free hit
    obtain ⟨e, he, hh⟩ := Finset.mem_image.mp hit
    exact free e he hh
  · intro free e he hh
    exact free (Finset.mem_image.mpr ⟨e, he, hh⟩)

variable [Fintype Row] [Fintype Color]

def rowDegree (reserve : Matrix Row Color Head) (r : Row) : Nat :=
  (Finset.univ.filter fun c => (reserve r c).isSome).card

def columnDegree (reserve : Matrix Row Color Head) (c : Color) : Nat :=
  (Finset.univ.filter fun r => (reserve r c).isSome).card

private def allowed {A : Type a} [Fintype A] (f : A → Option Head) (ban : Finset Head) : Finset A :=
  Finset.univ.filter fun a => ∃ h, f a = some h ∧ h ∉ ban

private theorem mem_allowed {A : Type a} [Fintype A] (f : A → Option Head) (ban : Finset Head) (a : A) :
    a ∈ allowed f ban ↔ ∃ h, f a = some h ∧ h ∉ ban := by
  simp [allowed]

private theorem allowed_card_lower {A : Type a} [Fintype A] (f : A → Option Head) (ban : Finset Head)
    (proper : ∀ a b h, f a = some h → f b = some h → a = b) :
    (Finset.univ.filter fun a => (f a).isSome).card ≤ (allowed f ban).card + ban.card := by
  let available := Finset.univ.filter fun a => (f a).isSome
  let legal := allowed f ban
  let removed := available \ legal
  have legalSubset : legal ⊆ available := by
    intro a ha
    obtain ⟨h, hh, _⟩ := (mem_allowed f ban a).mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hh]⟩
  have found (a : A) (ha : a ∈ removed) : ∃ h, f a = some h ∧ h ∈ ban := by
    obtain ⟨pre, notLegal⟩ := Finset.mem_sdiff.mp ha
    have present := (Finset.mem_filter.mp pre).2
    cases hh : f a with
    | none => simp [hh] at present
    | some h =>
      refine ⟨h, rfl, ?_⟩
      by_contra no
      exact notLegal ((mem_allowed f ban a).mpr ⟨h, hh, no⟩)
  have maps : Set.MapsTo f (removed : Set A) (ban.image some : Set (Option Head)) := by
    intro a ha
    obtain ⟨h, eq, hb⟩ := found a ha
    exact Finset.mem_image.mpr ⟨h, hb, eq.symm⟩
  have inj : Set.InjOn f (removed : Set A) := by
    intro x hx y _ equal
    obtain ⟨h, atX, _⟩ := found x hx
    exact proper x y h atX (equal.symm.trans atX)
  have bound := Finset.card_le_card_of_injOn f maps inj
  rw [Finset.card_image_of_injective _ (Option.some_injective Head)] at bound
  have split := Finset.card_sdiff_add_card_eq_card legalSubset
  change available.card ≤ legal.card + ban.card
  change removed.card + legal.card = available.card at split
  omega

private theorem card_inter_lower {A : Type a} [Fintype A] (s t : Finset A) :
    s.card ≤ (s ∩ t).card + (Fintype.card A - t.card) := by
  have subset : s \ t ⊆ Finset.univ \ t := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ha).2⟩
  have c := Finset.card_le_card subset
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at c
  have split := Finset.card_sdiff_add_card_inter s t
  omega

def reserveEndpoints (reserve : Matrix Row Color Head) (ban : Finset Head) (source : Row) (terminal : Color) :
    matching.ReserveEnds reserve ban source terminal where
  first := matching.entries.filter fun e => e.column ∈ allowed (reserve source) ban
  last := matching.entries.filter fun e => e.row ∈ allowed (fun r => reserve r terminal) ban
  first_subset := Finset.filter_subset _ _
  last_subset := Finset.filter_subset _ _
  first_edge e he := (mem_allowed (reserve source) ban e.column).mp (Finset.mem_filter.mp he).2
  last_edge e he := (mem_allowed (fun r => reserve r terminal) ban e.row).mp (Finset.mem_filter.mp he).2

private theorem image_filter {A : Type a} {B : Type v} (f : A → B) (s : Finset A) (t : Finset B) :
    (s.filter fun a => f a ∈ t).image f = t ∩ s.image f := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨hs, ht⟩, rfl⟩
    exact ⟨ht, ⟨a, hs, rfl⟩⟩
  · rintro ⟨ht, ⟨a, hs, rfl⟩⟩
    exact ⟨a, ⟨hs, ht⟩, rfl⟩

theorem reserveEndpoints_first_lower (proper : reserve.Proper) (ban : Finset Head) (source : Row) (terminal : Color) :
    rowDegree reserve source ≤
      (matching.reserveEndpoints reserve ban source terminal).first.card +
        (Fintype.card Color - matching.entries.card) + ban.card := by
  let legal := allowed (reserve source) ban
  let ends := matching.reserveEndpoints reserve ban source terminal
  have hits : (ends.first.image Entry.column).card = ends.first.card :=
    Finset.card_image_of_injOn (fun _ ha _ hb eq => matching.column_inj (ends.first_subset ha) (ends.first_subset hb) eq)
  have image : ends.first.image Entry.column = legal ∩ matching.columns := image_filter _ _ _
  rw [image] at hits
  have unblocked := allowed_card_lower (reserve source) ban (fun a b h ha hb => proper.1 source a b h ha hb)
  have covered := card_inter_lower legal matching.columns
  rw [hits, matching.columns_card] at covered
  change rowDegree reserve source ≤ legal.card + ban.card at unblocked
  change rowDegree reserve source ≤ ends.first.card + (Fintype.card Color - matching.entries.card) + ban.card
  omega

theorem reserveEndpoints_last_lower (proper : reserve.Proper) (ban : Finset Head) (source : Row) (terminal : Color) :
    columnDegree reserve terminal ≤
      (matching.reserveEndpoints reserve ban source terminal).last.card +
        (Fintype.card Row - matching.entries.card) + ban.card := by
  let legal := allowed (fun r => reserve r terminal) ban
  let ends := matching.reserveEndpoints reserve ban source terminal
  have hits : (ends.last.image Entry.row).card = ends.last.card :=
    Finset.card_image_of_injOn (fun _ ha _ hb eq => matching.row_inj (ends.last_subset ha) (ends.last_subset hb) eq)
  have image : ends.last.image Entry.row = legal ∩ matching.rows := image_filter _ _ _
  rw [image] at hits
  have unblocked := allowed_card_lower (fun r => reserve r terminal) ban (fun a b h ha hb => proper.2 a b terminal h ha hb)
  have covered := card_inter_lower legal matching.rows
  rw [hits, matching.rows_card] at covered
  change columnDegree reserve terminal ≤ legal.card + ban.card at unblocked
  change columnDegree reserve terminal ≤ ends.last.card + (Fintype.card Row - matching.entries.card) + ban.card
  omega

def rectangleCount (reserve : Matrix Row Color Head) (A : Finset Row) (B : Finset Color) : Nat :=
  ((A ×ˢ B).filter fun p => (reserve p.1 p.2).isSome).card

/-- Length-5 augmentation from a quantitative rectangle condition.
The degree budget pays for all unmatched sites and all forbidden
head colors at the two outer ends. -/
theorem exists_augmenting_path (proper : reserve.Proper) (ban : Finset Head)
    {source : Row} {terminal : Color} (sourceFree : matching.freeRow source) (terminalFree : matching.freeColumn terminal)
    (coversUsed : ∀ e ∈ matching.entries, ∀ r c, reserve.Cell r c e.head → e.head ∈ ban)
    {N K : Nat} (rows_le : Fintype.card Row ≤ N) (columns_le : Fintype.card Color ≤ N)
    (rowMin : K + (Fintype.card Color - matching.entries.card) + ban.card ≤ rowDegree reserve source)
    (columnMin : K + (Fintype.card Row - matching.entries.card) + ban.card ≤ columnDegree reserve terminal)
    (mixing : ∀ (A : Finset Row) (B : Finset Color), K ≤ A.card → K ≤ B.card →
      (4 + ban.card) * N < rectangleCount reserve A B) :
    Nonempty (matching.Path reserve) := by
  let ends := matching.reserveEndpoints reserve ban source terminal
  have firstLarge : K ≤ ends.firstRows.card := by
    rw [ends.firstRows_card]
    have h := matching.reserveEndpoints_first_lower proper ban source terminal
    change rowDegree reserve source ≤ ends.first.card + (Fintype.card Color - matching.entries.card) + ban.card at h
    omega
  have lastLarge : K ≤ ends.lastColumns.card := by
    rw [ends.lastColumns_card]
    have h := matching.reserveEndpoints_last_lower proper ban source terminal
    change columnDegree reserve terminal ≤ ends.last.card + (Fintype.card Row - matching.entries.card) + ban.card at h
    omega
  have firstSmall : ends.first.card ≤ N := by
    rw [← ends.firstRows_card]
    exact (Finset.card_le_univ _).trans rows_le
  have lastSmall : ends.last.card ≤ N := by
    rw [← ends.lastColumns_card]
    exact (Finset.card_le_univ _).trans columns_le
  have enough := mixing ends.firstRows ends.lastColumns firstLarge lastLarge
  have equals : ends.middlePairs.card = rectangleCount reserve ends.firstRows ends.lastColumns := ends.middlePairs_card
  rw [← equals] at enough
  have badBound : 3 * ends.first.card + ends.last.card + ends.first.card * ban.card ≤ (4 + ban.card) * N := by
    have banned := Nat.mul_le_mul_right ban.card firstSmall
    rw [Nat.add_mul, Nat.mul_comm ban.card N]
    omega
  exact ends.exists_path proper sourceFree terminalFree coversUsed (badBound.trans_lt enough)

end
end WeakTotalColoring.Rainbow.PartialMatching
