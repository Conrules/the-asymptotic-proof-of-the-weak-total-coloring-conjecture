import WeakTotalColoringMathlib.EntropyRecordShapes

namespace WeakTotalColoring.EntropyReplay

open EntropyCompression
open scoped Classical BigOperators
noncomputable section

universe u v w x y
variable {Variable : Type u} {Value : Type v} {Mark : Type w} {Test : Type x} {Bin : Type y}
variable [DecidableEq Variable] [DecidableEq Mark] [Fintype Variable] [Fintype Test] [Fintype Bin]
variable (owner : Mark → Variable) (possible : Test → Bin → Finset Mark) (caps : Test → Bin → Nat)
variable (contributes : Test → Variable → Entry Value Mark → Option Mark) (bin : Test → Mark → Bin)

omit [Fintype Test] [Fintype Bin] in
/-- The marks in an actual bin-erasure form a subset of the catalogued
marks, and their owning variables are the entire contributor set. -/
theorem eraseBin_marks {state : Assignment Variable Value Mark} {test : Test} {bucket : Bin}
    (catalogued : ∀ t v e m, contributes t v e = some m → owner m = v ∧ m ∈ possible t (bin t m)) :
    let event := eraseBin contributes bin state test bucket
    let marks := (event.map Prod.snd).toFinset
    (∀ e ∈ event, owner e.2 = e.1) ∧
      marks ⊆ possible test bucket ∧ marks.image owner = contributors contributes bin state test bucket ∧
      marks.card = (contributors contributes bin state test bucket).card := by
  let event := eraseBin contributes bin state test bucket
  let marks := (event.map Prod.snd).toFinset
  let variablesInBin := contributors contributes bin state test bucket
  have all (p : Variable × Mark) (entry : p ∈ event) :
      owner p.2 = p.1 ∧ p.2 ∈ possible test bucket := by
    obtain ⟨e, _, given, target⟩ := eraseBin_member contributes bin entry
    have data := catalogued test p.1 e p.2 given
    exact ⟨data.1, target ▸ data.2⟩
  have owningVariables : event.map Prod.fst = variablesInBin.toList :=
    eraseBin_variables contributes bin state test bucket
  have which : marks.image owner = variablesInBin := by
    ext a
    constructor
    · intro aIn
      obtain ⟨m, hm, eq⟩ := Finset.mem_image.mp aIn
      obtain ⟨p, hp, hmAt⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      have ownerEq : p.1 = a := (all p hp).1.symm.trans ((congrArg owner hmAt).trans eq)
      have list : a ∈ event.map Prod.fst := List.mem_map.mpr ⟨p, hp, ownerEq⟩
      rw [owningVariables] at list
      exact Finset.mem_toList.mp list
    · intro aIn
      have asList : a ∈ event.map Prod.fst := owningVariables.symm ▸ Finset.mem_toList.mpr aIn
      obtain ⟨p, hp, same⟩ := List.mem_map.mp asList
      have mark : p.2 ∈ marks := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      exact Finset.mem_image.mpr ⟨p.2, mark, (all p hp).1.trans same⟩
  refine ⟨fun p hp => (all p hp).1, ?_, which, ?_⟩
  · intro m hm
    obtain ⟨p, hp, hmAt⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact hmAt ▸ (all p hp).2
  · apply le_antisymm
    · have bound := List.toFinset_card_le (event.map Prod.snd)
      rw [List.length_map, eraseBin_length] at bound
      exact bound
    · change variablesInBin.card ≤ marks.card
      rw [← which]
      exact Finset.card_image_le

theorem readMarkRecord_eraseBin {R : Nat} {state : Assignment Variable Value Mark}
    {test : Test} {bucket : Bin} {v : Variable}
    (catalogued : ∀ t v e m, contributes t v e = some m → owner m = v ∧ m ∈ possible t (bin t m))
    (bound : ∀ v j, Fintype.card (MarkRecord owner possible caps v j) ≤ R^j)
    (present : v ∈ contributors contributes bin state test bucket)
    (overflow : (contributors contributes bin state test bucket).card = caps test bucket+1) :
    ∃ code : Fin (R^(caps test bucket+1)),
      readMarkRecord owner possible caps v ⟨caps test bucket+1,code⟩ =
        eraseBin contributes bin state test bucket := by
  let event := eraseBin contributes bin state test bucket
  let marks := (event.map Prod.snd).toFinset
  let j := caps test bucket+1
  obtain ⟨owners, included, domains, count⟩ :=
    eraseBin_marks owner possible contributes bin (state := state) (test := test) (bucket := bucket) catalogued
  have hv : v ∈ marks.image owner := domains.symm ▸ present
  obtain ⟨m, hm, own⟩ := Finset.mem_image.mp hv
  have mFresh : m ∈ freshMarks owner possible v (test,bucket) := Finset.mem_filter.mpr ⟨included hm, own⟩
  have key : (test,bucket) ∈ localBins owner possible caps v j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ⟨m,mFresh⟩⟩
  have rest : marks.erase m ∈ (possible test bucket).powersetCard (j-1) := by
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans included, ?_⟩
    rw [Finset.card_erase_of_mem hm]
    exact congrArg (· - 1) (count.trans overflow)
  let shape : MarkRecord owner possible caps v j := ⟨⟨(test,bucket),key⟩, ⟨m,mFresh⟩, ⟨_,rest⟩⟩
  obtain ⟨code, read⟩ := readMarkRecord_surjective owner possible caps (by omega : 0 < j) (bound v j) shape
  refine ⟨code, read.trans ?_⟩
  change erasuresFromMarks owner (insert m (marks.erase m)) = event
  rw [Finset.insert_erase hm]
  apply markSet_replays_event owner event owners
  · rw [eraseBin_variables]
    exact Finset.nodup_toList _
  · rw [eraseBin_variables, ← domains]

/-- Entropy compression with a proved finite catalogue of permissible
bin records. Its exact size is the binomial sum in `markRecord_card`. -/
theorem exists_complete_of_mark_catalogue [Fintype Value] {Q R : Nat}
    (positive : 0 < R) (budget : 4*R < Q)
    (rule : ReplayRule Variable Value Mark (Fin Q)) (choose : Finset Variable → Variable)
    (semantic : Assignment Variable Value Mark → Prop) (empty : semantic fun _ => none)
    (restricts : ∀ {less more}, semantic more →
      (∀ v entry, less v=some entry → more v=some entry) → semantic less)
    (identified : ∀ t v e m, contributes t v e = some m → e.identifiedBy m)
    (catalogued : ∀ t v e m, contributes t v e = some m → owner m = v ∧ m ∈ possible t (bin t m))
    (next_eq : ∀ s, rule.next s = choose (roster s))
    (canWrite : ∀ s, semantic s → roster s ≠ Finset.univ →
      (∀ t b, (contributors contributes bin s t b).card ≤ caps t b) → ∀ i : Fin Q,
      s (rule.next s) = none ∧ semantic (written rule s i))
    (count : ∀ v j, Fintype.card (MarkRecord owner possible caps v j) ≤ R^j) :
    ∃ s, roster s = Finset.univ ∧ semantic s ∧ ∀ t b, (contributors contributes bin s t b).card ≤ caps t b :=
  exists_complete_of_binned_records positive budget rule choose (readMarkRecord owner possible caps)
    contributes bin caps semantic empty restricts identified next_eq canWrite
    (readMarkRecord_zero owner possible caps) (fun _ _ _ _ => readMarkRecord_eraseBin owner possible caps
      contributes bin catalogued count)

end
end WeakTotalColoring.EntropyReplay
