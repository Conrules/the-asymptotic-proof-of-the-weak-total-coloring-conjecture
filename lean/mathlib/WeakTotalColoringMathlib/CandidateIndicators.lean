import WeakTotalColoring.Hypergraph
import WeakTotalColoringMathlib.CandidateInfluence
import WeakTotalColoringMathlib.CandidateSampling

namespace WeakTotalColoring

universe u v w z

noncomputable section
open scoped Classical BigOperators

namespace PermissionMask

def reads {a : ℕ} (mask : Mask a) : Finset (Fin a) := Finset.univ.filter (fun i => mask i ≠ none)

theorem event_depends {a : ℕ} (mask : Mask a) :
    FiniteProbability.DependsOn (event mask) (fun i => i ∈ reads mask) := by
  intro x y agree
  apply Bool.eq_iff_iff.mpr
  rw [event_eq_true, event_eq_true]
  have h (i : Fin a) (b : Bool) (value : mask i = some b) : x i = y i :=
    agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [value]⟩)
  constructor
  · intro hX i b hValue
    rw [← h i b hValue]
    exact hX i b hValue
  · intro hY i b hValue
    rw [h i b hValue]
    exact hY i b hValue

theorem reads_card_eq_testsUsed {a : ℕ} (mask : Mask a) : (reads mask).card = testsUsed mask := by
  have hCard (m : Mask a) : (reads m).card = ∑ i : Fin a, if m i ≠ none then (1 : ℕ) else 0 := by
    unfold reads
    rw [← Finset.sum_filter (fun i => m i ≠ none) (fun _ => (1 : ℕ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [hCard]
  clear hCard
  induction a with
  | zero => simp [testsUsed]
  | succ a ih =>
    rw [Fin.sum_univ_succ, ih, testsUsed]
    cases mask 0 <;> simp [Nat.add_comm]

end PermissionMask

namespace MainOperationExperiment

variable {a n : ℕ} {Label : Type u}
variable (d : MainOperationExperiment n Label (Fin a → Bool))

def retainedOnBits (i : Fin n) (bits : SamplingBits a n) : Bool := d.retained i (decodeBits bits)

/-- The support of a retention indicator includes its permission tests, its proposal,
competitor proposals, and its own acceptance trial. -/
def retainedReads (masks : Fin n → PermissionMask.Mask a) (i : Fin n) : Finset (Fin (a + (n + n))) :=
  ((PermissionMask.reads (masks i)).image (ambientIndex a n) ∪
   (((d.competitors i).toFinset ∪ {i}).image (proposalIndex a n))) ∪ {acceptanceIndex a n i}

theorem retainedOnBits_depends (masks : Fin n → PermissionMask.Mask a)
    (hPermission : ∀ i, d.permitted i = PermissionMask.event (masks i)) (i : Fin n) :
    FiniteProbability.DependsOn (d.retainedOnBits i) (fun j => j ∈ d.retainedReads masks i) := by
  intro x y agree
  let amb (bits : SamplingBits a n) := fun j => bits (ambientIndex a n j)
  let prop (bits : SamplingBits a n) := fun j => bits (proposalIndex a n j)
  have hp (j : Fin n) (h : j ∈ (d.competitors i).toFinset ∪ {i}) :
      prop x j = prop y j :=
    agree _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, h, rfl⟩)))
  have hOwn : prop x i = prop y i := hp i (Finset.mem_union_right _ (Finset.mem_singleton_self i))
  have hAcceptance : x (acceptanceIndex a n i) = y (acceptanceIndex a n i) :=
    agree _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hMask : d.permitted i (amb x) = d.permitted i (amb y) := by
    rw [hPermission i]
    apply PermissionMask.event_depends (masks i)
    intro j hj
    exact agree _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
  have hIsolation : d.noCompetitor i (prop x) = d.noCompetitor i (prop y) := by
    unfold noCompetitor
    apply congrArg (! ·)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have hSame (j : Fin n) (hj : j ∈ d.competitors i) : prop x j = prop y j :=
      hp j (Finset.mem_union_left _ (List.mem_toFinset.mpr hj))
    constructor
    · rintro ⟨j, hj, hTrue⟩
      exact ⟨j, hj, hSame j hj ▸ hTrue⟩
    · rintro ⟨j, hj, hTrue⟩
      exact ⟨j, hj, (hSame j hj).symm ▸ hTrue⟩
  change ((d.permitted i (amb x) && (prop x i && d.noCompetitor i (prop x))) && x (acceptanceIndex a n i)) =
    ((d.permitted i (amb y) && (prop y i && d.noCompetitor i (prop y))) && y (acceptanceIndex a n i))
  rw [hMask, hOwn, hIsolation, hAcceptance]

theorem retainedReads_card_le (masks : Fin n → PermissionMask.Mask a) (i : Fin n) :
    (d.retainedReads masks i).card ≤ PermissionMask.testsUsed (masks i) + (d.competitors i).length + 2 := by
  let R := (PermissionMask.reads (masks i)).image (ambientIndex a n)
  let P := (((d.competitors i).toFinset ∪ {i}).image (proposalIndex a n))
  have hr : R.card ≤ PermissionMask.testsUsed (masks i) := by
    rw [← PermissionMask.reads_card_eq_testsUsed]
    exact Finset.card_image_le
  have hp : P.card ≤ (d.competitors i).length + 1 := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_singleton]
    exact Nat.add_le_add_right (List.toFinset_card_le _) _
  change (R ∪ P ∪ {acceptanceIndex a n i}).card ≤ _
  have hc := Finset.card_union_le (R ∪ P) ({acceptanceIndex a n i} : Finset (Fin (a + (n + n))))
  have hh := Finset.card_union_le R P
  rw [Finset.card_singleton] at hc
  omega

def reserveOnBits (mask : PermissionMask.Mask a) (bits : SamplingBits a n) : Bool :=
  PermissionMask.event mask (fun j => bits (ambientIndex a n j))

def reserveReads (n : ℕ) (mask : PermissionMask.Mask a) : Finset (Fin (a + (n + n))) :=
  (PermissionMask.reads mask).image (ambientIndex a n)

theorem reserveOnBits_depends (mask : PermissionMask.Mask a) :
    FiniteProbability.DependsOn (@reserveOnBits a n mask) (fun i => i ∈ reserveReads n mask) := by
  intro x y agree
  apply PermissionMask.event_depends mask
  intro j hj
  exact agree _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

end MainOperationExperiment

open MainOperationExperiment

/-- The actual slot-degree tests and reserve-legality tests of a candidate host,
with a finite permission mask for each operation or reserve option. -/
structure CandidateHostData {a n : ℕ} {Label : Type u} (d : MainOperationExperiment n Label (Fin a → Bool))
    (S : Type v) (T : Type w) (O : Type z) where
  host : MultiHypergraph S (Fin n)
  testedSlots : Finset S
  slotParameters : S → Finset (Fin a)
  reserveTargets : Finset T
  reserves : Finset O
  targetOf : O → T
  permission : Fin n → PermissionMask.Mask a
  permission_eq : ∀ i, d.permitted i = PermissionMask.event (permission i)
  legality : O → PermissionMask.Mask a

namespace CandidateHostData

variable {a n : ℕ} {Label : Type u} {d : MainOperationExperiment n Label (Fin a → Bool)}
  {S : Type v} {T : Type w} {O : Type z}
variable (data : CandidateHostData d S T O)

def reserveRow (t : T) : Finset O := data.reserves.filter (fun i => data.targetOf i = t)

def legalReserveCount (t : T) (bits : SamplingBits a n) : ℕ :=
  ((data.reserveRow t).filter (fun o => reserveOnBits (data.legality o) bits = true)).card

def tests : CandidateTests (a + (n + n)) (S ⊕ T) (Fin n ⊕ O) where
  rows := data.testedSlots.image Sum.inl ∪ data.reserveTargets.image Sum.inr
  items := (Finset.univ : Finset (Fin n)).image Sum.inl ∪ data.reserves.image Sum.inr
  rowItems := Sum.elim (fun s => (data.host.incident s).toFinset.image Sum.inl)
    (fun t => (data.reserveRow t).image Sum.inr)
  read := Sum.elim (d.retainedReads data.permission) (reserveReads n ∘ data.legality)
  parameters := Sum.elim (fun s => (data.slotParameters s).image (ambientIndex a n)) (fun _ => ∅)
  indicator := Sum.elim d.retainedOnBits (reserveOnBits ∘ data.legality)
  listed := by
    intro r _ i hi
    cases r with
    | inl s =>
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    | inr t =>
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, (Finset.mem_filter.mp ho).1, rfl⟩)
  depends := by
    intro i _
    cases i with
    | inl j => exact d.retainedOnBits_depends data.permission data.permission_eq j
    | inr o => exact reserveOnBits_depends (data.legality o)

theorem slot_listed (s : S) (hs : s ∈ data.testedSlots) : Sum.inl s ∈ data.tests.rows :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)

theorem target_listed (t : T) (ht : t ∈ data.reserveTargets) : Sum.inr t ∈ data.tests.rows :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)

theorem count_slot (s : S) (bits : SamplingBits a n) :
    data.tests.count (Sum.inl s) bits = (data.host.restrictItems (fun i => d.retainedOnBits i bits)).degree s := by
  let chosen := fun i => d.retainedOnBits i bits
  let active := ((data.host.incident s).toFinset).filter (fun i => chosen i = true)
  have hImage :
      ((data.host.incident s).toFinset.image (Sum.inl : Fin n → Fin n ⊕ O)).filter
        (fun i => data.tests.indicator i bits = true) = active.image Sum.inl := by
    exact Finset.filter_image
  unfold CandidateTests.count
  change (((data.host.incident s).toFinset.image (Sum.inl : Fin n → Fin n ⊕ O)).filter
        (fun i => data.tests.indicator i bits = true)).card = _
  rw [hImage, Finset.card_image_of_injective _ Sum.inl_injective, MultiHypergraph.restrict_degree]
  have hNodup : (data.host.incident s).Nodup := data.host.items_nodup.filter _
  change ((((data.host.incident s).toFinset).filter (fun i => chosen i = true)).card) = _
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hNodup.filter chosen)]
  simp only [chosen, MultiHypergraph.incident, List.filter_filter]

theorem count_reserves (t : T) (bits : SamplingBits a n) :
    data.tests.count (Sum.inr t) bits = data.legalReserveCount t bits := by
  let active := (data.reserveRow t).filter (fun o => reserveOnBits (data.legality o) bits = true)
  have hImage :
      ((data.reserveRow t).image (Sum.inr : O → Fin n ⊕ O)).filter (fun i => data.tests.indicator i bits = true) =
        active.image Sum.inr := by
    exact Finset.filter_image
  unfold CandidateTests.count
  change (((data.reserveRow t).image (Sum.inr : O → Fin n ⊕ O)).filter
    (fun i => data.tests.indicator i bits = true)).card = _
  rw [hImage, Finset.card_image_of_injective _ Sum.inr_injective]
  rfl

end CandidateHostData

end
end WeakTotalColoring
