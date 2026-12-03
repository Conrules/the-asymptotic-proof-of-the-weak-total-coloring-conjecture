import WeakTotalColoringMathlib.OptionRoundCoordinates
import WeakTotalColoringMathlib.OptionRequestBounds
import WeakTotalColoringMathlib.FiniteRequestScan

namespace WeakTotalColoring.OptionTable

open FiniteProbability AdaptiveExposure
open scoped Classical BigOperators
noncomputable section

variable {n q : Nat} {G : Graph (Fin n)} {old : EdgeColoring G (Fin q)} (A : OptionTable old)

def optionRequest (S : Finset A.Id) (x : Fin n) : CoordinateRequest A.roundDomain :=
  ⟨A.proposalSite x, fun z => A.proposalHits S x (cast (A.proposalSite_type x) z)⟩

def proposalSchedule (S : Finset A.Id) (skip : Finset (Fin n)) :
    List (CoordinateRequest A.roundDomain) :=
  ((S.image A.source) \ skip).toList.map (A.optionRequest S)

theorem proposalSchedule_distinct (S : Finset A.Id) (skip : Finset (Fin n)) :
    ((A.proposalSchedule S skip).map CoordinateRequest.site).Nodup := by
  unfold proposalSchedule
  rw [List.map_map]
  exact (Finset.nodup_toList _).map A.proposalSite_inj

theorem request_in_schedule (S : Finset A.Id) (skip : Finset (Fin n)) {e : A.Id}
    (present : e ∈ S) (notSkipped : A.source e ∉ skip) :
    A.optionRequest S (A.source e) ∈ A.proposalSchedule S skip :=
  List.mem_map.mpr ⟨A.source e, Finset.mem_toList.mpr
    (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e,present,rfl⟩,notSkipped⟩),rfl⟩

theorem optionRequest_value (S : Finset A.Id) (x : Fin n) (ω : A.RoundCoordinates) :
    (A.optionRequest S x).test (ω (A.optionRequest S x).site) =
      A.proposalHits S x (A.decodedOffers ω x) := by
  rw [decodedOffers, A.read_proposal]
  rfl

private theorem same_proposal_if_reply_agrees (S : Finset A.Id) (g : A.Id) (gm : g ∈ S)
    (ω v : A.RoundCoordinates)
    (agrees : requestResponse (A.optionRequest S (A.source g)).test (ω (A.proposalSite (A.source g))) =
       requestResponse (A.optionRequest S (A.source g)).test (v (A.proposalSite (A.source g)))) :
    A.proposed g (A.decodedOffers ω) = A.proposed g (A.decodedOffers v) := by
  let x := A.source g
  let req := A.optionRequest S x
  have transfer (a b : A.RoundCoordinates)
      (same : requestResponse req.test (a req.site) = requestResponse req.test (b req.site))
      (hit : A.proposed g (A.decodedOffers a) = true) :
      A.proposed g (A.decodedOffers b) = true := by
    have yes : req.test (a req.site) = true := by
      rw [A.optionRequest_value]
      exact (A.proposalHits_iff S x _).mpr ⟨g,gm,rfl,hit⟩
    have equal : a req.site = b req.site := by
      unfold requestResponse at same
      rw [if_pos yes] at same
      split at same
      · exact Option.some.inj same
      · contradiction
    have rowEqual : A.decodedOffers a x = A.decodedOffers b x := by
      simp only [decodedOffers, A.read_proposal]
      exact congrArg (cast (A.proposalSite_type x)) equal
    have original : A.decodedOffers a g.1 = some g.2 := of_decide_eq_true hit
    exact decide_eq_true (rowEqual.symm.trans original)
  exact Bool.eq_iff_iff.mpr ⟨transfer ω v agrees, transfer v ω agrees.symm⟩

/-- An option request decides every proposal belonging to the tested
class at that source. A positive answer gives the complete row value. -/
theorem proposalSchedule_reads (S : Finset A.Id) (skip : Finset (Fin n))
    (prior : List (CoordinateAnswer A.roundDomain)) (ω v : A.RoundCoordinates)
    (consistent : transcriptEvent (CoordinateRequest.record (A.proposalSchedule S skip) prior ω) v = true)
    (g : A.Id) (gm : g ∈ S) (asked : A.source g ∉ skip) :
    A.proposed g (A.decodedOffers ω) = A.proposed g (A.decodedOffers v) :=
  A.same_proposal_if_reply_agrees S g gm ω v
    (CoordinateRequest.record_reads _ prior ω v consistent _ (A.request_in_schedule S skip gm asked)).symm

theorem knownOffers_agree (S : Finset A.Id) (prior : List (CoordinateAnswer A.roundDomain))
    (ω v : A.RoundCoordinates)
    (consistent : transcriptEvent (CoordinateRequest.record (A.proposalSchedule S ∅) prior ω) v = true) :
    A.offersIn S (A.decodedOffers ω) = A.offersIn S (A.decodedOffers v) := by
  ext e
  simp only [offersIn, Finset.mem_filter]
  constructor
  · rintro ⟨em,prop⟩
    exact ⟨em,(A.proposalSchedule_reads S ∅ prior ω v consistent e em (Finset.notMem_empty _)).symm.trans prop⟩
  · rintro ⟨em,prop⟩
    exact ⟨em,(A.proposalSchedule_reads S ∅ prior ω v consistent e em (Finset.notMem_empty _)).trans prop⟩

theorem confirmedSource_agrees (S : Finset A.Id) (prior : List (CoordinateAnswer A.roundDomain))
    (ω v : A.RoundCoordinates)
    (consistent : transcriptEvent (CoordinateRequest.record (A.proposalSchedule S ∅) prior ω) v = true)
    (x : Fin n) (confirmed : x ∈ (A.offersIn S (A.decodedOffers ω)).image A.source) :
    A.decodedOffers ω x = A.decodedOffers v x := by
  obtain ⟨g,gm,rfl⟩ := Finset.mem_image.mp confirmed
  obtain ⟨gS,proposed⟩ := Finset.mem_filter.mp gm
  have after := (A.proposalSchedule_reads S ∅ prior ω v consistent g gS (Finset.notMem_empty _)).symm.trans proposed
  have h : A.decodedOffers ω g.1 = some g.2 := of_decide_eq_true proposed
  have h' : A.decodedOffers v g.1 = some g.2 := of_decide_eq_true after
  exact h.trans h'.symm

theorem none_allowed_after_firstPass (S : Finset A.Id) (ω : A.RoundCoordinates)
    (x : Fin n) (unconfirmed : x ∉ (A.offersIn S (A.decodedOffers ω)).image A.source) :
    let z := cast (A.proposalSite_type x).symm (none : A.rowDomain x)
    transcriptCoordinate (CoordinateRequest.record (A.proposalSchedule S ∅) [] ω) (A.proposalSite x) z = true := by
  let z := cast (A.proposalSite_type x).symm (none : A.rowDomain x)
  change transcriptCoordinate (CoordinateRequest.record (A.proposalSchedule S ∅) [] ω) (A.proposalSite x) z = true
  rw [CoordinateRequest.record_eq, List.append_nil]
  unfold transcriptCoordinate
  rw [List.all_eq_true]
  intro answer present
  obtain ⟨req, reqMem, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp present)
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp reqMem
  by_cases same : x = y
  · subst y
    have noHit : A.proposalHits S x (A.decodedOffers ω x) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨g, gm, same, prop⟩ := (A.proposalHits_iff S x _).mp hit
      exact unconfirmed (Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨gm,prop⟩,same⟩)
    have queryMiss : (A.optionRequest S x).test (ω (A.optionRequest S x).site) = false := by
      rw [A.optionRequest_value, noHit]
    have noneMiss : (A.optionRequest S x).test z = false := by
      simp [optionRequest, z, cast_cast, proposalHits]
    rw [dif_pos (show A.proposalSite x = ((A.optionRequest S x).answer ω).1 from rfl)]
    change observationFiber (requestResponse (A.optionRequest S x).test)
      (requestResponse (A.optionRequest S x).test (ω (A.optionRequest S x).site)) z = true
    simp [observationFiber, requestResponse, queryMiss, noneMiss]
  · have apart : A.proposalSite x ≠ A.proposalSite y := fun h => same (A.proposalSite_inj h)
    simp [CoordinateRequest.answer, optionRequest, apart]

variable {p : ℚ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
variable (acceptance : A.Id → FiniteProbability Bool) (heads : Fin n → FiniteProbability Bool)
variable (colors : A.Id → FiniteProbability Bool)

def requestCost (req : CoordinateRequest A.roundDomain) : ℚ :=
  (A.narrowCoordinateTrials p0 p1 acceptance heads colors req.site).mass req.test / (1-p)

theorem proposalSchedule_cost_le (S : Finset A.Id) (skip : Finset (Fin n)) (strict : p < 1) :
    ((A.proposalSchedule S skip).map (A.requestCost p0 p1 acceptance heads colors)).sum ≤
      (p * (∑ g ∈ S, A.weight g)) / (1-p) := by
  let sites := (S.image A.source) \ skip
  let trial := A.narrowCoordinateTrials p0 p1 acceptance heads colors
  let mass := fun x => (A.rowTrials p p0 p1 x).mass (A.proposalHits S x)
  have cost (x : Fin n) :
      A.requestCost p0 p1 acceptance heads colors (A.optionRequest S x) = mass x / (1-p) := by
    unfold requestCost
    change (trial (A.proposalSite x)).mass (fun z =>
      A.proposalHits S x (cast (A.proposalSite_type x) z)) / (1-p) = _
    rw [A.coordinate_proposal_mass p0 p1 acceptance heads colors x (A.proposalHits S x)]
  unfold proposalSchedule
  rw [List.map_map]
  change ((sites.toList.map fun x => A.requestCost p0 p1 acceptance heads colors (A.optionRequest S x)).sum) ≤ _
  simp_rw [cost]
  rw [← List.sum_toFinset _ (Finset.nodup_toList sites), Finset.toList_toFinset]
  have d : 0 < 1-p := by linarith only [strict]
  calc
    _ ≤ ∑ x : Fin n, mass x / (1-p) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => div_nonneg ((A.rowTrials p p0 p1 x).mass_nonneg _) d.le)
    _ = (∑ x : Fin n, mass x) / (1-p) := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (A.total_proposalHits_mass_le S p0 p1) d.le

theorem optionRequest_posterior_le (prior : List (CoordinateAnswer A.roundDomain))
    (positive : TranscriptPositive (A.narrowCoordinateTrials p0 p1 acceptance heads colors) prior)
    (x : Fin n) (noneAllowed : transcriptCoordinate prior (A.proposalSite x)
      (cast (A.proposalSite_type x).symm (none : A.rowDomain x)) = true)
    (S : Finset A.Id) (strict : p < 1) :
    (posterior (A.narrowCoordinateTrials p0 p1 acceptance heads colors) prior positive).mass
      (fun ω => (A.optionRequest S x).test (ω (A.proposalSite x))) ≤
      A.requestCost p0 p1 acceptance heads colors (A.optionRequest S x) := by
  let trials := A.narrowCoordinateTrials p0 p1 acceptance heads colors
  let i := A.proposalSite x
  let C := trials i
  let keep := transcriptCoordinate prior i
  let test : A.roundDomain i → Bool := (A.optionRequest S x).test
  have d : 0 < 1-p := by linarith only [strict]
  let empty := fun z : A.roundDomain i => decide (cast (A.proposalSite_type x) z = (none : A.rowDomain x))
  have lower : 1-p ≤ C.mass keep := by
    calc
      _ ≤ (A.rowTrials p p0 p1 x).mass (fun z => decide (z = none)) :=
        rowProposal_none_mass_ge (A.row x).length p0 p1
      _ = C.mass empty := (A.coordinate_proposal_mass p0 p1 acceptance heads colors x
        (fun z => decide (z = none))).symm
      _ ≤ _ := C.mass_mono (fun z yes => by
        have u : cast (A.proposalSite_type x) z = (none : A.rowDomain x) := of_decide_eq_true yes
        have h : z = cast (A.proposalSite_type x).symm (none : A.rowDomain x) := by
          rw [← u, cast_cast]
          rfl
        exact h.symm ▸ noneAllowed)
  change (posterior trials prior positive).mass (fun ω => test (ω i)) ≤ C.mass test / (1-p)
  rw [QueryPlan.posterior_coordinate_mass prior positive i test]
  have pos := transcript_coordinate_pos trials prior positive i
  have cpos : 0 < C.mass keep := pos
  change (C.condition keep cpos).mass test ≤ C.mass test / (1-p)
  rw [mass_condition C keep cpos test]
  change C.mass (fun z => keep z && test z) / C.mass keep ≤ _
  calc
    _ ≤ C.mass test / C.mass keep := div_le_div_of_nonneg_right
      (C.mass_mono (fun _ h => (Bool.and_eq_true_iff.mp h).2)) pos.le
    _ ≤ _ := div_le_div_of_nonneg_left (C.mass_nonneg test) d lower

end

end WeakTotalColoring.OptionTable

