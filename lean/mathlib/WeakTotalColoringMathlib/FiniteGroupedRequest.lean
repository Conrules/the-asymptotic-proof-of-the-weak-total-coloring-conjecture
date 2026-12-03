import WeakTotalColoringMathlib.FiniteRequestScan

namespace WeakTotalColoring.AdaptiveExposure

open FiniteProbability
open scoped Classical BigOperators
noncomputable section

universe u
variable {n : Nat} {domain : Fin n → Type u}

/-- The transcript determines a coordinate when its conditional support
is confined to one value. -/
def CoordinateResolved (prior : List (CoordinateAnswer domain)) (i : Fin n) : Prop :=
  ∃ a : domain i, ∀ b, transcriptCoordinate prior i b = true → b=a

theorem CoordinateRequest.record_coordinate_at
    (schedule : List (CoordinateRequest domain)) (prior : List (CoordinateAnswer domain))
    (ω : Outcome domain) (req : CoordinateRequest domain)
    (listed : req ∈ schedule) (once : (schedule.map site).Nodup) (a : domain req.site) :
    transcriptCoordinate (record schedule prior ω) req.site a =
      (observationFiber (requestResponse req.test) (requestResponse req.test (ω req.site)) a &&
        transcriptCoordinate prior req.site a) := by
  induction schedule generalizing prior with
  | nil => simp at listed
  | cons first rest ih =>
    obtain ⟨skip,tail⟩ := List.nodup_cons.mp (show (first.site :: rest.map site).Nodup from once)
    rcases List.mem_cons.mp listed with rfl | found
    · rw [record, record_coordinate_unchanged rest (req.answer ω :: prior) ω req.site]
      · simp [transcriptCoordinate,answer]
      · intro other hOther equal
        exact skip (List.mem_map.mpr ⟨other,hOther,equal⟩)
    · have ne : req.site ≠ first.site := fun equal => skip (List.mem_map.mpr ⟨req,found,equal⟩)
      rw [record,ih (first.answer ω :: prior) found tail]
      simp [transcriptCoordinate,answer,ne]

section
variable (trials : Trials domain) (target : (i : Fin n) → domain i → Bool)

/-- The tested colors at a site are combined into one question. An
expensive question reveals the entire site and charges that reveal to
the original mass of its colors. -/
def groupedRequest (i : Fin n) : CoordinateRequest domain where
  site := i
  test := if (1/8 : ℚ) ≤ (trials i).mass (target i) then fun _ => true else target i

def groupedSchedule (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain)) :
    List (CoordinateRequest domain) :=
  ((sites.filter (fun i => ¬CoordinateResolved prior i)).toList).map (groupedRequest trials target)

theorem groupedSchedule_nodup (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain)) :
    ((groupedSchedule trials target sites prior).map CoordinateRequest.site).Nodup := by
  rw [groupedSchedule,List.map_map]
  change (((sites.filter (fun i => ¬CoordinateResolved prior i)).toList).map id).Nodup
  rw [List.map_id]
  exact Finset.nodup_toList _

theorem groupedRequest_mem_schedule (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain))
    {i : Fin n} (listed : i ∈ sites) (unread : ¬CoordinateResolved prior i) :
    groupedRequest trials target i ∈ groupedSchedule trials target sites prior :=
  List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨listed,unread⟩),rfl⟩

theorem groupedSchedule_reads (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain))
    (ω v : Outcome domain) (before : transcriptEvent prior ω = true)
    (after : transcriptEvent (CoordinateRequest.record (groupedSchedule trials target sites prior) prior ω) v = true)
    {i : Fin n} (listed : i ∈ sites) :
    requestResponse (target i) (v i) = requestResponse (target i) (ω i) := by
  by_cases known : CoordinateResolved prior i
  · obtain ⟨value,h⟩ := known
    have b := CoordinateRequest.record_contains_prior _ _ _ _ after
    rw [transcript_eq_rectangle,rectangle_eq_true] at before b
    rw [h (v i) (b i),h (ω i) (before i)]
  · have eq := CoordinateRequest.record_reads (groupedSchedule trials target sites prior) prior ω v after
      (groupedRequest trials target i) (groupedRequest_mem_schedule trials target sites prior listed known)
    change requestResponse ((groupedRequest trials target i).test) (v i) =
      requestResponse ((groupedRequest trials target i).test) (ω i) at eq
    by_cases large : (1/8:Rat) ≤ (trials i).mass (target i)
    · simp only [groupedRequest, if_pos large, requestResponse, if_true, Option.some.injEq] at eq
      rw [eq]
    · simpa only [groupedRequest,if_neg large] using eq

/-- Every unresolved coordinate retains all but one eighth of its
previous allowable mass in the next pass. A hit instead resolves it. -/
theorem groupedSchedule_preserves_mass (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain))
    (ω : Outcome domain) (i : Fin n) (lower : Rat)
    (before : ¬CoordinateResolved prior i → lower ≤ (trials i).mass (transcriptCoordinate prior i)) :
    let later := CoordinateRequest.record (groupedSchedule trials target sites prior) prior ω
    ¬CoordinateResolved later i → lower-1/8 ≤ (trials i).mass (transcriptCoordinate later i) := by
  let schedule := groupedSchedule trials target sites prior
  let later := CoordinateRequest.record schedule prior ω
  change ¬CoordinateResolved later i → lower-1/8 ≤ (trials i).mass (transcriptCoordinate later i)
  intro unresolved
  by_cases read : i ∈ sites ∧ ¬CoordinateResolved prior i
  · obtain ⟨isListed,unread⟩ := read
    let req := groupedRequest trials target i
    have there : req ∈ schedule := groupedRequest_mem_schedule trials target sites prior isListed unread
    have exactAt (a : domain i) :
        transcriptCoordinate later i a =
        (observationFiber (requestResponse req.test) (requestResponse req.test (ω i)) a &&
          transcriptCoordinate prior i a) :=
      CoordinateRequest.record_coordinate_at schedule prior ω req there (groupedSchedule_nodup trials target sites prior) a
    have missed : req.test (ω i)=false := by
      by_contra h
      have hit : req.test (ω i)=true := by cases hh : req.test (ω i) <;> simp_all
      apply unresolved
      refine ⟨ω i,fun a allowed => ?_⟩
      have response := (Bool.and_eq_true_iff.mp ((exactAt a).symm.trans allowed)).1
      simp only [observationFiber,requestResponse,hit,if_true,decide_eq_true_eq] at response
      by_cases hit' : req.test a=true
      · rw [if_pos hit'] at response
        exact Option.some.inj response
      · have no : req.test a=false := by cases ha : req.test a <;> simp_all
        simp [no] at response
    have small : ¬(1/8:Rat) ≤ (trials i).mass (target i) := by
      intro big
      simp only [req,groupedRequest,if_pos big,Bool.true_eq_false] at missed
    have exactMass : transcriptCoordinate later i = fun a => !(target i a) && transcriptCoordinate prior i a := by
      funext a
      rw [exactAt a]
      simp only [req,groupedRequest,if_neg small] at missed ⊢
      cases tested : target i a <;> simp [requestResponse,observationFiber,missed,tested]
    have split := (trials i).mass_partition (transcriptCoordinate prior i) (target i)
    have removed := (trials i).mass_mono (a := fun a => target i a && transcriptCoordinate prior i a)
      (b := target i) (fun a hit => (Bool.and_eq_true_iff.mp hit).1)
    have old := before unread
    rw [exactMass]
    linarith only [split,removed,old,lt_of_not_ge small]
  · have away : ∀ req ∈ schedule, req.site ≠ i := by
      intro req listed eq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp listed
      change j=i at eq
      subst j
      exact read (Finset.mem_filter.mp (Finset.mem_toList.mp hj))
    have same := CoordinateRequest.record_coordinate_unchanged schedule prior ω i away
    have unread : ¬CoordinateResolved prior i := fun resolved => by
      apply unresolved
      unfold CoordinateResolved at *
      rwa [same]
    exact (by linarith : lower-1/8≤lower).trans ((before unread).trans_eq (congrArg (trials i).mass same).symm)

theorem groupedRequest_posterior_le (prior : List (CoordinateAnswer domain))
    (positive : TranscriptPositive trials prior) (i : Fin n)
    (lower : 1/2 ≤ (trials i).mass (transcriptCoordinate prior i)) :
    (posterior trials prior positive).mass (fun ω => (groupedRequest trials target i).test (ω i)) ≤
      8*(trials i).mass (target i) := by
  by_cases large : (1/8:ℚ) ≤ (trials i).mass (target i)
  · exact ((posterior trials prior positive).mass_le_one _).trans (by linarith)
  · change (posterior trials prior positive).mass (fun ω =>
      (if (1/8:ℚ) ≤ (trials i).mass (target i) then fun _ => true else target i) (ω i)) ≤ _
    rw [if_neg large,QueryPlan.posterior_coordinate_mass, mass_condition]
    have pos : 0 < (trials i).mass (transcriptCoordinate prior i) := by linarith
    apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ (trials i).mass (target i) :=
        (trials i).mass_mono fun x hit => (Bool.and_eq_true_iff.mp hit).2
      _ ≤ (8*(trials i).mass (target i))*(trials i).mass (transcriptCoordinate prior i) := by
        have mass := (trials i).mass_nonneg (target i)
        nlinarith only [mul_nonneg mass (sub_nonneg.mpr lower),mass]

theorem groupedSchedule_mass_bound (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain)) :
    ((groupedSchedule trials target sites prior).map (fun req => 8*(trials req.site).mass (target req.site))).sum ≤
      8*(∑ i ∈ sites, (trials i).mass (target i)) := by
  simp only [groupedSchedule,List.map_map,Function.comp_def,groupedRequest]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun i _ _ => (trials i).mass_nonneg _)) (by norm_num)

/-- Querying one whole batch costs a constant times its original
proposal mass, independent of the total number of graph vertices. -/
theorem QueryPlan.grouped_pass_budget
    (next : (prior : List (CoordinateAnswer domain)) → TranscriptPositive trials prior → QueryPlan trials prior)
    (sites : Finset (Fin n)) (prior : List (CoordinateAnswer domain))
    (positive : TranscriptPositive trials prior) (ω : Outcome domain) {w : Rat}
    (member : (ω,w) ∈ (independentTrials trials).support) (wpos : 0 < w)
    (consistent : transcriptEvent prior ω = true)
    (lower : ∀ i ∈ sites, ¬CoordinateResolved prior i →
      1/2 ≤ (trials i).mass (transcriptCoordinate prior i)) :
    let schedule := groupedSchedule trials target sites prior
    (QueryPlan.scan next schedule prior positive).hitBudget ω ≤ 8*(∑ i ∈ sites, (trials i).mass (target i)) +
      (next (CoordinateRequest.record schedule prior ω)
        (CoordinateRequest.record_positive trials schedule prior ω member wpos consistent)).hitBudget ω := by
  let schedule := groupedSchedule trials target sites prior
  have cost (req : CoordinateRequest domain) (listed : req ∈ schedule) :
      (posterior trials prior positive).mass (fun ω => req.test (ω req.site)) ≤
        8*(trials req.site).mass (target req.site) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp listed
    obtain ⟨inSites,unread⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
    exact groupedRequest_posterior_le trials target prior positive i (lower i inSites unread)
  have crude := QueryPlan.scan_hitBudget_le next schedule prior positive ω member wpos consistent
    (groupedSchedule_nodup trials target sites prior) (fun req => 8*(trials req.site).mass (target req.site)) cost
  exact crude.trans (add_le_add (groupedSchedule_mass_bound trials target sites prior) le_rfl)

end

end
end WeakTotalColoring.AdaptiveExposure
