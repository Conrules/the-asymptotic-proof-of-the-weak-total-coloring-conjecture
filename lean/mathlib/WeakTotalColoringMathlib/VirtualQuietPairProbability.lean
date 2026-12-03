import WeakTotalColoringMathlib.VirtualQuietPairAggregate
import WeakTotalColoringMathlib.PairedCoordinateMass

namespace WeakTotalColoring.VirtualColoring

open GraphFinsets RealFiniteProbability
open scoped Classical BigOperators

noncomputable section

variable {n D M : Nat} {G : Graph (Fin n)}
    (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (live : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (rate : ∀ x, 1/((crossingHeads G bits x).length : ℝ) ≤ ρ)

local notation "site" => (fun i => FiniteProbability.toReal (rowTrials bits live timePositive i))
local notation "pairSites" => (fun i => independentPair (site i) (site i))
local notation "P" => pairedTrials site

private def drawMark (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (c : Fin (D+1)) (i : Fin n) (a : RawDraw G bits M i) : Prop :=
  drawnColor old bits i a = c

include rate in
private theorem site_mark_le (i : Fin n) (c : Fin (D+1)) :
    (site i).mass (drawMark (M := M) old bits c i) ≤ ρ :=
  (rowTrial_color_mass_le old bits live timePositive i c).trans (rate i)

include rate in
private theorem site_request_le (q : MarkedCell n) (c : Fin (D+1)) (i : Fin n) :
    (site i).mass (quietRequest old bits q c i) ≤ 2*ρ := by
  let reqHead := fun a : RawDraw G bits M i => drawnHead bits i a = q.2
  calc
    _ ≤ (site i).mass (fun a => drawMark old bits c i a ∨ reqHead a) :=
      mass_mono_of_event_imp _ (fun _ h => h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
    _ ≤ (site i).mass (drawMark old bits c i) + (site i).mass reqHead := (site i).mass_or_le _ _
    _ ≤ ρ+ρ := add_le_add (site_mark_le old bits live timePositive rate i c)
      ((rowTrial_head_mass_le bits live timePositive i q.2).trans (rate i))
    _ = _ := by ring

include rate in
private theorem pair_mark_le (i : Fin n) (c : Fin (D+1)) :
    (pairSites i).mass (pairHits (drawMark (M := M) old bits c i)) ≤ 2*ρ := by
  exact (mass_pairHits_le (site i) (drawMark old bits c i)).trans
    (mul_le_mul_of_nonneg_left (site_mark_le old bits live timePositive rate i c) (by norm_num))

include rate in
private theorem pair_request_le (q : MarkedCell n) (c : Fin (D+1)) (i : Fin n) :
    (pairSites i).mass (pairHits (quietRequest old bits q c i)) ≤ 4*ρ := by
  exact ((mass_pairHits_le (site i) (quietRequest old bits q c i)).trans
    (mul_le_mul_of_nonneg_left (site_request_le old bits live timePositive rate q c i) (by norm_num))).trans_eq (by ring)

private theorem pair_events_disjoint_le (i : Fin n) {δ ε : ℝ} (δ0 : 0 ≤ δ)
    (e f : RawDraw G bits M i → Prop) (disjoint : ∀ a, e a → f a → False)
    (left : (site i).mass e ≤ δ) (right : (site i).mass f ≤ ε) :
    (pairSites i).mass (fun a => pairHits e a ∧ pairHits f a) ≤ 2*(δ*ε) := by
  exact (mass_pairHits_both_of_disjoint (site i) e f disjoint).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul left right (mass_nonneg _ _) δ0) (by norm_num))

include ρ0 rate in
private theorem same_site_mark_both_le (i : Fin n) {c d : Fin (D+1)} (different : c ≠ d) :
    (pairSites i).mass (fun a => pairHits (drawMark (M := M) old bits c i) a ∧
      pairHits (drawMark old bits d i) a) ≤ 4*ρ^2 := by
  have bound := pair_events_disjoint_le bits live timePositive i ρ0
    (drawMark old bits c i) (drawMark old bits d i)
    (fun _ a b => different (a.symm.trans b))
    (site_mark_le old bits live timePositive rate i c) (site_mark_le old bits live timePositive rate i d)
  exact bound.trans (by nlinarith only [sq_nonneg ρ])

include ρ0 rate in
private theorem anchors_mass_le (q s : MarkedCell n) {c d : Fin (D+1)} (different : c ≠ d) :
    (P).mass (fun a => quietMark old bits q c a ∧ quietMark old bits s d a) ≤ 4*ρ^2 := by
  by_cases same : q.1 = s.1
  · rcases q with ⟨i,h⟩
    rcases s with ⟨j,k⟩
    dsimp only at same
    subst j
    change (P).mass (fun a => pairHits (drawMark old bits c i) (a i) ∧
      pairHits (drawMark old bits d i) (a i)) ≤ _
    rw [pairedTrials,mass_real_trial_coordinate pairSites (fun a =>
      pairHits (drawMark old bits c i) a ∧ pairHits (drawMark old bits d i) a)]
    exact same_site_mark_both_le old bits live timePositive ρ0 rate i different
  · change (P).mass (fun a => pairHits (drawMark old bits c q.1) (a q.1) ∧
      pairHits (drawMark old bits d s.1) (a s.1)) ≤ _
    rw [pairedTrials,mass_real_trial_coordinates_two pairSites same
      (pairHits (drawMark old bits c q.1)) (pairHits (drawMark old bits d s.1))]
    exact (mul_le_mul (pair_mark_le old bits live timePositive rate q.1 c)
      (pair_mark_le old bits live timePositive rate s.1 d) (mass_nonneg _ _) (by positivity)).trans_eq (by ring)

include ρ0 rate in
private theorem anchors_with_test_le (q s : MarkedCell n) {c d : Fin (D+1)} (different : c ≠ d)
    (i : Fin n) (iq : i ≠ q.1) (is : i ≠ s.1) {τ : ℝ}
    (test : RawDraw G bits M i × RawDraw G bits M i → Prop) (tested : (pairSites i).mass test ≤ τ) :
    (P).mass (fun a => quietMark old bits q c a ∧ quietMark old bits s d a ∧ test (a i)) ≤
      (4*ρ^2)*τ := by
  by_cases same : q.1 = s.1
  · rcases q with ⟨u,h⟩
    rcases s with ⟨v,k⟩
    dsimp only at same
    subst v
    let marks := fun a : RawDraw G bits M u × RawDraw G bits M u =>
      pairHits (drawMark old bits c u) a ∧ pairHits (drawMark old bits d u) a
    calc
      _ = (P).mass (fun a => marks (a u) ∧ test (a i)) :=
        mass_congr_event _ (fun _ => and_assoc.symm)
      _ = (pairSites u).mass marks * (pairSites i).mass test :=
        mass_real_trial_coordinates_two pairSites iq.symm marks test
      _ ≤ _ := mul_le_mul (same_site_mark_both_le old bits live timePositive ρ0 rate u different)
        tested (mass_nonneg _ _) (by positivity)
  · let left := pairHits (drawMark (M := M) old bits c q.1)
    let right := pairHits (drawMark (M := M) old bits d s.1)
    change (P).mass (fun a => left (a q.1) ∧ right (a s.1) ∧ test (a i)) ≤ _
    rw [pairedTrials,mass_real_trial_coordinates_three pairSites same iq.symm is.symm left right test]
    have a := pair_mark_le old bits live timePositive rate q.1 c
    have b := pair_mark_le old bits live timePositive rate s.1 d
    have prod := mul_le_mul b tested (mass_nonneg _ _) (by positivity : 0 ≤ 2*ρ)
    exact (mul_le_mul a prod (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (by positivity)).trans_eq (by ring)

include ρ0 rate in
private theorem direct_left_touch_le (q s : MarkedCell n) {c d : Fin (D+1)}
    (different : c ≠ d) (sources : q.1 ≠ s.1) (heads : q.2 ≠ s.2)
    (qCell : old.HeadCell q.1 c q.2) :
    (P).mass (fun a => quietTouch old bits q c q.1 a ∧ quietTouch old bits s d q.1 a) ≤ 8*ρ^3 := by
  let mk := drawMark (M := M) old bits c q.1
  let request := quietRequest (M := M) old bits s d q.1
  let a := fun p => pairHits mk p ∧ pairHits request p
  let b := pairHits (drawMark (M := M) old bits d s.1)
  have localBound : (pairSites q.1).mass a ≤ 4*ρ^2 := by
    have disjoint : ∀ p, mk p → request p → False :=
      fun p hit => quietMark_raw_disjoint_request old bits q s qCell different heads p hit
    exact (pair_events_disjoint_le bits live timePositive q.1 ρ0 mk request disjoint
      (site_mark_le old bits live timePositive rate q.1 c)
      (site_request_le old bits live timePositive rate s d q.1)).trans_eq (by ring)
  calc
    _ ≤ (P).mass (fun p => a (p q.1) ∧ b (p s.1)) := by
      apply mass_mono_of_event_imp
      intro p h
      exact ⟨⟨h.1.1,h.2.2.resolve_left sources⟩,h.2.1⟩
    _ = (pairSites q.1).mass a * (pairSites s.1).mass b :=
      mass_real_trial_coordinates_two pairSites sources a b
    _ ≤ _ := (mul_le_mul localBound (pair_mark_le old bits live timePositive rate s.1 d)
      (mass_nonneg _ _) (by positivity)).trans_eq (by ring)

include ρ0 rate in
private theorem outside_anchor_touch_le (q s : MarkedCell n) {c d : Fin (D+1)} (different : c ≠ d)
    (i : Fin n) (iq : i ≠ q.1) (is : i ≠ s.1) :
    (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a) ≤ 16*ρ^3 := by
  let test := pairHits (quietRequest (M := M) old bits q c i)
  calc
    _ ≤ (P).mass (fun a => quietMark old bits q c a ∧ quietMark old bits s d a ∧ test (a i)) :=
      mass_mono_of_event_imp _ (fun _ h => ⟨h.1.1,h.2.1,h.1.2.resolve_left iq⟩)
    _ ≤ (4*ρ^2)*(4*ρ) := anchors_with_test_le old bits live timePositive ρ0 rate q s different
      i iq is test (pair_request_le old bits live timePositive rate q c i)
    _ = _ := by ring

include ρ0 rate in
private theorem outside_cross_touch_le (q s : MarkedCell n) {c d : Fin (D+1)} (different : c ≠ d)
    (heads : q.2 ≠ s.2) (i : Fin n) (iq : i ≠ q.1) (is : i ≠ s.1)
    (notCross : i ∉ quietCrossSites old q s c d) :
    (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a) ≤ 32*ρ^4 := by
  let first := quietRequest (M := M) old bits q c i
  let second := quietRequest (M := M) old bits s d i
  let test := fun p => pairHits first p ∧ pairHits second p
  have both : (pairSites i).mass test ≤ 8*ρ^2 := by
    have disjoint : ∀ p, first p → second p → False :=
      fun p a b => notCross (quietRequest_intersection_mem_cross old bits q s different heads i p a b)
    exact (pair_events_disjoint_le bits live timePositive i (show 0 ≤ 2*ρ by positivity) first second disjoint
      (site_request_le old bits live timePositive rate q c i)
      (site_request_le old bits live timePositive rate s d i)).trans_eq (by ring)
  calc
    _ ≤ (P).mass (fun a => quietMark old bits q c a ∧ quietMark old bits s d a ∧ test (a i)) :=
      mass_mono_of_event_imp _ (fun _ h => ⟨h.1.1,h.2.1,h.1.2.resolve_left iq,h.2.2.resolve_left is⟩)
    _ ≤ (4*ρ^2)*(8*ρ^2) := anchors_with_test_le old bits live timePositive ρ0 rate q s different
      i iq is test both
    _ = _ := by ring

private theorem quietTouchPair_mass_zero_outside_scope (q s : MarkedCell n) (c d : Fin (D+1))
    (i : Fin n) (apart : i ≠ q.1) (outside : i ∉ quietRequestScope G q) :
    (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a) = 0 := by
  have impossible : (fun a : QuietPairedDraw G bits M => quietTouch old bits q c i a ∧ quietTouch old bits s d i a) =
      (fun _ => False) := by
    funext a
    apply propext
    apply iff_false_intro
    intro h
    have requested := h.1.2.resolve_left apart
    rcases requested with req | req
    · exact outside (quietRequest_mem_scope old bits q c i (a i).1 req)
    · exact outside (quietRequest_mem_scope old bits q c i (a i).2 req)
  rw [impossible,mass_const,if_false]

private theorem two_sites_card_le (q s : MarkedCell n) : ({q.1,s.1} : Finset (Fin n)).card ≤ 2 := by
  by_cases same : q.1 = s.1
  · simp [same]
  · simp [Finset.card_insert_of_notMem,same]

set_option maxHeartbeats 850000 in
include ρ0 rate in
private theorem exceptional_touch_sum_le (degrees : ∀ i, G.degree i ≤ D) (q s : MarkedCell n)
    {c d : Fin (D+1)} (different : c ≠ d) :
    (∑ i, (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a)) ≤
      8*ρ^2+32*(D:ℝ)*ρ^3 := by
  let direct : Finset (Fin n) := {q.1,s.1}
  let scope := quietRequestScope G q
  have bounds (i : Fin n) :
      (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a) ≤
        (if i ∈ direct then 4*ρ^2 else 0)+(if i ∈ scope then 16*ρ^3 else 0) := by
    by_cases here : i ∈ direct
    · rw [if_pos here]
      exact ((mass_mono_of_event_imp _ (fun _ h => And.intro h.1.1 h.2.1)).trans
        (anchors_mass_le old bits live timePositive ρ0 rate q s different)).trans
        (le_add_of_nonneg_right (by positivity))
    · have iq : i ≠ q.1 := fun eq => here (Finset.mem_insert.mpr (.inl eq))
      have is : i ≠ s.1 := fun eq => here (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq)))
      by_cases reaches : i ∈ scope
      · simpa only [if_neg here, if_pos reaches, zero_add] using
          outside_anchor_touch_le old bits live timePositive ρ0 rate q s different i iq is
      · simp only [if_neg here, if_neg reaches,add_zero,
          quietTouchPair_mass_zero_outside_scope old bits live timePositive q s c d i iq reaches, le_refl]
  calc
    _ ≤ ∑ i : Fin n, ((if i ∈ direct then 4*ρ^2 else 0)+(if i ∈ scope then 16*ρ^3 else 0)) :=
      Finset.sum_le_sum (fun i _ => bounds i)
    _ ≤ (2:ℝ)*(4*ρ^2)+((2*D:Nat):ℝ)*(16*ρ^3) := by
      rw [Finset.sum_add_distrib]
      have directTotal := sum_indicator_card_mul_le direct (4*ρ^2) (by positivity) (two_sites_card_le q s)
      have scopeTotal := sum_indicator_card_mul_le scope (16*ρ^3) (by positivity) (quietRequestScope_card degrees q)
      exact add_le_add directTotal scopeTotal
    _ = _ := by push_cast; ring

set_option maxHeartbeats 850000 in
include ρ0 rate in
private theorem ordinary_touch_sum_le (degrees : ∀ i, G.degree i ≤ D) (q s : MarkedCell n)
    {c d : Fin (D+1)} (different : c ≠ d) (sources : q.1 ≠ s.1) (heads : q.2 ≠ s.2)
    (qCell : old.HeadCell q.1 c q.2) (sCell : old.HeadCell s.1 d s.2) :
    (∑ i, (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a)) ≤
      48*ρ^3+64*(D:ℝ)*ρ^4 := by
  let direct : Finset (Fin n) := {q.1,s.1}
  let cross := quietCrossSites old q s c d
  let scope := quietRequestScope G q
  let bound i := (if i ∈ direct then 8*ρ^3 else 0) + ((if i ∈ cross then 16*ρ^3 else 0) +
    (if i ∈ scope then 32*ρ^4 else 0))
  have bounds (i : Fin n) :
      (P).mass (fun a => quietTouch old bits q c i a ∧ quietTouch old bits s d i a) ≤ bound i := by
    unfold bound
    by_cases here : i ∈ direct
    · rw [if_pos here]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rcases Finset.mem_insert.mp here with eq | hs
      · subst i
        exact direct_left_touch_le old bits live timePositive ρ0 rate q s different sources heads qCell
      · have eq := Finset.mem_singleton.mp hs
        subst i
        simpa only [and_comm] using
          direct_left_touch_le old bits live timePositive ρ0 rate s q different.symm sources.symm heads.symm sCell
    · have iq : i ≠ q.1 := fun eq => here (Finset.mem_insert.mpr (.inl eq))
      have is : i ≠ s.1 := fun eq => here (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq)))
      rw [if_neg here,zero_add]
      by_cases close : i ∈ cross
      · rw [if_pos close]
        exact (outside_anchor_touch_le old bits live timePositive ρ0 rate q s different i iq is).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [if_neg close,zero_add]
        by_cases reaches : i ∈ scope
        · simpa only [if_pos reaches] using
            outside_cross_touch_le old bits live timePositive ρ0 rate q s different heads i iq is close
        · simp only [if_neg reaches,
            quietTouchPair_mass_zero_outside_scope old bits live timePositive q s c d i iq reaches,le_refl]
  calc
    _ ≤ ∑ i : Fin n, bound i := Finset.sum_le_sum (fun i _ => bounds i)
    _ ≤ (2:ℝ)*(8*ρ^3)+((2:ℝ)*(16*ρ^3)+((2*D:Nat):ℝ)*(32*ρ^4)) := by
      unfold bound
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      have directTotal := sum_indicator_card_mul_le direct (8*ρ^3) (by positivity) (two_sites_card_le q s)
      have crossTotal := sum_indicator_card_mul_le cross (16*ρ^3) (by positivity) (quietCrossSites_card old q s c d)
      have scopeTotal := sum_indicator_card_mul_le scope (32*ρ^4) (by positivity) (quietRequestScope_card degrees q)
      exact add_le_add directTotal (add_le_add crossTotal scopeTotal)
    _ = _ := by push_cast; ring

include ρ0 rate in
/-- Sum of probabilities that resampling a coordinate can affect both
distinct quiet-color tests. -/
theorem quietPairInfluence_mass_aggregate (degrees : ∀ i, G.degree i ≤ D) (v : Fin n)
    {c d : Fin (D+1)} (different : c ≠ d) :
    (∑ i, (P).mass (fun a => quietInfluenced old bits v c i a ∧ quietInfluenced old bits v d i a)) ≤
      16*(D:ℝ)*ρ^2+112*(D:ℝ)^2*ρ^3+64*(D:ℝ)^3*ρ^4 := by
  have total := quietTouchPair_mass_aggregate_le old bits P v c d degrees
    (few := 8*ρ^2+32*(D:ℝ)*ρ^3) (many := 48*ρ^3+64*(D:ℝ)*ρ^4)
    (by positivity) (by positivity)
    (fun q _ s _ => exceptional_touch_sum_le old bits live timePositive ρ0 rate degrees q s different)
    (fun q hq s hs source head =>
      ordinary_touch_sum_le old bits live timePositive ρ0 rate degrees q s different source head
        ((mem_quietCells old v c q).mp hq).2 ((mem_quietCells old v d s).mp hs).2)
  exact total.trans_eq (by ring)

include ρ0 rate in
theorem colorQuiet_pair_joint_error (degrees : ∀ i, G.degree i ≤ D) (v : Fin n)
    {c d : Fin (D+1)} (different : c ≠ d) :
    jointError bits live timePositive (neighborColorQuiet old bits v c) (neighborColorQuiet old bits v d) ≤
      16*(D:ℝ)*ρ^2+112*(D:ℝ)^2*ρ^3+64*(D:ℝ)^3*ρ^4 := by
  have cov := mass_covariance_le_pair_influence site (neighborColorQuiet old bits v c)
    (neighborColorQuiet old bits v d) (fun i a => quietInfluenced old bits v c i a ∧ quietInfluenced old bits v d i a)
    (fun i s a _ first second => ⟨quiet_first_pair_influence old bits v c i a first,
      quiet_second_pair_influence old bits v d i a s second⟩)
  exact cov.trans (quietPairInfluence_mass_aggregate old bits live timePositive ρ0 rate degrees v different)

theorem colorQuiet_pair_covariance_bound (regular : G.Regular D) {E : ℝ}
    (balance : CutBalance old bits E) (degree : 0 < D) (slack : E ≤ (D : ℝ)/4) (v : Fin n)
    {c d : Fin (D+1)} (different : c ≠ d) :
    jointError bits live timePositive (neighborColorQuiet old bits v c) (neighborColorQuiet old bits v d) ≤
      23808/(D:ℝ) := by
  have d0 : 0 < (D : ℝ) := by exact_mod_cast degree
  have h := colorQuiet_pair_joint_error old bits live timePositive
    (by positivity : 0 ≤ 4/(D:ℝ)) (fun x => (reciprocal_palette_bounds d0 slack (balance.crossing x)).2.1)
    (fun x => (regular x).le) v different
  exact h.trans_eq (by field_simp; ring)

end

end WeakTotalColoring.VirtualColoring
