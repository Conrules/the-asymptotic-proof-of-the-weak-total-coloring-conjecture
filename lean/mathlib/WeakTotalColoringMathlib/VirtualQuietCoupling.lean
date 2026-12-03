import WeakTotalColoringMathlib.VirtualCoupledBlockers
import WeakTotalColoringMathlib.VirtualAuxiliaryInfluence

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)

/-- No retained neighboring proposal uses the tested color. -/
def neighborColorQuiet (v : Fin n) (c : Fin (D+1)) (raw : (w : Fin n) → RawDraw G bits M w) : Prop :=
  ∀ w, G.Adj v w → retainedAt old bits raw w → drawnColor old bits w (raw w) ≠ c

variable {x : Fin n} (a : RawDraw G bits M x) (c : Fin (D+1))

private def crossAt (w : Fin n) (b : RawDraw G bits M w) : Prop :=
  drawnColor old bits w b = c ∧ drawnHead bits w b = drawnHead bits x a

private def quietCandidate (w : Fin n) (b : RawDraw G bits M w) : Prop :=
  drawnColor old bits w b = c ∧ drawnHead bits w b ≠ drawnHead bits x a

private def crossSites : Finset (Fin n) :=
  (Finset.univ.erase x).filter (fun w => ∃ b : RawDraw G bits M w, crossAt old bits a c w b)

private def quietNominations (w : Fin n) : Finset (RawDraw G bits M w) :=
  Finset.univ.filter (quietCandidate old bits a c w)

private theorem quietCandidate_not_blocked (color : drawnColor old bits x a ≠ c) {w : Fin n}
    (b : RawDraw G bits M w) (good : quietCandidate old bits a c w b) :
    ¬ blocksDraw old bits x w a b := fun h =>
  h.1.elim (fun h => color (h.2.symm.trans good.1)) good.2

private theorem crossSites_card_le_one : (crossSites old bits a c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨b,bc,bh⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨d,dc,dh⟩ := (Finset.mem_filter.mp hv).2
  have first : old.HeadCell u c (drawnHead bits x a) := by simpa only [bc,bh] using drawnCell old bits u b
  have second : old.HeadCell v c (drawnHead bits x a) := by simpa only [dc,dh] using drawnCell old bits v d
  exact old.headCell_unique_row first second

variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)
  (positive : ∀ w, 0 < (rowTrials bits nonempty timePositive w).mass (nominationTest old bits a w))
  {ρ : ℝ} (small : 2*ρ ≤ 1/2) (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ)

local notation "trial" => rowTrials bits nonempty timePositive
local notation "paired" => nominationCouplingTrials old bits nonempty timePositive a positive
local notation "Q" => FiniteProbability.toReal (nominationCoupling old bits nonempty timePositive a positive)

private abbrev PairSample (G : Graph (Fin n)) (bits : Fin n → Bool) (M : ℕ) :=
  (w : Fin n) → CoupledDraw G bits M w

local notation "RawPair" => PairSample G bits M

private def crossesHead (ω : RawPair) : Prop :=
  ∃ w ∈ crossSites old bits a c, crossAt old bits a c w (ω w).1 ∨ crossAt old bits a c w (ω w).2

private def insertsCandidate (v : Fin n) (ω : RawPair) : Prop :=
  ∃ w ∈ (neighbors G v).erase x, ¬ quietCandidate old bits a c w (ω w).1 ∧ quietCandidate old bits a c w (ω w).2

private def changesBlocker (v : Fin n) (ω : RawPair) : Prop :=
  ∃ w ∈ (neighbors G v).erase x, ∃ b ∈ quietNominations old bits a c w, (ω w).1 = b ∧
    ∃ t ∈ Finset.univ.erase w, ¬ (blocksDraw old bits w t b (ω t).1 ↔ blocksDraw old bits w t b (ω t).2)

include small marginal in
private theorem crossesHead_mass_le (ρ0 : 0 ≤ ρ) :
    (Q).mass (crossesHead old bits a c) ≤ 3*ρ := by
  refine ((Q).mass_exists_finset_le (crossSites old bits a c) _).trans ?_
  calc
    _ ≤ ∑ _ ∈ crossSites old bits a c, 3*ρ := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have ne := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
      have one : (trial w).toReal.mass (crossAt old bits a c w) ≤ ρ :=
        ((trial w).toReal.mass_mono_of_event_imp (fun _ h => h.1)).trans
          ((rowTrial_color_mass_le old bits nonempty timePositive w c).trans (marginal w))
      rw [nominationCoupling,independentTrials_real_mass_coordinate paired w
        (fun z => crossAt old bits a c w z.1 ∨ crossAt old bits a c w z.2)]
      refine ((paired w).toReal.mass_or_le _ _).trans ?_
      rw [nominationCouplingTrials_first_mass]
      have second := (nominationCouplingTrials_second_mass_le old bits nonempty timePositive a positive
        small marginal ne (crossAt old bits a c w)).trans (mul_le_mul_of_nonneg_left one (by norm_num))
      linarith only [one,second]
    _ = ((crossSites old bits a c).card : ℝ)*(3*ρ) := by simp
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast crossSites_card_le_one old bits a c : ((crossSites old bits a c).card : ℝ) ≤ 1)
        (by positivity : 0 ≤ 3*ρ)

private theorem neighborRows_card_le (v : Fin n) (degrees : ∀ w, G.degree w ≤ D) :
    ((neighbors G v).erase x).card ≤ D := by
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans ((neighbors_card G v).trans_le (degrees v))

include small marginal in
private theorem insertsCandidate_mass_le (v : Fin n) (degrees : ∀ w, G.degree w ≤ D) (ρ0 : 0 ≤ ρ) :
    (Q).mass (insertsCandidate old bits a c v) ≤ 4*(D:ℝ)*ρ^2 := by
  refine ((Q).mass_exists_finset_le ((neighbors G v).erase x) _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (neighbors G v).erase x, 4*ρ^2 := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have ne := (Finset.mem_erase.mp hw).1
      have good : (trial w).toReal.mass (quietCandidate old bits a c w) ≤ ρ :=
        ((trial w).toReal.mass_mono_of_event_imp (fun _ h => h.1)).trans
          ((rowTrial_color_mass_le old bits nonempty timePositive w c).trans (marginal w))
      rw [nominationCoupling,independentTrials_real_mass_coordinate paired w
        (fun z => ¬ quietCandidate old bits a c w z.1 ∧ quietCandidate old bits a c w z.2)]
      refine (nominationCouplingTrials_insert_le old bits nonempty timePositive a positive
        small marginal ne (quietCandidate old bits a c w)).trans ?_
      calc
        _ ≤ (2*ρ)*(2*ρ) := mul_le_mul
          (blocker_probability_le old bits nonempty timePositive ne a (marginal w))
            (mul_le_mul_of_nonneg_left good (by norm_num))
            (mul_nonneg (by norm_num) (mass_interval (trial w).toReal _).1) (by positivity)
        _ = _ := by ring
    _ = (((neighbors G v).erase x).card : ℝ)*(4*ρ^2) := by simp
    _ ≤ (D:ℝ)*(4*ρ^2) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast neighborRows_card_le v degrees (x := x)) (by positivity)
    _ = _ := by ring

include marginal in
private theorem quietNominations_weight_le (w : Fin n) :
    (∑ b ∈ quietNominations old bits a c w, nominationWeight bits nonempty timePositive b) ≤ ρ := by
  have weightEq : (∑ b ∈ quietNominations old bits a c w, nominationWeight bits nonempty timePositive b) =
      (trial w).toReal.mass (quietCandidate old bits a c w) := by
    refine Eq.trans ?_ ((trial w).toReal.mass_eq_sum_by_value id (quietNominations old bits a c w)
      (quietCandidate old bits a c w) (fun b h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).symm
    apply Finset.sum_congr rfl
    intro b hb
    have good := (Finset.mem_filter.mp hb).2
    apply congrArg (trial w).toReal.mass
    funext z
    exact propext ⟨fun eq => ⟨eq,eq.symm ▸ good⟩,And.left⟩
  exact weightEq.le.trans (((trial w).toReal.mass_mono_of_event_imp (fun _ h => h.1)).trans
    ((rowTrial_color_mass_le old bits nonempty timePositive w c).trans (marginal w)))

include small marginal in
private theorem changesBlocker_mass_le (v : Fin n) (degrees : ∀ w, G.degree w ≤ D) (ρ0 : 0 ≤ ρ)
    (color : drawnColor old bits x a ≠ c) :
    (Q).mass (changesBlocker old bits a c v) ≤ (D:ℝ)*ρ*(4*ρ+16*(D:ℝ)*ρ^2) := by
  refine ((Q).mass_exists_finset_le ((neighbors G v).erase x) _).trans ?_
  let bound := 4*ρ+16*(D:ℝ)*ρ^2
  have hBound : 0 ≤ bound := by dsimp [bound]; positivity
  calc
    _ ≤ ∑ _ ∈ (neighbors G v).erase x, ρ*bound := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      let event (b : RawDraw G bits M w) (t : Fin n) (z : CoupledDraw G bits M t) :=
        ¬ (blocksDraw old bits w t b z.1 ↔ blocksDraw old bits w t b z.2)
      refine ((Q).mass_exists_finset_le (quietNominations old bits a c w) _).trans ?_
      calc
        _ ≤ ∑ b ∈ quietNominations old bits a c w, nominationWeight bits nonempty timePositive b * bound := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          have good := (Finset.mem_filter.mp hb).2
          have reduce : (fun ω : RawPair => (ω w).1 = b ∧ ∃ t ∈ Finset.univ.erase w, event b t (ω t)) =
              fun ω => ∃ t ∈ Finset.univ.erase w, (ω w).1 = b ∧ event b t (ω t) := by
            funext ω
            apply propext
            constructor
            · rintro ⟨e,t,ht,h⟩
              exact ⟨t,ht,e,h⟩
            · rintro ⟨t,ht,e,h⟩
              exact ⟨e,t,ht,h⟩
          rw [reduce]
          refine ((Q).mass_exists_finset_le (Finset.univ.erase w) _).trans ?_
          calc
            _ = ∑ t ∈ Finset.univ.erase w, nominationWeight bits nonempty timePositive b *
                (paired t).toReal.mass (event b t) := by
              apply Finset.sum_congr rfl
              intro t ht
              rw [nominationCoupling, mass_two_trial_coordinates paired (Finset.mem_erase.mp ht).1.symm
                (fun z => z.1 = b) (event b t),
                nominationCouplingTrials_first_mass old bits nonempty timePositive a positive w (fun z => z = b)]
              rfl
            _ ≤ _ := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (nominationCoupling_blocker_disagreement_sum old bits nonempty timePositive a positive
                  small marginal b (fun e => color (e.trans good.1)) good.2.symm degrees ρ0)
                    (mass_interval (trial w).toReal _).1
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (quietNominations_weight_le old bits a c nonempty timePositive marginal w) hBound
    _ = (((neighbors G v).erase x).card : ℝ)*(ρ*bound) := by simp
    _ ≤ (D:ℝ)*(ρ*bound) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast neighborRows_card_le v degrees (x := x)) (mul_nonneg ρ0 hBound)
    _ = _ := by dsimp [bound]; ring

private theorem quiet_agrees_off_coupling_errors (v : Fin n) (ω : RawPair)
    (color : drawnColor old bits x a ≠ c)
    (valid : ∀ w, nominationTest old bits a w (ω w).2 = true ∧
      (nominationTest old bits a w (ω w).1 = true → (ω w).2 = (ω w).1))
    (noRoot : drawnColor old bits x (ω x).1 ≠ c)
    (noCross : ¬ crossesHead old bits a c ω)
    (noInsert : ¬ insertsCandidate old bits a c v ω)
    (noBlock : ¬ changesBlocker old bits a c v ω) :
    neighborColorQuiet old bits v c (fun w => (ω w).1) ↔
      neighborColorQuiet old bits v c (fun w => (ω w).2) := by
  have common (w : Fin n) (edge : G.Adj v w) :
      (retainedAt old bits (fun t => (ω t).1) w ∧ drawnColor old bits w (ω w).1 = c) ↔
        (retainedAt old bits (fun t => (ω t).2) w ∧ drawnColor old bits w (ω w).2 = c) := by
    by_cases root : w = x
    · subst w
      have fixed := (nominationTest_root_true old bits a (ω x).2).mp (valid x).1
      simp only [noRoot,fixed,color,and_false]
    · have neighbor : w ∈ (neighbors G v).erase x :=
        Finset.mem_erase.mpr ⟨root,(mem_neighbors G v w).mpr edge⟩
      have firstGood (first : drawnColor old bits w (ω w).1 = c) : quietCandidate old bits a c w (ω w).1 := by
        refine ⟨first,fun head => noCross ?_⟩
        have h : crossAt old bits a c w (ω w).1 := ⟨first,head⟩
        exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨root,Finset.mem_univ _⟩,_,h⟩,Or.inl h⟩
      have secondGood (second : drawnColor old bits w (ω w).2 = c) : quietCandidate old bits a c w (ω w).2 := by
        refine ⟨second,fun head => noCross ?_⟩
        have h : crossAt old bits a c w (ω w).2 := ⟨second,head⟩
        exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨root,Finset.mem_univ _⟩,_,h⟩,Or.inr h⟩
      have copy (good : quietCandidate old bits a c w (ω w).1) : (ω w).2 = (ω w).1 := by
        apply (valid w).2
        have pass := quietCandidate_not_blocked old bits a c color (ω w).1 good
        cases test : nominationTest old bits a w (ω w).1
        · exact (pass ((nominationTest_false_iff_blocked old bits a root (ω w).1).mp test)).elim
        · rfl
      have live (good : quietCandidate old bits a c w (ω w).1) :
          retainedAt old bits (fun t => (ω t).1) w ↔ retainedAt old bits (fun t => (ω t).2) w := by
        rw [retainedAt_iff_no_blockDraw,retainedAt_iff_no_blockDraw]
        apply forall_congr'
        intro t
        rw [copy good]
        by_cases same : t = w
        · subst t
          rw [copy good]
        · apply not_congr
          apply Classical.byContradiction
          intro diff
          exact noBlock ⟨w,neighbor,(ω w).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩,rfl,
            t,Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩,diff⟩
      constructor
      · rintro ⟨keep,hit⟩
        have g := firstGood hit
        exact ⟨(live g).mp keep,by rwa [copy g]⟩
      · rintro ⟨keep,hit⟩
        have g : quietCandidate old bits a c w (ω w).1 :=
          Classical.byContradiction (fun h => noInsert ⟨w,neighbor,h,secondGood hit⟩)
        exact ⟨(live g).mpr keep,g.1⟩
  constructor
  · intro quiet w edge keep hit
    have prior := (common w edge).mpr ⟨keep,hit⟩
    exact quiet w edge prior.1 prior.2
  · intro quiet w edge keep hit
    have next := (common w edge).mp ⟨keep,hit⟩
    exact quiet w edge next.1 next.2

include small marginal in
/-- A live nomination of a different color perturbs the probability of
the neighbor-color event by a sum of the four coupling error bounds. -/
theorem nominationCoupling_colorQuiet_disagreement_le (v : Fin n) (degrees : ∀ w, G.degree w ≤ D) (ρ0 : 0 ≤ ρ)
    (color : drawnColor old bits x a ≠ c) :
    (Q).mass (fun ω => ¬ (neighborColorQuiet old bits v c (fun w => (ω w).2) ↔
      neighborColorQuiet old bits v c (fun w => (ω w).1))) ≤
        4*ρ+4*(D:ℝ)*ρ^2+(D:ℝ)*ρ*(4*ρ+16*(D:ℝ)*ρ^2) := by
  let first (ω : RawPair) := neighborColorQuiet old bits v c (fun w => (ω w).1)
  let second (ω : RawPair) := neighborColorQuiet old bits v c (fun w => (ω w).2)
  let root (ω : RawPair) := drawnColor old bits x (ω x).1 = c
  let cross := crossesHead old bits a c
  let inserted := insertsCandidate old bits a c v
  let blocker := changesBlocker old bits a c v
  have rootBound : (Q).mass root ≤ ρ := by
    dsimp only [root]
    rw [nominationCoupling,independentTrials_real_mass_coordinate paired x (fun z => drawnColor old bits x z.1 = c),
      nominationCouplingTrials_first_mass old bits nonempty timePositive a positive x (fun z => drawnColor old bits x z = c)]
    exact (rowTrial_color_mass_le old bits nonempty timePositive x c).trans (marginal x)
  have errors : (Q).mass (fun ω => ¬ (second ω ↔ first ω)) ≤
      (Q).mass (fun ω => ((root ω ∨ cross ω) ∨ inserted ω) ∨ blocker ω) := by
    apply RealFiniteProbability.mass_mono_of_almostSure
    refine (nominationCoupling_almostSure old bits nonempty timePositive a positive).mono ?_
    intro ω valid diff
    apply Classical.byContradiction
    intro noError
    apply diff
    exact (quiet_agrees_off_coupling_errors old bits a c v ω color valid
      (fun h => noError (Or.inl (Or.inl (Or.inl h))))
      (fun h => noError (Or.inl (Or.inl (Or.inr h))))
      (fun h => noError (Or.inl (Or.inr h)))
      (fun h => noError (Or.inr h))).symm
  have split := ((Q).mass_or_le (fun ω => (root ω ∨ cross ω) ∨ inserted ω) blocker).trans
    (add_le_add_left (((Q).mass_or_le (fun ω => root ω ∨ cross ω) inserted).trans
      (add_le_add_left ((Q).mass_or_le root cross) _)) _)
  have firstErrors := crossesHead_mass_le old bits a c nonempty timePositive positive small marginal ρ0
  have secondErrors := insertsCandidate_mass_le old bits a c nonempty timePositive positive small marginal v degrees ρ0
  have thirdErrors := changesBlocker_mass_le old bits a c nonempty timePositive positive small marginal v degrees ρ0 color
  change (Q).mass (fun ω => ¬ (second ω ↔ first ω)) ≤ _
  dsimp only [cross,inserted,blocker] at split
  linarith only [errors,split,rootBound,firstErrors,secondErrors,thirdErrors]

/-- For any observable, a coupling disagreement bound gives its
joint-probability error against a fixed live nomination. -/
theorem liveNomination_joint_error_of_coupling (event : ((w : Fin n) → RawDraw G bits M w) → Prop)
    (δ : ℝ) (error : (Q).mass (fun ω => ¬ (event (fun w => (ω w).2) ↔ event (fun w => (ω w).1))) ≤ δ) :
    |(proposalLaw bits nonempty timePositive).mass (fun ω => event ω ∧ liveNomination old bits a ω) -
      (proposalLaw bits nonempty timePositive).mass event *
        (proposalLaw bits nonempty timePositive).mass (liveNomination old bits a)| ≤
      (proposalLaw bits nonempty timePositive).mass (liveNomination old bits a)*δ := by
  rw [show (fun ω => event ω ∧ liveNomination old bits a ω) =
      (fun ω => liveNomination old bits a ω ∧ event ω) by funext ω; exact propext and_comm]
  rw [nominationCoupling_second_mass old bits nonempty timePositive a positive event]
  rw [mul_comm ((proposalLaw bits nonempty timePositive).mass event),← mul_sub,abs_mul,
    abs_of_nonneg (mass_interval (proposalLaw bits nonempty timePositive) _).1]
  apply mul_le_mul_of_nonneg_left _ (mass_interval (proposalLaw bits nonempty timePositive) _).1
  rw [← nominationCoupling_first_mass old bits nonempty timePositive a positive event]
  exact (VirtualAuxiliary.mass_abs_sub_le_of_agreement (Q) _ _ _ (fun _ h => Classical.byContradiction h)).trans error

end
end WeakTotalColoring.VirtualColoring
