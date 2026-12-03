import WeakTotalColoringMathlib.SparseStartupMeans
import WeakTotalColoringMathlib.SparseStartupNeutralFactors
import WeakTotalColoringMathlib.IndependentWeightedTail

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets
set_option maxHeartbeats 600000

universe u
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)

theorem expectation_filter_card {Ω I : Type*} (Q : RealFiniteProbability Ω)
    (sites : Finset I) (event : I → Ω → Prop) (decider : ∀ i ω, Decidable (event i ω)) :
    Q.expectation (fun ω => ((@Finset.filter I (fun i => event i ω) (fun i => decider i ω) sites).card : ℝ)) =
      ∑ i ∈ sites, Q.mass (event i) := by
  have pointwise (ω : Ω) : ((@Finset.filter I (fun i => event i ω) (fun i => decider i ω) sites).card : ℝ) =
      ∑ i ∈ sites, @ite ℝ (event i ω) (decider i ω) 1 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [pointwise, RealFiniteProbability.expectation_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Q.expectation
  funext ω
  by_cases h : event i ω <;> simp [RealFiniteProbability.mass,h]

/-- All old cells in a row whose head is on the opposite side of the cut. -/
def crossingOptionSites (x : Fin n) : Finset (Fin (D+1) × Fin n) :=
  Finset.univ.filter fun e => old.HeadCell x e.1 e.2 ∧ bits x ≠ bits e.2

theorem mem_crossingOptionSites (x : Fin n) (e : Fin (D+1) × Fin n) :
    e ∈ crossingOptionSites old bits x ↔ old.HeadCell x e.1 e.2 ∧ bits x ≠ bits e.2 := by
  simp [crossingOptionSites]

theorem crossingOptionSites_card (x : Fin n) :
    (crossingOptionSites old bits x).card = (crossingHeads G bits x).length := by
  have inj : Set.InjOn Prod.snd (crossingOptionSites old bits x : Set (Fin (D+1) × Fin n)) := by
    rintro ⟨c,y⟩ he ⟨d,z⟩ hf (rfl : y = z)
    obtain ⟨⟨h,one⟩,_⟩ := (mem_crossingOptionSites old bits x (c,y)).mp he
    obtain ⟨⟨_,two⟩,_⟩ := (mem_crossingOptionSites old bits x (d,y)).mp hf
    exact Prod.ext (one.symm.trans two) rfl
  have eq : (crossingOptionSites old bits x).image Prod.snd =
      (crossingHeads G bits x).toFinset := by
    ext y
    rw [Finset.mem_image,List.mem_toFinset,mem_crossingHeads]
    constructor
    · rintro ⟨⟨c,z⟩,h,rfl⟩
      obtain ⟨⟨edge,_⟩,cross⟩ := (mem_crossingOptionSites old bits x (c,z)).mp h
      exact ⟨edge,cross⟩
    · rintro ⟨edge,cross⟩
      exact ⟨(old.color x y edge,y),(mem_crossingOptionSites old bits x _).mpr
        ⟨⟨edge,rfl⟩,cross⟩,rfl⟩
  rw [← Finset.card_image_of_injOn inj,eq,List.toFinset_card_of_nodup (crossingHeads_nodup bits x)]

/-- Crossing cells usable by the extra-option rule. -/
def extraOptionSites (x : Fin n) : Finset (Fin (D+1) × Fin n) :=
  (crossingOptionSites old bits x).filter fun e => ∃ b, owner e.2 = some b

/-- A neutral neighbor can remove its missing color only if that
color's unique old head is on the opposite side of the cut. -/
def neutralOptionSites (x : Fin n) : Finset (Fin n × Fin n) :=
  ((neighbors G x) ×ˢ (Finset.univ : Finset (Fin n))).filter fun e =>
    old.HeadCell x (missing e.1) e.2 ∧ bits x ≠ bits e.2

theorem neutralOptionSites_card (x : Fin n) :
    (neutralOptionSites old missing bits x).card =
      ((ColorCut.cutNeighbors G x).filter (fun u =>
        decide (∃ y, old.HeadCell x (missing u) y ∧ bits x ≠ bits y))).length := by
  let sites := (ColorCut.cutNeighbors G x).filter (fun u =>
    decide (∃ y, old.HeadCell x (missing u) y ∧ bits x ≠ bits y))
  have inj : Set.InjOn Prod.fst (neutralOptionSites old missing bits x : Set (Fin n × Fin n)) := by
    rintro ⟨u,y⟩ he ⟨_,z⟩ hf (rfl : u = _)
    exact Prod.ext rfl (old.headCell_unique_head (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp hf).2.1)
  have image : (neutralOptionSites old missing bits x).image Prod.fst = sites.toFinset := by
    ext u
    rw [Finset.mem_image,List.mem_toFinset]
    change _ ↔ u ∈ (ColorCut.cutNeighbors G x).filter _
    rw [List.mem_filter,ColorCut.mem_cutNeighbors]
    constructor
    · rintro ⟨⟨v,y⟩,listed,rfl⟩
      obtain ⟨near,cell,cross⟩ := Finset.mem_filter.mp listed
      exact ⟨(mem_neighbors G x v).mp (Finset.mem_product.mp near).1,decide_eq_true ⟨y,cell,cross⟩⟩
    · rintro ⟨near,cross⟩
      obtain ⟨y,cell,cut⟩ := of_decide_eq_true cross
      exact ⟨(u,y),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem_neighbors G x u).mpr near,Finset.mem_univ _⟩,cell,cut⟩,rfl⟩
  have nodup : sites.Nodup := (G.vertices_nodup.filter _).filter _
  rw [← Finset.card_image_of_injOn inj,image,List.toFinset_card_of_nodup nodup]

variable (Q : RealFiniteProbability (OptionSample G bits D M P))

theorem ordinaryOptions_expectation_eq (x : Fin n) :
    Q.expectation (fun ω => ((ordinaryOptions old R bits owner ω x).card : ℝ)) =
      ∑ e ∈ crossingOptionSites old bits x,
        Q.mass (fun ω => headEmpty old bits e.2 ω ∧ colorQuiet old bits x e.1 ω) := by
  have eq (ω : OptionSample G bits D M P) :
      ordinaryOptions old R bits owner ω x =
        (crossingOptionSites old bits x).filter fun e =>
          headEmpty old bits e.2 ω ∧ colorQuiet old bits x e.1 ω := by
    ext e
    rw [ordinaryOptions_mem,Finset.mem_filter,mem_crossingOptionSites]
    unfold headEmpty colorQuiet
    tauto
  simp only [eq]
  exact expectation_filter_card Q (crossingOptionSites old bits x)
    (fun e ω => headEmpty old bits e.2 ω ∧ colorQuiet old bits x e.1 ω) _

theorem extraOptions_expectation_eq (x : Fin n) (heavy : (R.heavyBlocks x).Nonempty) :
    Q.expectation (fun ω => ((extraOptions old R bits owner ω x).card : ℝ)) =
      ∑ e ∈ extraOptionSites old bits owner x,
        Q.mass (fun ω => WithinBlockRequest old bits owner ω e.2 ∧
          colorQuiet old bits x e.1 ω ∧ (ω x).2.2 e.1 = true) := by
  have eq (ω : OptionSample G bits D M P) :
      extraOptions old R bits owner ω x =
        (extraOptionSites old bits owner x).filter fun e =>
          WithinBlockRequest old bits owner ω e.2 ∧ colorQuiet old bits x e.1 ω ∧ (ω x).2.2 e.1 = true := by
    ext e
    rw [extraOptions_mem,Finset.mem_filter,extraOptionSites,Finset.mem_filter,mem_crossingOptionSites]
    simp only [ExtraOption,heavy,true_and,colorQuiet]
    constructor
    · rintro ⟨cell,cross,quiet,block,coin⟩
      obtain ⟨b,u,head,source,requested,retained⟩ := block
      exact ⟨⟨⟨cell,cross⟩,b,head⟩,⟨b,u,head,source,requested,retained⟩,quiet,coin⟩
    · rintro ⟨⟨⟨cell,cross⟩,_⟩,block,quiet,coin⟩
      exact ⟨cell,cross,quiet,block,coin⟩
  simp only [eq]
  exact expectation_filter_card Q (extraOptionSites old bits owner x)
    (fun e ω => WithinBlockRequest old bits owner ω e.2 ∧ colorQuiet old bits x e.1 ω ∧ (ω x).2.2 e.1 = true) _

/-- For ordinary options it suffices to retain the empty-head test
when charging the losses caused by neutral neighbors. -/
def ordinaryNeutralCharge (x : Fin n) (ω : OptionSample G bits D M P) : Nat :=
  ((neutralOptionSites old missing bits x).filter fun e =>
    neutralUsed old R missing bits e.1 ω ∧ headEmpty old bits e.2 ω).card

theorem ordinaryNeutralCharge_expectation_eq (x : Fin n) :
    Q.expectation (fun ω => (ordinaryNeutralCharge old R missing bits x ω : ℝ)) =
      ∑ e ∈ neutralOptionSites old missing bits x,
        Q.mass (fun ω => neutralUsed old R missing bits e.1 ω ∧ headEmpty old bits e.2 ω) := by
  unfold ordinaryNeutralCharge
  exact expectation_filter_card Q (neutralOptionSites old missing bits x)
    (fun e ω => neutralUsed old R missing bits e.1 ω ∧ headEmpty old bits e.2 ω) _

theorem ordinaryNeutralBlockers_le_charge (x : Fin n) (ω : OptionSample G bits D M P) :
    (neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card ≤
      ordinaryNeutralCharge old R missing bits x ω := by
  let charged := (neutralOptionSites old missing bits x).filter fun e =>
    neutralUsed old R missing bits e.1 ω ∧ headEmpty old bits e.2 ω
  have cover : neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x) ⊆
      charged.image Prod.fst := by
    intro u hu
    obtain ⟨near,neutral,y,option⟩ := Finset.mem_filter.mp hu
    obtain ⟨cell,cross,_,free⟩ := (ordinaryOptions_mem old R bits owner ω x (missing u,y)).mp option
    exact Finset.mem_image.mpr ⟨(u,y),Finset.mem_filter.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨near,Finset.mem_univ _⟩,cell,cross⟩,neutral,free⟩,rfl⟩
  exact (Finset.card_le_card cover).trans Finset.card_image_le

theorem ordinaryNeutralBlockers_expectation_le (x : Fin n) :
    Q.expectation (fun ω => ((neutralBlockers old R missing bits ω x (ordinaryOptions old R bits owner ω x)).card : ℝ)) ≤
      ∑ e ∈ neutralOptionSites old missing bits x,
        Q.mass (fun ω => neutralUsed old R missing bits e.1 ω ∧ headEmpty old bits e.2 ω) := by
  rw [← ordinaryNeutralCharge_expectation_eq old R missing bits Q x]
  apply Q.expectation_mono_of_almostSure
  intro row _ _
  exact_mod_cast ordinaryNeutralBlockers_le_charge old R missing bits owner x row.1

/-- For extra options, neutral loss can be charged using the retained
extra coin and neutral assignment alone. -/
def extraNeutralCharge (x : Fin n) (ω : OptionSample G bits D M P) : Nat :=
  ((neighbors G x).filter fun u =>
    neutralUsed old R missing bits u ω ∧ (ω x).2.2 (missing u) = true).card

theorem extraNeutralCharge_expectation_eq (x : Fin n) :
    Q.expectation (fun ω => (extraNeutralCharge old R missing bits x ω : ℝ)) =
      ∑ u ∈ neighbors G x,
        Q.mass (fun ω => neutralUsed old R missing bits u ω ∧ (ω x).2.2 (missing u) = true) := by
  unfold extraNeutralCharge
  exact expectation_filter_card Q (neighbors G x)
    (fun u ω => neutralUsed old R missing bits u ω ∧ (ω x).2.2 (missing u) = true) _

theorem extraNeutralBlockers_le_charge (x : Fin n) (ω : OptionSample G bits D M P) :
    (neutralBlockers old R missing bits ω x (extraOptions old R bits owner ω x)).card ≤
      extraNeutralCharge old R missing bits x ω := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨near,neutral,y,option⟩ := Finset.mem_filter.mp hu
  have coin := ((extraOptions_mem old R bits owner ω x (missing u,y)).mp option).2.2.2.2.2
  exact Finset.mem_filter.mpr ⟨near,neutral,coin⟩

open NarrowCells

variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
    (timePositive : 0 < M) (priorityPositive : 0 < P)
    (rate : Fin n → Rat) (rate0 : ∀ x, 0 ≤ rate x) (rate1 : ∀ x, rate x ≤ 1)
    (target : Rat) (target0 : 0 ≤ target)

local notation "extras" => extraOptionTrials (D := D) rate rate0 rate1
local notation "fullLaw" => independentTrials
  (startupTrials old R missing bits nonempty timePositive priorityPositive extras target target0)
local notation "rawLaw" => independentTrials (rowTrials bits nonempty timePositive)

private theorem real_mass_decide {Ω : Type*} (law : FiniteProbability Ω) (event : Ω → Prop) :
    law.toReal.mass event = (law.mass (fun ω => decide (event ω)) : ℝ) := by
  rw [← mass_toReal]
  congr 1
  funext ω
  exact decide_eq_true_eq.symm

/-- The raw test for an extra option before its independent coin. -/
def extraRawTest (x : Fin n) (e : Fin (D+1) × Fin n)
    (raw : (u : Fin n) → RawDraw G bits M u) : Prop :=
  (∃ b u, owner e.2 = some b ∧ owner u = some b ∧
    drawnHead bits u (raw u) = e.2 ∧ retainedAt old bits raw u) ∧
  ∀ z, G.Adj x z → retainedAt old bits raw z → drawnColor old bits z (raw z) ≠ e.1

theorem extraOption_joint_mass (x : Fin n) (e : Fin (D+1) × Fin n) :
    (fullLaw).toReal.mass (fun ω => WithinBlockRequest old bits owner ω e.2 ∧
      colorQuiet old bits x e.1 ω ∧ (ω x).2.2 e.1 = true) =
      (rate x : ℝ) * (rawLaw).toReal.mass (extraRawTest old bits owner x e) := by
  let coin (e' : Fin n → Fin (D+1) → Bool) := e' x e.1
  let keep (raw : (u : Fin n) → RawDraw G bits M u) := decide (extraRawTest old bits owner x e raw)
  let drawRaw (u : Fin n) := rowTrials bits nonempty timePositive u
  let drawStart (u : Fin n) := narrowTrials bits nonempty timePositive
    (thinningProbability old R missing bits nonempty timePositive priorityPositive target)
    (thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive target0)
    (thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target) u
  let priority (u : Fin n) := uniformFin P priorityPositive
  have coincides : (fun ω : OptionSample G bits D M P =>
      WithinBlockRequest old bits owner ω e.2 ∧ colorQuiet old bits x e.1 ω ∧ (ω x).2.2 e.1 = true) =
      fun ω => (keep (rawOf bits ω) && coin (fun u => (ω u).2.2)) = true := by
    funext ω
    apply propext
    rw [Bool.and_eq_true]
    change _ ↔ decide (extraRawTest old bits owner x e (rawOf bits ω)) = true ∧ _
    rw [decide_eq_true_eq]
    exact and_assoc.symm
  rw [coincides,mass_toReal,real_mass_decide]
  change (((independentTrials (fun u => (drawStart u).product ((priority u).product (extras u)))).mass
    (fun ω => keep (fun u => (ω u).1.1) && coin (fun u => (ω u).2.2))) : ℝ) = _
  rw [mass_independentTrials_product_and drawStart (fun u => (priority u).product (extras u))
    (fun a => keep (fun u => (a u).1)) (fun a => coin (fun u => (a u).2))]
  have rawMarginal : (independentTrials drawStart).mass (fun a => keep (fun u => (a u).1)) =
      (independentTrials drawRaw).mass keep := by
    unfold drawStart narrowTrials
    exact mass_independentTrials_product_fst drawRaw _ keep
  have coinMarginal : (independentTrials (fun u => (priority u).product (extras u))).mass
      (fun a => coin (fun u => (a u).2)) = rate x := by
    rw [mass_coordinate (fun u => (priority u).product (extras u)) x (fun a => a.2 e.1),
      mass_product]
    simp only [expectation_const,extraOptionTrials_mass]
  rw [rawMarginal,coinMarginal,Rat.cast_mul,mul_comm]

theorem extraOptions_startup_expectation_eq (x : Fin n) (heavy : (R.heavyBlocks x).Nonempty) :
    (fullLaw).toReal.expectation (fun ω => ((extraOptions old R bits owner ω x).card : ℝ)) =
      (rate x : ℝ) * ∑ e ∈ extraOptionSites old bits owner x,
        (rawLaw).toReal.mass (extraRawTest old bits owner x e) := by
  rw [extraOptions_expectation_eq old R bits owner _ x heavy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact extraOption_joint_mass old R missing bits owner nonempty timePositive priorityPositive
    rate rate0 rate1 target target0 x e

theorem extraNeutralCharge_startup_expectation_le (regular : G.Regular D)
    (calibrates : ∀ u ∈ R.sparse, target ≤
      beforeThinningMass old R missing bits nonempty timePositive priorityPositive u) (x : Fin n) :
    (fullLaw).toReal.expectation (fun ω => (extraNeutralCharge old R missing bits x ω : ℝ)) ≤
      (target : ℝ) * (rate x : ℝ) * (D : ℝ) := by
  rw [extraNeutralCharge_expectation_eq old R missing bits]
  have each (u : Fin n) : (fullLaw).toReal.mass (fun ω =>
        neutralUsed old R missing bits u ω ∧ (ω x).2.2 (missing u) = true) ≤
      (target : ℝ) * (rate x : ℝ) := by
    by_cases sparse : u ∈ R.sparse
    · let coin (a : Fin n → Fin (D+1) → Bool) := a x (missing u)
      have exactEvent : (fun ω : OptionSample G bits D M P =>
          neutralUsed old R missing bits u ω ∧ (ω x).2.2 (missing u) = true) =
          (fun ω => (assignedNeutral old R missing bits u ω && coin (fun y => (ω y).2.2)) = true) := by
        funext ω
        rw [Bool.and_eq_true]
        rfl
      rw [exactEvent,mass_toReal,assignedNeutral_and_extra_mass_eq old R missing bits
        nonempty timePositive priorityPositive extras target target0 u coin (calibrates u sparse),
        mass_coordinate extras x (fun a => a (missing u)),extraOptionTrials_mass,Rat.cast_mul]
    · have empty : (fun ω : OptionSample G bits D M P =>
          neutralUsed old R missing bits u ω ∧ (ω x).2.2 (missing u) = true) = fun _ => False := by
        funext ω
        exact propext ⟨fun h => sparse (((assignedNeutral_eq_true old R missing bits u ω).mp h.1).1.1),False.elim⟩
      rw [empty,real_mass_decide,mass_const]
      simpa using mul_nonneg (show (0 : ℝ) ≤ (target : ℝ) by exact_mod_cast target0)
        (show (0 : ℝ) ≤ (rate x : ℝ) by exact_mod_cast rate0 x)
  calc
    _ ≤ ∑ _u ∈ neighbors G x, (target : ℝ) * (rate x : ℝ) :=
      Finset.sum_le_sum (fun u _ => each u)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,neighbors_card,regular x,mul_comm]

end
end WeakTotalColoring.SparseStartup
