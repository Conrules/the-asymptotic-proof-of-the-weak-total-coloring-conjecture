import WeakTotalColoringMathlib.SparseStartupLoadBounds
import WeakTotalColoringMathlib.SparseStartupLocality
import WeakTotalColoringMathlib.VirtualExposureCore

namespace WeakTotalColoring.SparseStartup

open AdaptiveExposure FiniteProbability PointChoices GraphFinsets VirtualColoring
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)

abbrev OptionCoordinate (G : Graph (Fin n)) (bits : Fin n → Bool) (D M P : Nat) (i : Fin n) :=
  StartupDraw G bits M P (fun _ => Fin (D+1) → Bool) i

def optionRawProjection (i : Fin n) (ω : OptionCoordinate G bits D M P i) : RawDraw G bits M i := ω.1.1

def sameMissingSupport (x : Fin n) : Finset (Fin n) :=
  (neighbors G x).filter fun y => missing x=missing y

def neutralLoadSites (sources : Finset (Fin n)) : Finset (Fin n) :=
  sources.filter fun x => R.heavyBlocks x=∅

def loadExposureDesign (sources heads : Finset (Fin n)) (colorTests : Finset (Fin n×Fin (D+1))) : ExposureDesign n D where
  direct := sources ∪ (neutralLoadSites R sources).biUnion (sameMissingSupport (G := G) missing)
  heads := heads
  colors := colorTests ∪ (neutralLoadSites R sources).image (fun x => (x,missing x))

def headLoadDesign (y : Fin n) : ExposureDesign n D :=
  loadExposureDesign (G := G) R missing ((headSites old R bits y).image Prod.fst) ∅ (headSites old R bits y)

def colorLoadDesign (root : Fin n) (c : Fin (D+1)) : ExposureDesign n D :=
  loadExposureDesign (G := G) R missing ((colorSites old R bits root c).image Prod.fst)
    ((colorSites old R bits root c).image Prod.snd) ∅

def artificialRequest (sources : Finset (Fin n)) (a : OptionSample G bits D M P)
    (i : Fin n) (w : OptionCoordinate G bits D M P i) : Bool :=
  decide (∃ x ∈ sources, R.Artificial (G := G) x i ∧
    drawnColor old bits x (rawOf bits a x) = drawnColor old bits i (optionRawProjection bits i w))

def ArtificialAgreement (sources : Finset (Fin n)) (a b : OptionSample G bits D M P) : Prop :=
  ∀ i, requestResponse (artificialRequest old R bits sources a i) (b i) =
    requestResponse (artificialRequest old R bits sources a i) (a i)

variable {sources heads : Finset (Fin n)} {colorTests : Finset (Fin n×Fin (D+1))}
variable (a b : OptionSample G bits D M P)
variable (first : (loadExposureDesign (G := G) R missing sources heads colorTests).PrimaryAgreement old bits
  (optionRawProjection bits) a b)
variable (second : (loadExposureDesign (G := G) R missing sources heads colorTests).SecondaryAgreement old bits
  (optionRawProjection bits) a b)

include first in
theorem load_direct_read (x : Fin n)
    (seen : x ∈ (loadExposureDesign (G := G) R missing sources heads colorTests).direct) : b x=a x := by
  let design := loadExposureDesign (G := G) R missing sources heads colorTests
  exact design.primary_read old bits (optionRawProjection bits) a b first x
    ((design.mem_candidates old bits (optionRawProjection bits) a x).mpr (.inl seen))

include first second in
theorem load_retention_agrees (x : Fin n) (listed : x ∈ sources) :
    retainedAt old bits (rawOf bits b) x ↔ retainedAt old bits (rawOf bits a) x := by
  let design := loadExposureDesign (G := G) R missing sources heads colorTests
  exact design.retention_agrees old bits (optionRawProjection bits) a b first second x
    ((design.mem_candidates old bits _ a x).mpr (.inl (Finset.mem_union_left _ listed)))

include first second in
theorem load_colorQuiet_agrees (x : Fin n) (c : Fin (D+1))
    (tested : (x,c) ∈ (loadExposureDesign (G := G) R missing sources heads colorTests).colors) :
    NoRetainedNeighbor old bits b x c ↔ NoRetainedNeighbor old bits a x c := by
  let design := loadExposureDesign (G := G) R missing sources heads colorTests
  have eq := design.colorRequest_agrees old bits (optionRawProjection bits) a b first second x c (.inl tested)
  have complement (w : OptionSample G bits D M P) :
      NoRetainedNeighbor old bits w x c ↔
        ¬∃ z, G.Adj x z ∧ drawnColor old bits z (rawOf bits w z)=c ∧ retainedAt old bits (rawOf bits w) z := by
    unfold NoRetainedNeighbor
    push Not
    tauto
  exact (complement b).trans ((not_congr eq).trans (complement a).symm)

include first second in
theorem load_headUsed_agrees (y : Fin n) (tested : y ∈ heads) :
    headUsed old bits (rawOf bits b) y ↔ headUsed old bits (rawOf bits a) y := by
  let design := loadExposureDesign (G := G) R missing sources heads colorTests
  have response := design.headRequest_agrees old bits (optionRawProjection bits) a b first second y tested (fun _ => True)
  change (∃ i, True ∧ drawnHead bits i (rawOf bits b i)=y ∧ retainedAt old bits (rawOf bits b) i) ↔
    (∃ i, True ∧ drawnHead bits i (rawOf bits a i)=y ∧ retainedAt old bits (rawOf bits a) i) at response
  simpa only [headUsed,true_and] using response

include first second in
theorem load_neutral_agrees (x : Fin n) (listed : x ∈ sources) (nonheavy : R.heavyBlocks x=∅) :
    assignedNeutral old R missing bits x b = assignedNeutral old R missing bits x a := by
  have sameX := load_direct_read old R missing bits a b first x (Finset.mem_union_left _ listed)
  have neutralListed : x ∈ neutralLoadSites R sources := Finset.mem_filter.mpr ⟨listed,nonheavy⟩
  have sameNear (y : Fin n) (adj : G.Adj x y) (c : missing x=missing y) : b y=a y :=
    load_direct_read old R missing bits a b first y (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x,neutralListed,Finset.mem_filter.mpr ⟨(mem_neighbors _ _ _).mpr adj,c⟩⟩))
  have priority : NeutralFirst (G := G) missing (fun y => (b y).2.1) x ↔
      NeutralFirst (G := G) missing (fun y => (a y).2.1) x := by
    unfold NeutralFirst
    constructor
    · intro h y adj c
      simpa only [sameX,sameNear y adj c] using h y adj c
    · intro h y adj c
      simpa only [sameX,sameNear y adj c] using h y adj c
  have quiet := load_colorQuiet_agrees old R missing bits a b first second x (missing x)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ neutralListed))
  have kept := load_retention_agrees old R missing bits a b first second x listed
  apply Bool.eq_iff_iff.mpr
  rw [assignedNeutral_eq_true,assignedNeutral_eq_true]
  change (x ∈ R.sparse ∧ R.heavyBlocks x=∅ ∧ ¬retainedAt old bits (rawOf bits b) x ∧
      NoRetainedNeighbor old bits b x (missing x)) ∧
      NeutralFirst (G := G) missing (fun y => (b y).2.1) x ∧ (b x).1.2=true ↔
    (x ∈ R.sparse ∧ R.heavyBlocks x=∅ ∧ ¬retainedAt old bits (rawOf bits a) x ∧
      NoRetainedNeighbor old bits a x (missing x)) ∧
      NeutralFirst (G := G) missing (fun y => (a y).2.1) x ∧ (a x).1.2=true
  rw [kept,quiet,priority,sameX]

include first in
theorem artificialRequest_agrees (i : Fin n) (w : OptionCoordinate G bits D M P i) :
    artificialRequest old R bits sources b i w = artificialRequest old R bits sources a i w := by
  apply Bool.eq_iff_iff.mpr
  simp only [artificialRequest,decide_eq_true_eq]
  apply exists_congr
  intro x
  apply and_congr_right
  intro listed
  have sameX := load_direct_read old R missing bits a b first x (Finset.mem_union_left _ listed)
  simp only [rawOf,sameX]

private theorem same_of_request_hit {A : Type*} (test : A → Bool) {x y : A}
    (hit : test x=true) (same : requestResponse test x=requestResponse test y) : x=y := by
  cases h : test y
  · simp [requestResponse,hit,h] at same
  · exact Option.some.inj (by simpa only [requestResponse,hit,h,if_true] using same)

variable (extra : ArtificialAgreement old R bits sources a b)

include first second extra in
theorem load_discard_agrees (x : Fin n) (listed : x ∈ sources) :
    DiscardedVirtual old R bits b x ↔ DiscardedVirtual old R bits a x := by
  have sameX := load_direct_read old R missing bits a b first x (Finset.mem_union_left _ listed)
  have realX : rawOf bits b x=rawOf bits a x := congrArg (fun w => w.1.1) sameX
  have conflicts (i : Fin n) (edge : R.Artificial (G := G) x i) :
      drawnColor old bits x (rawOf bits b x) = drawnColor old bits i (rawOf bits b i) ↔
        drawnColor old bits x (rawOf bits a x) = drawnColor old bits i (rawOf bits a i) := by
    constructor
    · intro h
      have align : drawnColor old bits x (rawOf bits a x) = drawnColor old bits i (rawOf bits b i) :=
        (congrArg (drawnColor old bits x) realX).symm.trans h
      have hit : artificialRequest old R bits sources a i (b i)=true :=
        decide_eq_true ⟨x,listed,edge,align⟩
      have exact := same_of_request_hit _ hit (extra i)
      simpa only [rawOf,sameX,exact] using h
    · intro h
      have hit : artificialRequest old R bits sources a i (a i)=true :=
        decide_eq_true ⟨x,listed,edge,by simpa only [rawOf,optionRawProjection] using h⟩
      have exact := same_of_request_hit _ hit (extra i).symm
      simpa only [rawOf,sameX,← exact] using h
  have keep :
      R.KeepRaw old (proposalsOf old bits (rawOf bits b)) x ↔
        R.KeepRaw old (proposalsOf old bits (rawOf bits a)) x := by
    change (x ∈ R.sparse ∧ drawnColor old bits x (rawOf bits b x) ∉ R.forbidden x ∧ _) ↔
      (x ∈ R.sparse ∧ drawnColor old bits x (rawOf bits a x) ∉ R.forbidden x ∧ _)
    rw [realX]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    exact forall_congr' fun i => ⟨fun h edge hit => h edge ((conflicts i edge).mpr hit),
      fun h edge hit => h edge ((conflicts i edge).mp hit)⟩
  unfold DiscardedVirtual
  rw [load_retention_agrees old R missing bits a b first second x listed,keep]

theorem sparseHeadCharge_agrees (y : Fin n)
    (first : (headLoadDesign old R missing bits y).PrimaryAgreement old bits (optionRawProjection bits) a b)
    (second : (headLoadDesign old R missing bits y).SecondaryAgreement old bits (optionRawProjection bits) a b)
    (extra : ArtificialAgreement old R bits ((headSites old R bits y).image Prod.fst) a b)
    (xc : Fin n×Fin (D+1)) (tested : xc ∈ headSites old R bits y) :
    sparseHeadCharge old R missing bits b xc.1 xc.2 = sparseHeadCharge old R missing bits a xc.1 xc.2 := by
  have source := Finset.mem_image_of_mem Prod.fst tested
  have live := load_retention_agrees old R missing bits a b first second xc.1 source
  have quiet := load_colorQuiet_agrees old R missing bits a b first second xc.1 xc.2
    (Finset.mem_union_left _ tested)
  by_cases nonheavy : R.heavyBlocks xc.1=∅
  · have neutral := load_neutral_agrees old R missing bits a b first second xc.1 source nonheavy
    simp only [sparseHeadCharge,if_pos nonheavy,live,quiet,neutral]
  · have discard := load_discard_agrees old R missing bits a b first second extra xc.1 source
    simp only [sparseHeadCharge,if_neg nonheavy,live,quiet,discard]

theorem sparseColorCharge_agrees (root : Fin n) (c : Fin (D+1))
    (first : (colorLoadDesign old R missing bits root c).PrimaryAgreement old bits (optionRawProjection bits) a b)
    (second : (colorLoadDesign old R missing bits root c).SecondaryAgreement old bits (optionRawProjection bits) a b)
    (extra : ArtificialAgreement old R bits ((colorSites old R bits root c).image Prod.fst) a b)
    (xy : Fin n×Fin n) (tested : xy ∈ colorSites old R bits root c) :
    colorCharge old R missing bits b xy.1 c xy.2 = colorCharge old R missing bits a xy.1 c xy.2 := by
  have source := Finset.mem_image_of_mem Prod.fst tested
  have live := load_retention_agrees old R missing bits a b first second xy.1 source
  have head := load_headUsed_agrees old R missing bits a b first second xy.2
    (Finset.mem_image_of_mem Prod.snd tested)
  by_cases nonheavy : R.heavyBlocks xy.1=∅
  · have neutral := load_neutral_agrees old R missing bits a b first second xy.1 source nonheavy
    simp only [colorCharge,if_pos nonheavy,live,head,neutral]
  · have exactDraw := load_direct_read old R missing bits a b first xy.1 (Finset.mem_union_left _ source)
    have discard := load_discard_agrees old R missing bits a b first second extra xy.1 source
    simp only [colorCharge,if_neg nonheavy,live,head,discard,exactDraw]

end
end WeakTotalColoring.SparseStartup
