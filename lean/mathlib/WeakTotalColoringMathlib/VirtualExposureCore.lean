import WeakTotalColoringMathlib.VirtualProposalMarginals
import WeakTotalColoringMathlib.FiniteRequestScan

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical
open AdaptiveExposure

universe u
variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
variable (bits : Fin n → Bool) {domain : Fin n → Type u}
variable (raw : (i : Fin n) → domain i → RawDraw G bits M i)

/-- The first pass reads specified sources, proposals to tested heads,
and proposals of specified colors from neighbors of tested vertices. -/
structure ExposureDesign (n D : Nat) where
  direct : Finset (Fin n)
  heads : Finset (Fin n)
  colors : Finset (Fin n × Fin (D+1))

variable (design : ExposureDesign n D)

def ExposureDesign.Primary (i : Fin n) (a : domain i) : Prop :=
  i ∈ design.direct ∨ drawnHead bits i (raw i a) ∈ design.heads ∨
    ∃ q ∈ design.colors, G.Adj q.1 i ∧ drawnColor old bits i (raw i a) = q.2

def ExposureDesign.primaryTest (i : Fin n) (a : domain i) : Bool :=
  decide (design.Primary old bits raw i a)

def ExposureDesign.candidates (a : Outcome domain) : Finset (Fin n) :=
  Finset.univ.filter (fun i => design.Primary old bits raw i (a i))

theorem ExposureDesign.mem_candidates (a : Outcome domain) (i : Fin n) :
    i ∈ design.candidates old bits raw a ↔ design.Primary old bits raw i (a i) := by
  simp [ExposureDesign.candidates]

/-- Query only competitors of proposals found in the primary pass. -/
def competitionTest (selected : Finset (Fin n)) (a : Outcome domain) (i : Fin n) (t : domain i) : Bool :=
  decide (∃ j ∈ selected,
    (G.Adj j i ∧ drawnColor old bits j (raw j (a j)) = drawnColor old bits i (raw i t)) ∨
    (j ≠ i ∧ drawnHead bits j (raw j (a j)) = drawnHead bits i (raw i t)))

def ExposureDesign.PrimaryAgreement (a b : Outcome domain) : Prop :=
  ∀ i, requestResponse (design.primaryTest old bits raw i) (b i) =
    requestResponse (design.primaryTest old bits raw i) (a i)

def ExposureDesign.SecondaryAgreement (a b : Outcome domain) : Prop :=
  ∀ i, requestResponse (competitionTest old bits raw (design.candidates old bits raw a) a i) (b i) =
    requestResponse (competitionTest old bits raw (design.candidates old bits raw a) a i) (a i)

private theorem request_hit_value {α : Type*} {test : α → Bool} {a b : α}
    (eq : requestResponse test b = requestResponse test a) (hit : test a = true) : b = a := by
  cases g : test b
  · simp [requestResponse,hit,g] at eq
  · exact Option.some.inj (by simpa [requestResponse,hit,g] using eq)

theorem ExposureDesign.primary_read (a b : Outcome domain)
    (agree : design.PrimaryAgreement old bits raw a b) (i : Fin n)
    (seen : i ∈ design.candidates old bits raw a) : b i = a i :=
  request_hit_value (agree i)
    (by
      apply decide_eq_true
      exact (design.mem_candidates old bits raw a i).mp seen)

theorem ExposureDesign.candidates_agree (a b : Outcome domain)
    (agree : design.PrimaryAgreement old bits raw a b) :
    design.candidates old bits raw b = design.candidates old bits raw a := by
  ext i
  simp only [ExposureDesign.mem_candidates]
  constructor
  · intro hb
    have ba : b i = a i :=
      (request_hit_value (agree i).symm (decide_eq_true hb)).symm
    simpa only [ba] using hb
  · intro ha
    have ba := request_hit_value (agree i) (decide_eq_true ha)
    simpa only [ba] using ha

theorem ExposureDesign.competitionTest_agree (a b : Outcome domain)
    (agree : design.PrimaryAgreement old bits raw a b) (i : Fin n) (t : domain i) :
    competitionTest old bits raw (design.candidates old bits raw b) b i t =
    competitionTest old bits raw (design.candidates old bits raw a) a i t := by
  apply Bool.eq_iff_iff.mpr
  unfold competitionTest
  simp only [decide_eq_true_eq,design.candidates_agree old bits raw a b agree]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [design.primary_read old bits raw a b agree j hj]

theorem ExposureDesign.retention_agrees (a b : Outcome domain)
    (first : design.PrimaryAgreement old bits raw a b)
    (second : design.SecondaryAgreement old bits raw a b)
    (i : Fin n) (seen : i ∈ design.candidates old bits raw a) :
    retainedAt old bits (fun j => raw j (b j)) i ↔ retainedAt old bits (fun j => raw j (a j)) i := by
  have site := design.primary_read old bits raw a b first i seen
  have asks (j : Fin n) (t : domain j)
      (interferes : (G.Adj i j ∧ drawnColor old bits i (raw i (a i)) = drawnColor old bits j (raw j t)) ∨
        (i ≠ j ∧ drawnHead bits i (raw i (a i)) = drawnHead bits j (raw j t))) :
      competitionTest old bits raw (design.candidates old bits raw a) a j t = true := by
    exact decide_eq_true ⟨i,seen,interferes⟩
  constructor
  · intro kept j conflict earlier
    have exactDraw := request_hit_value (second j) (asks j (a j) conflict)
    exact kept j (by simpa only [Proposals.Interferes,proposalsOf,site,exactDraw] using conflict)
      (by simpa only [site,exactDraw] using earlier)
  · intro kept j conflict earlier
    have hit := asks j (b j) (by simpa only [Proposals.Interferes,proposalsOf,site] using conflict)
    have exactDraw := (request_hit_value (second j).symm hit).symm
    exact kept j (by simpa only [Proposals.Interferes,proposalsOf,site,exactDraw] using conflict)
      (by simpa only [site,exactDraw] using earlier)

theorem ExposureDesign.headRequest_agrees (a b : Outcome domain)
    (first : design.PrimaryAgreement old bits raw a b)
    (second : design.SecondaryAgreement old bits raw a b)
    (y : Fin n) (tested : y ∈ design.heads) (allowed : Fin n → Prop) :
    (∃ i, allowed i ∧ drawnHead bits i (raw i (b i)) = y ∧ retainedAt old bits (fun j => raw j (b j)) i) ↔
      (∃ i, allowed i ∧ drawnHead bits i (raw i (a i)) = y ∧ retainedAt old bits (fun j => raw j (a j)) i) := by
  constructor
  · rintro ⟨i,wanted,head,kept⟩
    have read : i ∈ design.candidates old bits raw b :=
      (design.mem_candidates old bits raw b i).mpr (.inr (.inl (head.symm ▸ tested)))
    rw [design.candidates_agree old bits raw a b first] at read
    exact ⟨i,wanted,by simpa only [design.primary_read old bits raw a b first i read] using head,
      (design.retention_agrees old bits raw a b first second i read).mp kept⟩
  · rintro ⟨i,wanted,head,kept⟩
    have read : i ∈ design.candidates old bits raw a :=
      (design.mem_candidates old bits raw a i).mpr (.inr (.inl (head.symm ▸ tested)))
    exact ⟨i,wanted,by rw [design.primary_read old bits raw a b first i read,head],
      (design.retention_agrees old bits raw a b first second i read).mpr kept⟩

theorem ExposureDesign.colorRequest_agrees (a b : Outcome domain)
    (first : design.PrimaryAgreement old bits raw a b)
    (second : design.SecondaryAgreement old bits raw a b)
    (x : Fin n) (c : Fin (D+1)) (tested : (x,c) ∈ design.colors ∨
      ∀ i, G.Adj x i → i ∈ design.direct) :
    (∃ i, G.Adj x i ∧ drawnColor old bits i (raw i (b i)) = c ∧ retainedAt old bits (fun j => raw j (b j)) i) ↔
      (∃ i, G.Adj x i ∧ drawnColor old bits i (raw i (a i)) = c ∧ retainedAt old bits (fun j => raw j (a j)) i) := by
  have included (w : Outcome domain) (i : Fin n) (adj : G.Adj x i)
      (label : drawnColor old bits i (raw i (w i)) = c) :
      i ∈ design.candidates old bits raw w := by
    apply (design.mem_candidates old bits raw w i).mpr
    rcases tested with h | h
    · exact .inr (.inr ⟨(x,c),h,adj,label⟩)
    · exact .inl (h i adj)
  constructor
  · rintro ⟨i,adj,label,kept⟩
    have read := included b i adj label
    rw [design.candidates_agree old bits raw a b first] at read
    exact ⟨i,adj,by simpa only [design.primary_read old bits raw a b first i read] using label,
      (design.retention_agrees old bits raw a b first second i read).mp kept⟩
  · rintro ⟨i,adj,label,kept⟩
    have read := included a i adj label
    exact ⟨i,adj,by rw [design.primary_read old bits raw a b first i read,label],
      (design.retention_agrees old bits raw a b first second i read).mpr kept⟩

end
end WeakTotalColoring.VirtualColoring
