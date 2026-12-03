import WeakTotalColoringMathlib.DensePairCandidates
import WeakTotalColoringMathlib.ComplementBlockPairing

namespace WeakTotalColoring.DenseAssignments.PairLayout

open scoped Classical
noncomputable section

universe u v w
variable {V : Type u} {B : Type w} {C : Type v} [DecidableEq V]
variable {G : Graph V}

abbrev ComplementUnit (pairs : B → Finset (V×V)) := Σ b : B, ↥(pairs b)

variable (blocks : B → Finset V) (pairs : B → Finset (V×V))
variable (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
variable (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
variable (usedOrOmitted : B → Finset C) (fixedHeads : B → Finset V)

/-- The pair variables are precisely the actual complement edges,
with their owning blocks retained. -/
def ofComplementMatching : PairLayout G B (ComplementUnit pairs) C where
  blocks := blocks
  owner := Sigma.fst
  ends u := u.2.val
  first_in u := (legal u.1).inside u.2.val u.2.property |>.1
  other_in u := (legal u.1).inside u.2.val u.2.property |>.2.1
  distinct u := (legal u.1).inside u.2.val u.2.property |>.2.2.1
  nonedge u := (legal u.1).inside u.2.val u.2.property |>.2.2.2
  disjoint := by
    intro u v different
    rcases u with ⟨b,e⟩
    rcases v with ⟨d,f⟩
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have here : IsEnd e.val x := by simpa [IsEnd] using hx
    have there : IsEnd f.val x := by simpa [IsEnd] using hy
    by_cases same : b=d
    · subst d
      have ends := (legal b).disjoint e.val e.property f.val f.property x here there
      have same : e=f := Subtype.ext ends
      exact different (congrArg (fun a : ↥(pairs b) => (⟨b,a⟩ : ComplementUnit pairs)) same)
    · have member {b : B} (e : ↥(pairs b)) (atEnd : IsEnd e.val x) : x ∈ blocks b := by
        have both := (legal b).inside e.val e.property
        exact atEnd.elim (fun eq => eq.symm ▸ both.1) (fun eq => eq.symm ▸ both.2.1)
      exact Finset.disjoint_left.mp (apart same) (member e here) (member f there)
  blocksApart := apart
  usedOrOmitted := usedOrOmitted
  fixedHeads := fixedHeads

theorem ofComplementMatching_sources {D : Nat} (usedOrOmitted : B → Finset (Fin (D+1))) (b : B) :
    ComplementMatching.used (pairs b) =
      (pairs b).attach.biUnion (fun e => (ofComplementMatching blocks pairs legal apart usedOrOmitted fixedHeads).sources
        (⟨b,e⟩ : ComplementUnit pairs)) := by
  ext x
  simp [ComplementMatching.used,PairLayout.sources,ofComplementMatching,Finset.mem_biUnion,Finset.mem_attach,
    Subtype.exists]

theorem ofComplementMatching_blockUnits_card {D : Nat} [Fintype B]
    (usedOrOmitted : B → Finset (Fin (D+1))) (b : B) :
    ((ofComplementMatching blocks pairs legal apart usedOrOmitted fixedHeads).blockUnits b).card = (pairs b).card := by
  let P := ofComplementMatching blocks pairs legal apart usedOrOmitted fixedHeads
  let embed (e : ↥(pairs b)) : ComplementUnit pairs := Sigma.mk b e
  have inj : Function.Injective embed := by
    intro x y eq
    exact eq_of_heq (Sigma.ext_iff.mp eq).2
  have eq : P.blockUnits b = (pairs b).attach.image embed := by
    ext u
    constructor
    · intro listed
      have owner := (Finset.mem_filter.mp listed).2
      obtain ⟨d,e⟩ := u
      change d=b at owner
      subst d
      exact Finset.mem_image.mpr ⟨e,Finset.mem_attach _ _,rfl⟩
    · rintro listed
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp listed
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  change (P.blockUnits b).card = _
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_attach]

end
end WeakTotalColoring.DenseAssignments.PairLayout
