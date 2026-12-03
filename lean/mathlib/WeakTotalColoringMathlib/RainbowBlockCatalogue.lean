import WeakTotalColoringMathlib.RainbowBlockFootprints

namespace WeakTotalColoring.Rainbow.BlockReplay

open EntropyReplay DenseAssignments GraphFinsets
open scoped Classical BigOperators
noncomputable section

universe u v w
variable {V : Type u} {C : Type v} {B : Type w} [DecidableEq V]
variable [Fintype V] [Fintype C] [Fintype B]
variable (G : Graph V) (blocks rows : B → Finset V)

/-- Per block, positive cell marks inject into actual source-neighbor
incidences times the palette. The bound is independent of the number
of blocks in the ambient graph. -/
theorem blockCatalogue_local_bound (W D : Nat) (b : B) (degree : ∀ x, G.degree x ≤ D)
    (apart : ∀ ⦃d e⦄, d ≠ e → Disjoint (blocks d) (blocks e)) :
    (∑ key : (B×C) × DyadicBin W, (freshMarks Prod.fst
      (marksInBin (marks G blocks rows) (markWeight G blocks rows)) b key).card) ≤
      (rows b).card*D*Fintype.card C := by
  let Key := (B×C) × DyadicBin W
  let weight : B×C → Mark B V C → Nat := markWeight G blocks rows
  let byKey (key : Key) := freshMarks Prod.fst (marksInBin (marks G blocks rows) weight) b key
  let catalogue := Finset.univ.sigma byKey
  have count : catalogue.card = ∑ key : Key, (byKey key).card := Finset.card_sigma _ _
  let item := ↥catalogue
  have stored (a : item) : a.val.2 ∈ byKey a.val.1 := (Finset.mem_sigma.mp a.property).2
  have owner (a : item) : a.val.2.1 = b := (Finset.mem_filter.mp (stored a)).2
  have bin (a : item) :
      dyadicBin W (weight a.val.1.1 a.val.2) = a.val.1.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (stored a)).1).2
  have positive (a : item) : 0 < weight a.val.1.1 a.val.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (stored a)).1).1).2
  let x (a : item) := a.val.2.2.1
  let label (a : item) := a.val.2.2.2
  let target (a : item) := a.val.1.1.1
  have supported (a : item) : x a ∈ rows b ∧ label a = a.val.1.1.2 := by
    have z := positive a
    by_contra absent
    have missing : a.val.2.2.1 ∉ rows a.val.2.1 ∨ a.val.2.2.2 ≠ a.val.1.1.2 := by
      rw [owner a]
      exact not_and_or.mp absent
    rcases missing with noRow | noColor
    · simp [weight,markWeight,noRow] at z
    · simp [weight,markWeight,noColor] at z
  have witness (a : item) : (neighbors G (x a) ∩ blocks (target a)).Nonempty := by
    by_contra empty
    have none := Finset.not_nonempty_iff_eq_empty.mp empty
    have z := positive a
    have eq : neighbors G a.val.2.2.1 ∩ blocks a.val.1.1.1 = ∅ := none
    simp [weight,markWeight,exteriorWeight,eq] at z
  let neighbor (a : item) := (witness a).choose
  have incident (a : item) : neighbor a ∈ neighbors G (x a) ∩ blocks (target a) := (witness a).choose_spec
  let map (a : item) := ((x a, neighbor a),label a)
  have injective : Function.Injective map := by
    intro a d eq
    have xeq : x a = x d := congrArg (fun z : (V×V)×C => z.1.1) eq
    have yeq : neighbor a = neighbor d := congrArg (fun z : (V×V)×C => z.1.2) eq
    have ceq : label a = label d := congrArg (fun z : (V×V)×C => z.2) eq
    have blockEq : target a = target d := by
      by_contra ne
      have left := (Finset.mem_inter.mp (incident a)).2
      have right := (Finset.mem_inter.mp (incident d)).2
      exact Finset.disjoint_left.mp (apart ne) left (yeq.symm ▸ right)
    have testEq : a.val.1.1 = d.val.1.1 :=
      Prod.ext blockEq ((supported a).2.symm.trans (ceq.trans (supported d).2))
    have markEq : a.val.2 = d.val.2 := Prod.ext ((owner a).trans (owner d).symm) (Prod.ext xeq ceq)
    have binEq : a.val.1.2 = d.val.1.2 := (bin a).symm.trans
      ((congrArg (dyadicBin W) (by rw [testEq,markEq])).trans (bin d))
    exact Subtype.ext (Sigma.ext (Prod.ext testEq binEq) (heq_of_eq markEq))
  let edges := (rows b).biUnion (fun x => (neighbors G x).image (Prod.mk x))
  have into : catalogue.attach.image map ⊆ edges ×ˢ (Finset.univ : Finset C) := by
    intro cell hc
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
    have row := (supported a).1
    have near := (Finset.mem_inter.mp (incident a)).1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x a,row,Finset.mem_image_of_mem _ near⟩,Finset.mem_univ _⟩
  have edgesCard : edges.card ≤ (rows b).card*D := by
    apply Finset.card_biUnion_le_card_mul
    intro x _
    exact Finset.card_image_le.trans ((neighbors_card G x).trans_le (degree x))
  change (∑ key : Key, (byKey key).card) ≤ _
  have attached : catalogue.attach.card = catalogue.card := Finset.card_attach
  rw [← count, ← attached, ← Finset.card_image_of_injective _ injective]
  exact (Finset.card_le_card into).trans ((Finset.card_product _ _).le.trans (by
    rw [Finset.card_univ]
    exact Nat.mul_le_mul_right _ edgesCard))

end
end WeakTotalColoring.Rainbow.BlockReplay
