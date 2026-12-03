import WeakTotalColoringMathlib.SparseLoadExposure
import WeakTotalColoringMathlib.VirtualExposureCaps

namespace WeakTotalColoring.SparseStartup

open GraphFinsets VirtualColoring
open scoped Classical BigOperators
noncomputable section

universe u
variable {B : Type u} {n D : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)

theorem headLoad_sources_neighbors (y : Fin n) :
    (headSites old R bits y).image Prod.fst ⊆ neighbors G y := by
  intro x hx
  obtain ⟨xc,h,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_neighbors _ _ _).mpr (G.adj_symm (Finset.mem_filter.mp h).2.2.1.1)

theorem colorLoad_sources_neighbors (root : Fin n) (c : Fin (D+1)) :
    (colorSites old R bits root c).image Prod.fst ⊆ neighbors (R.sourceGraph G) root := by
  intro x hx
  obtain ⟨xy,h,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_neighbors _ _ _).mpr (Finset.mem_filter.mp h).2.2.1

theorem colorSites_card_le (root : Fin n) (c : Fin (D+1)) :
    (colorSites old R bits root c).card ≤ (R.sourceGraph G).degree root := by
  rw [← neighbors_card]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro xy atSite
    exact (mem_neighbors _ _ _).mpr (Finset.mem_filter.mp atSite).2.2.1
  · intro xy first uv other same
    have a := (Finset.mem_filter.mp first).2.2.2.1
    have b := (Finset.mem_filter.mp other).2.2.2.1
    exact Prod.ext same (old.headCell_unique_head (same ▸ a) b)

theorem colorSites_head_injective (root : Fin n) (c : Fin (D+1)) :
    (colorSites old R bits root c : Set (Fin n×Fin n)).InjOn Prod.snd := by
  intro xy first uv other same
  have a := old.headCell_symm (Finset.mem_filter.mp first).2.2.2.1
  have b := old.headCell_symm (Finset.mem_filter.mp other).2.2.2.1
  exact Prod.ext (old.headCell_unique_head (same ▸ a) b) same

theorem headSites_color_injective (y : Fin n) :
    (headSites old R bits y : Set (Fin n×Fin (D+1))).InjOn Prod.snd := by
  intro xc first zd other same
  have a := old.headCell_symm (Finset.mem_filter.mp first).2.2.1
  have b := old.headCell_symm (Finset.mem_filter.mp other).2.2.1
  exact Prod.ext (old.headCell_unique_head (same ▸ a) b) same

theorem nonheavy_sourceGraph_adj {x y : Fin n} (adj : (R.sourceGraph G).Adj x y)
    (nonheavy : R.heavyBlocks y=∅) : G.Adj x y := by
  have previous := (R.sourceGraph_adj_iff x y).mp adj
  rcases (R.augmented_adj_iff x y).mp previous.2.2 with edge | added
  · exact edge
  · obtain ⟨h,good,ne,noEdge,b,heavy,other⟩ := added
    simp [nonheavy] at other

theorem neutralColorImage_filter_card_le (sources : Finset (Fin n)) (root : Fin n) (c : Fin (D+1))
    (near : neutralLoadSites R sources ⊆ neighbors G root) :
    (((neutralLoadSites R sources).image (fun x => (x,missing x))).filter (fun t => t.2=c)).card ≤
      ((neighbors G root).filter (fun x => missing x=c)).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro t ht
    obtain ⟨image,eq⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,listed,rfl⟩ := Finset.mem_image.mp image
    exact Finset.mem_filter.mpr ⟨near listed,eq⟩
  · intro t ht q hq same
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext same (congrArg missing same)

theorem loadDirect_card_le (sources heads : Finset (Fin n)) (colorTests : Finset (Fin n×Fin (D+1)))
    (K : Nat) (missingCap : ∀ x c, ((neighbors G x).filter (fun y => missing y=c)).card ≤ K) :
    (loadExposureDesign (G := G) R missing sources heads colorTests).direct.card ≤ sources.card*(K+1) := by
  have same (x : Fin n) : (sameMissingSupport (G := G) missing x).card ≤ K := by
    have eq : sameMissingSupport (G := G) missing x =
        (neighbors G x).filter (fun y => missing y=missing x) := by
      ext y
      simp [sameMissingSupport,eq_comm]
    rw [eq]
    exact missingCap x (missing x)
  have all := Finset.card_biUnion_le_card_mul (neutralLoadSites R sources) (sameMissingSupport (G := G) missing)
    K (fun x _ => same x)
  have subset : (neutralLoadSites R sources).card ≤ sources.card := Finset.card_le_card (Finset.filter_subset _ _)
  change (sources ∪ (neutralLoadSites R sources).biUnion (sameMissingSupport (G := G) missing)).card ≤ _
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left (all.trans (Nat.mul_le_mul_right _ subset)) _).trans_eq
    (by ring))

theorem headLoad_colorMultiplicity_le (y : Fin n) (c : Fin (D+1)) (K : Nat)
    (missingCap : ∀ x c, ((neighbors G x).filter (fun y => missing y=c)).card ≤ K) :
    colorMultiplicity (headLoadDesign old R missing bits y) c ≤ K+1 := by
  let sites := headSites old R bits y
  let colors := (neutralLoadSites R (sites.image Prod.fst)).image (fun x => (x,missing x))
  have near : neutralLoadSites R (sites.image Prod.fst) ⊆ neighbors G y :=
    (Finset.filter_subset _ _).trans (headLoad_sources_neighbors old R bits y)
  have count : ((sites ∪ colors).filter (fun t => t.2=c)).card ≤
      (sites.filter (fun t => t.2=c)).card+(colors.filter (fun t => t.2=c)).card := by
    rw [Finset.filter_union]
    exact Finset.card_union_le _ _
  have one : (sites.filter (fun t => t.2=c)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨first,ca⟩ := Finset.mem_filter.mp ha
    obtain ⟨other,cb⟩ := Finset.mem_filter.mp hb
    exact headSites_color_injective old R bits y first other (ca.trans cb.symm)
  have same := (neutralColorImage_filter_card_le R missing (sites.image Prod.fst) y c near).trans (missingCap y c)
  change ((sites ∪ colors).filter (fun t => t.2=c)).card ≤ _
  exact count.trans ((Nat.add_le_add one same).trans_eq (Nat.add_comm _ _))

theorem colorLoad_colorMultiplicity_le (root : Fin n) (c label : Fin (D+1)) (K : Nat)
    (missingCap : ∀ x c, ((neighbors G x).filter (fun y => missing y=c)).card ≤ K) :
    colorMultiplicity (colorLoadDesign old R missing bits root c) label ≤ K := by
  let sources := (colorSites old R bits root c).image Prod.fst
  have near : neutralLoadSites R sources ⊆ neighbors G root := by
    intro x hx
    obtain ⟨listed,light⟩ := Finset.mem_filter.mp hx
    have adjacent := (mem_neighbors _ _ _).mp (colorLoad_sources_neighbors old R bits root c listed)
    exact (mem_neighbors _ _ _).mpr (nonheavy_sourceGraph_adj R adjacent light)
  have h := (neutralColorImage_filter_card_le R missing sources root label near).trans (missingCap root label)
  simpa only [colorMultiplicity,colorLoadDesign,loadExposureDesign,Finset.empty_union] using h

theorem headSites_card_le_degree (y : Fin n) :
    (headSites old R bits y).card ≤ G.degree y := by
  rw [← neighbors_card]
  have a := Finset.card_le_card (headLoad_sources_neighbors old R bits y)
  have eq := Finset.card_image_of_injOn
    (s := headSites old R bits y) (f := Prod.fst) (fun t h u h' eq =>
      Prod.ext eq (old.headCell_unique_color (eq ▸ (Finset.mem_filter.mp h).2.2.1)
        (Finset.mem_filter.mp h').2.2.1))
  exact eq.symm.trans_le a

theorem loadColors_card_le (sources heads : Finset (Fin n)) (colorTests : Finset (Fin n×Fin (D+1))) :
    (loadExposureDesign (G := G) R missing sources heads colorTests).colors.card ≤
      colorTests.card+sources.card :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))) _)

end
end WeakTotalColoring.SparseStartup
