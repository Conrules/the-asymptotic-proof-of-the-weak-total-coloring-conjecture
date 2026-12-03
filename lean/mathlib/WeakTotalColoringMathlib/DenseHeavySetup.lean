import WeakTotalColoringMathlib.DenseHeavyLabels
import WeakTotalColoringMathlib.NarrowPairSetup
import WeakTotalColoringMathlib.SparseBlockRestrictions

namespace WeakTotalColoring.DenseAssignments

open PointChoices GraphFinsets SparseStartup
open scoped Classical BigOperators
noncomputable section

universe u w
variable {B : Type w} [Fintype B]

theorem blockRestrictions_heavyColorPolicy {n D : Nat} {G : Graph (Fin n)}
    {old : EdgeColoring G (Fin (D+1))} (blocks : B → Finset (Fin n)) (sparse : Finset (Fin n))
    (lightCap initialLoss : Nat) (chosen : Selection old)
    (domain : ∀ x, chosen.Domain x → x ∈ sparse)
    (proper : ∀ x y c, ((blockRestrictions old blocks sparse lightCap initialLoss).sourceGraph G).Adj x y →
      chosen.colors.color x=some c → chosen.colors.color y=some c → False)
    (bans : ∀ x c, chosen.colors.color x=some c →
      c ∉ (blockRestrictions old blocks sparse lightCap initialLoss).forbidden x) :
    HeavyColorPolicy chosen blocks lightCap initialLoss := by
  let R := blockRestrictions old blocks sparse lightCap initialLoss
  have heavy (b : B) (x : Fin n) (h : lightCap < exteriorWeight G (blocks b) x) :
      b ∈ R.heavyBlocks x := (blockRestrictions_isHeavy old blocks sparse lightCap initialLoss x b).mpr h
  constructor
  · intro b x c atBlock assigned moderate
    exact bans x c assigned (Finset.mem_biUnion.mpr ⟨b,heavy b x atBlock,moderate⟩)
  · intro b x y c hx hy first other
    by_contra ne
    have xs := domain x ⟨c,first⟩
    have ys := domain y ⟨c,other⟩
    have adj : (R.augmented G).Adj x y := (R.augmented_adj_iff x y).mpr (by
      by_cases edge : G.Adj x y
      · exact .inl edge
      · exact .inr ⟨xs,ys,ne,edge,b,heavy b x hx,heavy b y hy⟩)
    exact proper x y c ((R.sourceGraph_adj_iff x y).mpr ⟨xs,ys,adj⟩) first other

variable {V : Type u} [DecidableEq V] {D : Nat} {G : Graph V} {old : EdgeColoring G (Fin (D+1))}
variable {blocks : B → Finset V} {pairs : B → Finset (V×V)} {width : Nat}
variable {apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d)}

omit [Fintype B] in
theorem exteriorWeight_le_of_block_exterior (b d : B) (x : V) (inside : x ∈ blocks b)
    (apart : ∀ ⦃b d⦄, b ≠ d → Disjoint (blocks b) (blocks d))
    (localBound : (neighbors G x \ blocks b).card ≤ cap) :
    exteriorWeight G (blocks d) x ≤ cap := by
  by_cases eq : b=d
  · subst d
    simp [exteriorWeight,inside]
  · exact (external_weight_le_exterior_degree G blocks x (apart eq)).trans localBound

variable {sparse : Selection old}
variable (narrow : (narrowFor (old := old) blocks pairs width apart).Result old sparse)

theorem narrowAssigned_light (highCap lightCap : Nat) (thresholds : highCap ≤ lightCap)
    (covered : ∀ b, ComplementMatching.highExterior G (blocks b) highCap ⊆ ComplementMatching.used (pairs b))
    (b : B) (x : V) (colored : narrow.selection.Domain x) :
    exteriorWeight G (blocks b) x ≤ lightCap := by
  obtain ⟨c,colored⟩ := colored
  obtain ⟨j,site,_⟩ := (narrow.selection_color x c).mp colored
  have selected : x ∈ narrow.chosenRows j.1 := Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,site⟩
  obtain ⟨inside,unmatched⟩ := Finset.mem_sdiff.mp (narrowRows_unmatched blocks pairs width apart narrow j.1 selected)
  have low : (neighbors G x \ blocks j.1).card ≤ highCap := by
    apply Nat.le_of_not_gt
    intro excess
    exact unmatched (covered j.1 (Finset.mem_filter.mpr ⟨inside,excess⟩))
  exact exteriorWeight_le_of_block_exterior (apart := apart) j.1 b x inside (low.trans thresholds)

theorem pair_singleHeavy_endpoint (legal : ∀ b, ComplementMatching.Valid G (blocks b) (pairs b))
    (omitted : B → Finset (Fin (D+1))) (highCap lightCap : Nat) (thresholds : highCap ≤ lightCap)
    (pairLow : ∀ b e, e ∈ pairs b →
      e.1 ∉ ComplementMatching.highExterior G (blocks b) highCap ∨
      e.2 ∉ ComplementMatching.highExterior G (blocks b) highCap)
    (u : PairLayout.ComplementUnit pairs) (b : B) (x y : V)
    (first : x ∈ (pairLayout blocks pairs width apart narrow legal omitted).sources u)
    (other : y ∈ (pairLayout blocks pairs width apart narrow legal omitted).sources u)
    (hx : lightCap < exteriorWeight G (blocks b) x) (hy : lightCap < exteriorWeight G (blocks b) y) : x=y := by
  let P := pairLayout blocks pairs width apart narrow legal omitted
  have hx' : x=u.2.val.1 ∨ x=u.2.val.2 := by simpa [P,PairLayout.sources,pairLayout,PairLayout.ofComplementMatching] using first
  have hy' : y=u.2.val.1 ∨ y=u.2.val.2 := by simpa [P,PairLayout.sources,pairLayout,PairLayout.ofComplementMatching] using other
  have low (v : V) (inside : v ∈ blocks u.1) (notHigh : v ∉ ComplementMatching.highExterior G (blocks u.1) highCap) :
      exteriorWeight G (blocks b) v ≤ lightCap := by
    have localBound : (neighbors G v \ blocks u.1).card ≤ highCap :=
      Nat.le_of_not_gt (fun excess => notHigh (Finset.mem_filter.mpr ⟨inside,excess⟩))
    exact exteriorWeight_le_of_block_exterior (apart := apart) u.1 b v inside (localBound.trans thresholds)
  have firstIn := P.first_in u
  have secondIn := P.other_in u
  rcases pairLow u.1 u.2.val u.2.property with clearsFirst | clearsSecond
  · have firstLow := low u.2.val.1 firstIn clearsFirst
    exact (hx'.resolve_left (fun eq => (Nat.not_le_of_gt hx) (eq.symm ▸ firstLow))).trans
      (hy'.resolve_left (fun eq => (Nat.not_le_of_gt hy) (eq.symm ▸ firstLow))).symm
  · have secondLow := low u.2.val.2 secondIn clearsSecond
    exact (hx'.resolve_right (fun eq => (Nat.not_le_of_gt hx) (eq.symm ▸ secondLow))).trans
      (hy'.resolve_right (fun eq => (Nat.not_le_of_gt hy) (eq.symm ▸ secondLow))).symm

end
end WeakTotalColoring.DenseAssignments
