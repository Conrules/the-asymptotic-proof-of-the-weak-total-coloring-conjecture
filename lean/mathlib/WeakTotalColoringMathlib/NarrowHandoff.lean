import WeakTotalColoringMathlib.NarrowEligibilityScopes
import WeakTotalColoringMathlib.NarrowHalfCapacity
import WeakTotalColoringMathlib.NarrowPaperBounds

namespace WeakTotalColoring.NarrowCells.Layout

noncomputable section
open scoped Classical BigOperators
open FiniteProbability PointChoices VirtualColoring GraphFinsets

universe u v w
variable {B : Type u} [DecidableEq B] [Fintype B]
    {n D : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (L : Layout B (Fin n) (Fin (D+1))) (sparse : Finset (Fin n)) (missing : Fin n → Fin (D+1))

/-- Deterministic size and degree estimates coming from the complement pairing
and the old coloring. Capacity is calculated after the early sample. -/
structure NarrowGeometry (width : B → ℕ) (d K Kmiss Amax Cmax : ℕ) : Prop where
  sparse_outside : ∀ x ∈ sparse, ∀ b, x ∉ L.block b
  degree : ∀ x, G.degree x ≤ D
  density_positive : 0 < d
  raw_density : ∀ b, 0 < L.need b →
    (L.need b : ℝ)*d ≤ (3/5 : ℝ)*((L.raw old b).card : ℝ)
  raw_slack : ∀ b, 0 < L.need b →
    2*(L.need b : ℝ)*(width b+4*(L.narrowColors b).card : ℝ) ≤ (3/5 : ℝ)*((L.raw old b).card : ℝ)
  raw_count : ∀ b, (L.raw old b).card ≤ Amax
  column_count : ∀ b c, ((L.raw old b).filter (fun e => e.2 = c)).card ≤ width b
  color_count : ∀ b, (L.narrowColors b).card ≤ Cmax
  exterior : ∀ b x, x ∈ L.goodRows b → (L.exteriorNeighbors (G := G) b x).card ≤ K
  missing_count : ∀ x c, ((neighbors G x).filter (fun y => missing y = c)).card ≤ Kmiss
  pair_budget : 16*(K:ℝ)*(2/(d:ℝ)) ≤ 1/8

theorem exists_result_of_eligible_three_fifths (early : Selection old)
    (width : B → ℕ) (d K Kmiss Amax Cmax : ℕ)
    (geo : L.NarrowGeometry old sparse missing width d K Kmiss Amax Cmax)
    (whereEarly : ∀ x, early.Domain x → x ∈ sparse)
    (enough : ∀ b, 0 < L.need b → (3/5 : ℝ)*((L.raw old b).card : ℝ) ≤ (L.eligible old early b).card) :
    ∃ result : L.Result old early,
      L.PaperScoreBounds old early sparse missing D K Kmiss Amax Cmax (2/(d:Rat)) result := by
  have inside (b : B) : L.eligible old early b ⊆ L.raw old b :=
    fun e he => ((L.mem_eligible old early b e).mp he).1
  have column (b : B) (c : Fin (D+1)) :
      ((L.eligible old early b).filter (fun e => e.2 = c)).card ≤ width b :=
    (Finset.card_le_card (fun e he => Finset.mem_filter.mpr
      ⟨inside b (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)).trans (geo.column_count b c)
  have density (b : B) (hb : 0 < L.need b) : L.need b * d ≤ (L.eligible old early b).card := by
    exact_mod_cast (geo.raw_density b hb).trans (enough b hb)
  have positive (b : B) (hb : 0 < L.need b) : 0 < (L.eligible old early b).card :=
    (Nat.mul_pos hb geo.density_positive).trans_le (density b hb)
  have slack (b : B) (hb : 0 < L.need b) :
      L.need b*(width b+4*(L.narrowColors b).card) ≤ (L.eligible old early b).card/2 := by
    have twice : 2*L.need b*(width b+4*(L.narrowColors b).card) ≤ (L.eligible old early b).card := by
      exact_mod_cast (geo.raw_slack b hb).trans (enough b hb)
    have h : 2*(L.need b*(width b+4*(L.narrowColors b).card)) ≤ (L.eligible old early b).card := by
      simpa only [Nat.mul_assoc] using twice
    omega
  let cap := L.halfCapacity old early width column positive slack
  have half (b : B) (_ : 0 < L.need b) :
      (L.eligible old early b).card ≤ 2*cap.minimum b :=
    L.halfCapacity_minimum old early width column positive slack b
  apply L.exists_result_with_paper_bounds old early cap (fun x hx => geo.sparse_outside x (whereEarly x hx))
    sparse missing D K Kmiss Amax Cmax (2/(d:Rat)) (by positivity) geo.degree
    (cap.slotRatio_le d geo.density_positive half density) half geo.exterior
    (fun b => (Finset.card_le_card (inside b)).trans (geo.raw_count b)) geo.color_count geo.missing_count
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using geo.pair_budget

variable {M : ℕ} (bits : Fin n → Bool) {T : Type v} [DecidableEq T] {Ω : Fin n → Type w}

/-- The early sparse assignments and narrow cells are selected jointly with
the sparse count tests, followed by the quantitative narrow selection. -/
theorem exists_joint_narrow_result
    (trials : (x : Fin n) → FiniteProbability (Ω x)) (project : (x : Fin n) → Ω x → NarrowDraw G bits M x)
    (auxiliary : Finset T) (auxScope : T → Finset (Fin n)) (auxBad : T → ((x : Fin n) → Ω x) → Bool)
    (U rows columns : ℕ) (mass : Rat) (blockSize : ∀ b, 0 < L.need b → (L.block b).card ≤ U)
    (auxRow : ∀ t ∈ auxiliary, (auxScope t).card ≤ rows)
    (auxCol : ∀ x, (auxiliary.filter (fun t => x ∈ auxScope t)).card ≤ columns)
    (auxLocal : ∀ t ∈ auxiliary, FiniteProbability.DependsOn (auxBad t) (fun x => x ∈ auxScope t))
    (tail : ∀ b, 0 < L.need b → ∀ kind,
      (independentTrials trials).mass (fun ω => rawLossBad old bits L sparse missing kind b (fun x => project x (ω x))) ≤ mass)
    (auxTail : ∀ t ∈ auxiliary, (independentTrials trials).mass (auxBad t) ≤ mass)
    (small : 4*mass*(((max (U*D) rows)*(3*D+columns) : ℕ) + 1 : Rat) ≤ 1)
    (early : ((x : Fin n) → Ω x) → Selection old)
    (origins : ∀ ω, (∀ t ∈ auxiliary, auxBad t ω = false) →
      EarlyOrigins old sparse (proposalsOf old bits (fun x => (project x (ω x)).1)) missing
        (fun x => (project x (ω x)).2) (early ω))
    (width : B → ℕ) (d K Kmiss Amax Cmax : ℕ)
    (geo : L.NarrowGeometry old sparse missing width d K Kmiss Amax Cmax) :
    ∃ ω, (∀ t ∈ auxiliary, auxBad t ω = false) ∧
      ∃ result : L.Result old (early ω),
        L.PaperScoreBounds old (early ω) sparse missing D K Kmiss Amax Cmax (2/(d:Rat)) result := by
  let active := (Finset.univ : Finset B).filter (fun b => 0 < L.need b)
  obtain ⟨ω,hLoss,hAux⟩ := exists_avoids_rawLosses_and_auxiliary old bits L sparse missing trials project active
    auxiliary auxScope auxBad U rows columns mass geo.degree (fun b hb => blockSize b (Finset.mem_filter.mp hb).2)
    auxRow auxCol auxLocal (fun b hb => tail b (Finset.mem_filter.mp hb).2) auxTail small
  have hOrigins := origins ω hAux
  refine ⟨ω,hAux,L.exists_result_of_eligible_three_fifths old sparse missing (early ω)
    width d K Kmiss Amax Cmax geo hOrigins.sparse_only ?_⟩
  intro b hb
  exact eligible_three_fifths_of_avoids old bits L sparse missing b (fun x => project x (ω x))
    (early ω) hOrigins (hLoss b (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩))

end
end WeakTotalColoring.NarrowCells.Layout
