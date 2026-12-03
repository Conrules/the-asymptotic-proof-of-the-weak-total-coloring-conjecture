import WeakTotalColoringMathlib.VirtualColorRequests
import WeakTotalColoringMathlib.FiniteProductComparison
import WeakTotalColoringMathlib.FiniteProbabilityProducts
import WeakTotalColoringMathlib.FiniteResamplingReal

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical BigOperators
open FiniteProbability RealFiniteProbability GraphFinsets

variable {n D M : Nat} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M)

theorem colorCarrier_moments (c : Fin (D+1)) (root : Fin n) (degree : G.degree root ≤ D)
    {ρ : ℝ} (rho0 : 0 ≤ ρ)
    (marginal : ∀ w, 1/((crossingHeads G bits w).length : ℝ) ≤ ρ) :
    let P := (FiniteProbability.independentTrials (rowTrials bits nonempty timePositive)).toReal
    let L (raw : (w : Fin n) → RawDraw G bits M w) : ℝ := (colorCarriers old bits c root raw).card
    P.expectation L ≤ (D : ℝ)*ρ ∧ P.expectation (fun raw => L raw^2) ≤ (D : ℝ)*ρ+((D : ℝ)*ρ)^2 := by
  let trial := rowTrials bits nonempty timePositive
  let P := (FiniteProbability.independentTrials trial).toReal
  let S := neighbors G root
  let event (w : Fin n) (a : RawDraw G bits M w) := drawnColor old bits w a = c
  let f (w : Fin n) (raw : (w : Fin n) → RawDraw G bits M w) : ℝ :=
    @ite ℝ (event w (raw w)) (Classical.propDecidable _) 1 0
  let p (w : Fin n) : ℝ := (trial w).toReal.mass (event w)
  let L (raw : (w : Fin n) → RawDraw G bits M w) : ℝ := (colorCarriers old bits c root raw).card
  have layout (raw : (w : Fin n) → RawDraw G bits M w) : L raw = ∑ w ∈ S, f w raw := by
    let pred (w : Fin n) := event w (raw w)
    letI : DecidablePred pred := fun _ => Classical.propDecidable _
    have identical : colorCarriers old bits c root raw = S.filter pred := by
      ext w
      simp only [colorCarriers,Finset.mem_filter,pred,event,S]
    calc
      L raw = ((S.filter pred).card : ℝ) := by dsimp only [L]; rw [identical]
      _ = ∑ w ∈ S.filter pred, (1 : ℝ) := by simp
      _ = ∑ w ∈ S, f w raw := Finset.sum_filter (s := S) pred (fun _ => 1)
  have exactMean (w : Fin n) : P.expectation (f w) = p w := by
    change P.mass (fun ω => event w (ω w)) = _
    exact independentTrials_real_mass_coordinate trial w (event w)
  have p0 (w : Fin n) : 0 ≤ p w := (trial w).toReal.mass_nonneg _
  have bound : (∑ w ∈ S, p w) ≤ (D : ℝ)*ρ := by
    calc
      _ ≤ ∑ _w ∈ S, ρ := Finset.sum_le_sum fun w _ =>
        (rowTrial_color_mass_le old bits nonempty timePositive w c).trans (marginal w)
      _ ≤ _ := by
        dsimp only [S]
        rw [Finset.sum_const,nsmul_eq_mul,neighbors_card]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr degree) rho0
  have total0 : 0 ≤ ∑ w ∈ S, p w := Finset.sum_nonneg fun w _ => p0 w
  have first : P.expectation L = ∑ w ∈ S, p w := by
    simp_rw [show L = (fun raw => ∑ w ∈ S, f w raw) from funext layout,
      expectation_finset_sum,exactMean]
  have joint (i j : Fin n) :
      P.expectation (fun ω => f i ω*f j ω) ≤ (if i=j then p i else 0)+p i*p j := by
    by_cases ij : i=j
    · subst j
      have same : (fun ω => f i ω*f i ω) = f i := by
        funext ω
        by_cases h : event i (ω i) <;> simp [f,h]
      rw [same,exactMean,if_pos rfl]
      exact le_add_of_nonneg_right (mul_nonneg (p0 i) (p0 i))
    · have eq : (fun ω => f i ω*f j ω) = fun ω =>
          @ite ℝ (event i (ω i) ∧ event j (ω j)) (Classical.propDecidable _) 1 0 := by
        funext ω
        by_cases a : event i (ω i) <;> by_cases b : event j (ω j) <;> simp [f,a,b]
      rw [eq,if_neg ij,zero_add]
      exact (mass_two_trial_coordinates trial ij (event i) (event j)).le
  have squared : (fun raw => L raw ^ 2) =
      fun raw => ∑ i ∈ S, ∑ j ∈ S, f i raw*f j raw := by
    funext raw
    rw [layout,pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have second : P.expectation (fun raw => L raw^2) ≤ (∑ w ∈ S, p w)+(∑ w ∈ S, p w)^2 := by
    rw [squared,expectation_finset_sum]
    simp_rw [expectation_finset_sum]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((if i=j then p i else 0)+p i*p j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => joint i j
      _ = ∑ i ∈ S, (p i+p i*(∑ j ∈ S, p j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ ne
          simp [Ne.symm ne]
        · exact fun hn => False.elim (hn hi)
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,pow_two]
  change P.expectation L ≤ _ ∧ P.expectation (fun raw => L raw^2) ≤ _
  exact ⟨first.trans_le bound, second.trans (add_le_add bound (pow_le_pow_left₀ total0 bound 2))⟩

end
end WeakTotalColoring.VirtualColoring
