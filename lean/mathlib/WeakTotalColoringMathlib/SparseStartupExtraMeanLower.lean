import WeakTotalColoringMathlib.SparseStartupActualRowMeans
import WeakTotalColoringMathlib.DenseBlockCrossingNeighbors

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical BigOperators
open FiniteProbability VirtualColoring GraphFinsets

universe u
variable {B : Type u} {n D M P : Nat} {G : Graph (Fin n)}
variable (old : EdgeColoring G (Fin (D+1))) (R : Restrictions B n D)
variable (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool) (owner : Fin n → Option B)
variable (nonempty : ∀ x, 0 < (crossingHeads G bits x).length)
variable (timePositive : 0 < M) (priorityPositive : 0 < P)
variable (extra : (i : Fin n) → FiniteProbability (Fin (D+1) → Bool))
variable (target : Rat) (target0 : 0 ≤ target)

set_option hygiene false in
local notation "Q" => (independentTrials
  (startupTrials old R missing bits nonempty timePositive priorityPositive extra target target0)).toReal
set_option hygiene false in
local notation "rawLaw" => proposalLaw bits nonempty timePositive

theorem extraRawTest_mass_ge_one_sixth (regular : G.Regular D) (D0 : 0 < D)
    (x : Fin n) (e : Fin (D+1) × Fin n) (block : B) (S : Finset (Fin n))
    (owns : owner e.2 = some block)
    (inside : ∀ u ∈ S, owner u = some block)
    (crossing : ∀ u ∈ S, u ∈ crossingHeads G bits e.2)
    (many : (37/100 : ℝ)*(D : ℝ) ≤ (S.card : ℝ))
    (palette : ∀ u ∈ S, ((crossingHeads G bits u).length : ℝ) ≤ (51/100 : ℝ)*(D : ℝ))
    (survives : ∀ u ∈ S, ∀ i : Fin (crossingHeads G bits u).length,
      (21/50 : ℝ) ≤ meanKernel (M := M) old bits i)
    (quiet : (14/25 : ℝ) ≤ (rawLaw).mass (neighborColorQuiet old bits x e.1))
    {ρ : ℝ} (rho0 : 0 ≤ ρ) (small : 2*ρ ≤ 1/2)
    (marginal : ∀ u, 1/((crossingHeads G bits u).length : ℝ) ≤ ρ)
    (coupling : ρ+(D : ℝ)*ρ*quietCouplingError D ρ ≤ 1/500) :
    (1/6 : ℝ) ≤ (rawLaw).mass (extraRawTest old bits owner x e) := by
  let quietEvent := neighborColorQuiet (M := M) old bits x e.1
  let useEvent := headUsedFrom (M := M) old bits S e.2
  have Dpos : (0 : ℝ) < D := by exact_mod_cast D0
  have host : S ⊆ (crossingHeads G bits e.2).toFinset :=
    fun u hu => List.mem_toFinset.mpr (crossing u hu)
  have sites : S.card ≤ D := (Finset.card_le_card host).trans
    ((List.toFinset_card_le _).trans (List.filter_sublist.length_le.trans (regular _).le))
  have headProb := headUsedFrom_mass_lower old bits nonempty timePositive e.2 S crossing
    (by norm_num : (0 : ℝ) ≤ 21/50) palette survives
  have lower : (259/850 : ℝ) ≤ (rawLaw).mass useEvent := by
    calc
      _ = ((37/100 : ℝ)*(D : ℝ))*((21/50 : ℝ)/((51/100 : ℝ)*(D : ℝ))) := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right many (by positivity)).trans headProb
  have covariance := colorQuiet_headUsedFrom_joint_error old bits nonempty timePositive
    (fun u => (regular u).le) rho0 small marginal x e.2 e.1 S
  have capErr : ρ+(S.card : ℝ)*ρ*quietCouplingError D ρ ≤ 1/500 := by
    refine le_trans ?_ coupling
    have card : (S.card : ℝ) ≤ D := by exact_mod_cast sites
    have nonnegative : 0 ≤ ρ*quietCouplingError D ρ := by unfold quietCouplingError; positivity
    simpa only [mul_assoc] using add_le_add (le_refl ρ) (mul_le_mul_of_nonneg_right card nonnegative)
  have actual := (abs_le.mp (covariance.trans capErr)).1
  change -(1/500 : ℝ) ≤ (rawLaw).mass (fun ω => quietEvent ω ∧ useEvent ω) -
    (rawLaw).mass quietEvent*(rawLaw).mass useEvent at actual
  have jointLower : (1/6 : ℝ) ≤ (rawLaw).mass (fun ω => quietEvent ω ∧ useEvent ω) := by
    have product := mul_le_mul quiet lower ((by norm_num : (0 : ℝ) ≤ 259/850))
      ((rawLaw).mass_nonneg quietEvent)
    linarith only [product,actual]
  refine jointLower.trans ((rawLaw).mass_mono_of_event_imp ?_)
  intro raw hit
  obtain ⟨present,u,inSources,toHead,retained⟩ := hit
  exact ⟨⟨block,u,owns,inside u inSources,toHead,retained⟩,present⟩

theorem extraBeforeCoins_startup_mean_lower (x : Fin n) (sites : Finset (Fin (D+1) × Fin n))
    (valid : sites ⊆ extraOptionSites old bits owner x)
    {p : ℝ} (each : ∀ e ∈ sites, p ≤ (rawLaw).mass (extraRawTest old bits owner x e)) :
    (sites.card : ℝ)*p ≤
      (Q).expectation (fun ω => ((extraBeforeCoins old bits owner x ω).card : ℝ)) := by
  rw [extraBeforeCoins_expectation_eq old R missing bits owner nonempty timePositive priorityPositive
    extra target target0 x]
  calc
    _ = ∑ _e ∈ sites, p := by simp
    _ ≤ ∑ e ∈ sites, (rawLaw).mass (extraRawTest old bits owner x e) := Finset.sum_le_sum each
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg valid (fun e _ _ => (rawLaw).mass_nonneg _)

theorem extraOptionSites_card_ge_of_heads (x : Fin n) (S : Finset (Fin n))
    (crossing : ∀ y ∈ S, y ∈ crossingHeads G bits x)
    (inside : ∀ y ∈ S, ∃ b, owner y = some b) :
    S.card ≤ (extraOptionSites old bits owner x).card := by
  refine (Finset.card_le_card (t := (extraOptionSites old bits owner x).image Prod.snd) ?_).trans
    Finset.card_image_le
  intro y hy
  obtain ⟨adj,cut⟩ := (mem_crossingHeads bits x y).mp (crossing y hy)
  refine Finset.mem_image.mpr ⟨(old.color x y adj,y),?_,rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨(mem_crossingOptionSites old bits x _).mpr ⟨⟨adj,rfl⟩,cut⟩,inside y hy⟩

end
end WeakTotalColoring.SparseStartup
