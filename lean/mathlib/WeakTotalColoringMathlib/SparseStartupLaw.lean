import WeakTotalColoringMathlib.SparseStartupNeutral
import WeakTotalColoringMathlib.IndependentTrialFactors

namespace WeakTotalColoring.SparseStartup

noncomputable section
open scoped Classical
open FiniteProbability VirtualColoring PointChoices NarrowCells

universe u v
variable {B : Type u} {n D M P : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1)))
    (R : Restrictions B n D) (missing : Fin n → Fin (D+1)) (bits : Fin n → Bool)
    (nonempty : ∀ x, 0 < (crossingHeads G bits x).length) (timePositive : 0 < M) (priorityPositive : 0 < P)

def neutralEligibleEvent (x : Fin n) (raw : (x : Fin n) → RawDraw G bits M x) : Bool :=
  decide (NeutralEligible old R missing (proposalsOf old bits raw) (fun v w => earlierDraw bits (raw v) (raw w)) x)

def neutralFirstEvent (x : Fin n) (priority : Fin n → Fin P) : Bool :=
  decide (NeutralFirst (G := G) missing priority x)

def beforeThinningMass (x : Fin n) : Rat :=
  (independentTrials (rowTrials bits nonempty timePositive)).mass (neutralEligibleEvent old R missing bits x) *
    (independentTrials (fun _ : Fin n => uniformFin P priorityPositive)).mass (neutralFirstEvent (G := G) missing x)

theorem beforeThinningMass_nonneg (x : Fin n) : 0 ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x :=
  mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)

/-- The coin is fixed from the graph, old coloring and cut before proposals
or priorities are drawn. -/
def thinningProbability (target : Rat) (x : Fin n) : Rat :=
  min 1 (target / beforeThinningMass old R missing bits nonempty timePositive priorityPositive x)

theorem thinningProbability_nonneg {target : Rat} (nonnegative : 0 ≤ target) (x : Fin n) :
    0 ≤ thinningProbability old R missing bits nonempty timePositive priorityPositive target x :=
  le_min (by norm_num) (div_nonneg nonnegative (beforeThinningMass_nonneg old R missing bits nonempty timePositive priorityPositive x))

theorem thinningProbability_le_one (target : Rat) (x : Fin n) :
    thinningProbability old R missing bits nonempty timePositive priorityPositive target x ≤ 1 :=
  min_le_left _ _

theorem thinningProbability_le_of_mass_ge {target lower : Rat} (nonnegative : 0 ≤ target) (positive : 0 < lower)
    (x : Fin n) (pre : lower ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x) :
    thinningProbability old R missing bits nonempty timePositive priorityPositive target x ≤ target/lower :=
  (min_le_right _ _).trans (div_le_div_of_nonneg_left nonnegative positive pre)

variable {E : Fin n → Type v}

/-- Priority and optional added randomness are independent of raw draws and
thinning coins, at every site and across sites. -/
abbrev StartupDraw (G : Graph (Fin n)) (bits : Fin n → Bool) (M P : ℕ) (E : Fin n → Type v) (x : Fin n) :=
  NarrowDraw G bits M x × (Fin P × E x)

variable (extra : (x : Fin n) → FiniteProbability (E x))
    (target : Rat) (nonnegative : 0 ≤ target)

def startupTrials (x : Fin n) : FiniteProbability (StartupDraw G bits M P E x) :=
  (narrowTrials bits nonempty timePositive
    (thinningProbability old R missing bits nonempty timePositive priorityPositive target)
    (thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive nonnegative)
    (thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target) x).product
      ((uniformFin P priorityPositive).product (extra x))

/-- A source uses one independent coin for each possible extra option. -/
def extraOptionTrials (rate : Fin n → Rat) (lower : ∀ x, 0 ≤ rate x) (upper : ∀ x, rate x ≤ 1)
    (x : Fin n) : FiniteProbability (Fin (D+1) → Bool) :=
  independentTrials (fun _ : Fin (D+1) => bernoulli (rate x) (lower x) (upper x))

theorem extraOptionTrials_mass (rate : Fin n → Rat) (lower : ∀ x, 0 ≤ rate x) (upper : ∀ x, rate x ≤ 1)
    (x : Fin n) (c : Fin (D+1)) :
    (extraOptionTrials rate lower upper x).mass (fun a => a c) = rate x :=
  (mass_coordinate (fun _ : Fin (D+1) => bernoulli (rate x) (lower x) (upper x)) c id).trans (mass_bernoulli_true _ _ _)

def startupSelection (ω : (x : Fin n) → StartupDraw G bits M P E x) (absent : ∀ x, old.IsMissing x (missing x)) : Selection old :=
  selectionOf old R missing bits (fun x => (ω x).1) (fun x => (ω x).2.1) absent

theorem startupSelection_origins (ω : (x : Fin n) → StartupDraw G bits M P E x) (absent : ∀ x, old.IsMissing x (missing x)) :
    Layout.EarlyOrigins old R.sparse (proposalsOf old bits (fun x => (ω x).1.1)) missing
      (fun x => (ω x).1.2) (startupSelection old R missing bits ω absent) :=
  selectionOf_origins old R missing bits _ _ absent

def assignedNeutral (x : Fin n) (ω : (x : Fin n) → StartupDraw G bits M P E x) : Bool :=
  neutralEligibleEvent old R missing bits x (fun y => (ω y).1.1) && (ω x).1.2 &&
    neutralFirstEvent (G := G) missing x (fun y => (ω y).2.1)

theorem assignedNeutral_eq_true (x : Fin n) (ω : (x : Fin n) → StartupDraw G bits M P E x) :
    assignedNeutral old R missing bits x ω = true ↔
      NeutralSelected old R missing (proposalsOf old bits (fun y => (ω y).1.1))
        (fun v w => earlierDraw bits (ω v).1.1 (ω w).1.1) (fun y => (ω y).2.1) (fun y => (ω y).1.2) x := by
  simp only [assignedNeutral,neutralEligibleEvent,neutralFirstEvent,NeutralSelected,Bool.and_eq_true,decide_eq_true_eq]
  tauto

local notation "prob" => thinningProbability old R missing bits nonempty timePositive priorityPositive target
local notation "prob0" => thinningProbability_nonneg old R missing bits nonempty timePositive priorityPositive nonnegative
local notation "prob1" => thinningProbability_le_one old R missing bits nonempty timePositive priorityPositive target

theorem assignedNeutral_mass_formula (x : Fin n) :
    (independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative)).mass
      (assignedNeutral old R missing bits x) =
        beforeThinningMass old R missing bits nonempty timePositive priorityPositive x * prob x := by
  let rawLaw := rowTrials bits nonempty timePositive
  let thinning (y : Fin n) := bernoulli (prob y) (prob0 y) (prob1 y)
  let pri (y : Fin n) := uniformFin P priorityPositive
  let eligible := neutralEligibleEvent old R missing bits (M := M) x
  let first := neutralFirstEvent (G := G) missing (P := P) x
  let coin (a : Fin n → Bool) := a x
  change (independentTrials (fun y => ((rawLaw y).product (thinning y)).product ((pri y).product (extra y)))).mass
    (fun a => (eligible (fun y => (a y).1.1) && coin (fun y => (a y).1.2)) && first (fun y => (a y).2.1)) = _
  rw [mass_independentTrials_product_and (fun y => (rawLaw y).product (thinning y))
    (fun y => (pri y).product (extra y)) (fun a => eligible (fun y => (a y).1) && coin (fun y => (a y).2))
    (fun a => first (fun y => (a y).1)),
    mass_independentTrials_product_and rawLaw thinning eligible coin,mass_independentTrials_product_fst pri extra first]
  have massCoin : (independentTrials thinning).mass coin = prob x :=
    (mass_coordinate thinning x id).trans (mass_bernoulli_true _ _ _)
  rw [massCoin]
  change _ = ((independentTrials rawLaw).mass eligible * (independentTrials pri).mass first) * prob x
  ring

/-- Wherever the pre-thinning rate is at least the requested rate, the
realized missing-color assignment has exactly the requested probability. -/
theorem assignedNeutral_mass_eq (x : Fin n)
    (pre : target ≤ beforeThinningMass old R missing bits nonempty timePositive priorityPositive x) :
    (independentTrials (startupTrials old R missing bits nonempty timePositive priorityPositive extra target nonnegative)).mass
      (assignedNeutral old R missing bits x) = target := by
  rw [assignedNeutral_mass_formula]
  let a := beforeThinningMass old R missing bits nonempty timePositive priorityPositive x
  change a * min 1 (target/a) = target
  have ha : 0 ≤ a := beforeThinningMass_nonneg old R missing bits nonempty timePositive priorityPositive x
  rcases ha.eq_or_lt with hzero | hpos
  · have ht : target = 0 := le_antisymm (hzero.symm ▸ pre) nonnegative
    rw [← hzero,ht,zero_mul]
  · rw [min_eq_right ((div_le_one hpos).mpr pre)]
    field_simp

end
end WeakTotalColoring.SparseStartup
