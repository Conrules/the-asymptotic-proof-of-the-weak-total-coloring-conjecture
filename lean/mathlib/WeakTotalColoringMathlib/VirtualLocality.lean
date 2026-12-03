import WeakTotalColoringMathlib.VirtualProposalMarginals
import WeakTotalColoringMathlib.GraphBalls

namespace WeakTotalColoring.VirtualColoring

noncomputable section
open scoped Classical
open GraphFinsets

variable {n D M : ℕ} {G : Graph (Fin n)} (old : EdgeColoring G (Fin (D+1))) (bits : Fin n → Bool)
    (J : Graph (Fin n)) (contains : ∀ {x y}, G.Adj x y → J.Adj x y)

include contains

/-- For a proposal at x, every possible interfering raw source is at
distance at most two, including all possible contenders for its head. -/
theorem retainedAt_iff_of_agrees (x : Fin n) (a b : (v : Fin n) → RawDraw G bits M v)
    (agree : ∀ y ∈ ball J 2 x, a y = b y) :
    retainedAt old bits a x ↔ retainedAt old bits b x := by
  have forward (first next : (v : Fin n) → RawDraw G bits M v)
      (same : ∀ y ∈ ball J 2 x, first y = next y) (kept : retainedAt old bits first x) :
      retainedAt old bits next x := by
    intro y conflict earlier
    have listed : y ∈ ball J 2 x := by
      rcases conflict with ⟨edge,_⟩ | ⟨_,eq⟩
      · exact ball_step J (contains edge) (self_mem_ball J 1 y)
      · have sameHead : drawnHead bits x (next x) = drawnHead bits y (next y) := eq
        have yToHead := (drawnCell old bits y (next y)).1
        have headToY : G.Adj (drawnHead bits x (next x)) y := sameHead.symm ▸ G.adj_symm yToHead
        exact ball_step J (contains (drawnCell old bits x (next x)).1) (edge_mem_ball_one J (contains headToY))
    have eqX := same x (self_mem_ball J 2 x)
    have eqY := same y listed
    exact kept y (by simpa only [Proposals.Interferes,proposalsOf,← eqX,← eqY] using conflict)
      (by simpa only [← eqX,← eqY] using earlier)
  exact ⟨forward a b agree,forward b a (fun y hy => (agree y hy).symm)⟩

/-- A test of any retained request to one given head reads distance three
around that head. The allowed sources can be any fixed set. -/
theorem retained_head_request_iff_of_agrees (head : Fin n) (allowed : Fin n → Prop)
    (a b : (v : Fin n) → RawDraw G bits M v)
    (agree : ∀ y ∈ ball J 3 head, a y = b y) :
    (∃ y, allowed y ∧ drawnHead bits y (a y) = head ∧ retainedAt old bits a y) ↔
    (∃ y, allowed y ∧ drawnHead bits y (b y) = head ∧ retainedAt old bits b y) := by
  have forward (first next : (v : Fin n) → RawDraw G bits M v) (same : ∀ y ∈ ball J 3 head, first y = next y)
      (test : ∃ y, allowed y ∧ drawnHead bits y (first y) = head ∧ retainedAt old bits first y) :
      ∃ y, allowed y ∧ drawnHead bits y (next y) = head ∧ retainedAt old bits next y := by
    obtain ⟨y,allow,toHead,kept⟩ := test
    have edge : J.Adj head y := contains (G.adj_symm (toHead ▸ (drawnCell old bits y (first y)).1))
    have agreesOn : ∀ v ∈ ball J 2 y, first v = next v := fun v hv => same v (ball_step J edge hv)
    exact ⟨y,allow,(agreesOn y (self_mem_ball J 2 y)) ▸ toHead,
      (retainedAt_iff_of_agrees old bits J contains y first next agreesOn).mp kept⟩
  exact ⟨forward a b agree,forward b a (fun y hy => (agree y hy).symm)⟩

theorem headUsed_iff_of_agrees (head : Fin n) (a b : (v : Fin n) → RawDraw G bits M v)
    (agree : ∀ y ∈ ball J 3 head, a y = b y) : headUsed old bits a head ↔ headUsed old bits b head := by
  simpa only [true_and,headUsed] using retained_head_request_iff_of_agrees old bits J contains head (fun _ => True) a b agree

end
end WeakTotalColoring.VirtualColoring
