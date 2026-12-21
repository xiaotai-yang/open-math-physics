import JointAreaLaws.Segment.Row

/-! From bounded local terms to a valid circuit layout and the pressure comparison at every group. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Step Stitch Conditioning
variable {I A : Type} [LinearOrder I] [Fintype I] [Fintype A] [DecidableEq A] [Nonempty A]
    {k u : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {b w : ℝ} {p : Perm I} {M : I → Row A W}

structure Open (M : I → Row A W) (p : Perm I) : Prop where
  advance : ∀ i,(M i).bond ≠ 0 → i < p i
  next : ∀ i,(M i).bond ≠ 0 → ∀ j,i < j → p i ≤ j

structure Grouped (M : I → Row A W) (p : Perm I) (b : ℝ) : Prop where
  cost : ∀ i,(M i).Valid b
  path : Open M p
  nonneg : 0 ≤ b

namespace Grouped
variable (h : Grouped M p b)

def line (h : Grouped M p b) : Line I (Cell A W) (Cell A W) (Cell A W) where
  p := p
  site i := (M i).group.value
  edge i := (M i).inter
  good i := (h.cost i).adjoint
  adj i := (h.cost i).edgeOK.1

include h

omit [Fintype I] in
theorem layout : Layout h.line (fun i => (M i).group) (2*b) := by
  refine ⟨fun _ => rfl,fun i => (h.cost i).cost,fun i => (h.cost i).edgeOK.2.trans ?_⟩
  linarith [h.nonneg]

omit [Fintype I] [Nonempty A] [∀ (i : Fin k), Nonempty (W i)] in
theorem edges : Edges h.line (fstView A A W) (fstView A A W) b := by
  have hh (i : I) (he : h.line.edge i ≠ 0) : (M i).bond ≠ 0 := by
    intro hb
    exact he (by simp [line,Row.inter,hb])
  refine ⟨fun i => (h.cost i).edgeOK.2,fun i he => h.path.advance i (hh i he),
    fun i he => h.path.next i (hh i he),?_,?_⟩
  · intro i
    exact ⟨flip _ _ (extend _ (fstView A A W) (flip _ _ (M i).bond)),rfl⟩
  intro i
  refine ⟨flip _ _ (extend _ (fstView A A W) (flip _ _ (flip _ _ (M i).bond))),?_⟩
  exact (edge_reverse _ _ _).symm

def radius (A : Type) [Fintype A] (W : Fin k → Type) [∀ i,Fintype (W i)] (b : ℝ) :=
  4*(2*b+3*(2*b)+log (Fintype.card (Cell A W × Cell A W)))

def charge (A : Type) [Fintype A] (W : Fin k → Type) [∀ i,Fintype (W i)] (b : ℝ) (u : ℕ) :=
  allowance (Cell A W) b u+allowance (Cell A W) b u+1

theorem splits (hw : 0 < w) (hu : 0 < u) (hk : k = 8*(2*u))
    {a : ℝ} (ha : radius A W b ≤ a)
    {P : I → Field.Pair (Cell A W) (Cell A W)} (hp : Legal P) (i : I) :
    Splittable h.line w a (charge A W b u) P i :=
  h.edges.accessible i hp hw ((h.cost i).left_port hu hk) ((h.cost i).right_port hu hk)
    (M i).value (h.cost i).cost.norm ha le_rfl

theorem finish (hw : 0 < w) (hu : 0 < u) (hk : k = 8*(2*u))
    {q : Params (Cell A W) (Cell A W)} (hq : q.Valid) (ha : radius A W b ≤ q.bound)
    {s : Params.Scores I (Cell A W) (Cell A W)} (hs : q.Correct h.line w s)
    {P : I → Field.Pair (Cell A W) (Cell A W)} (hp : Ready q.bound P)
    {l : List I} (hl : ∀ i,i ∈ l) {ε B : ℝ} {n : ℕ} (he : 0 < ε) (he' : ε ≤ 1)
    (hm : l.length*(tax (Cell A W) w*exp (charge A W b u)) ≤ ε/8)
    (hb : Flags.mass (Conditioning.weight h.line w P) ≤ exp B * Conditioning.weight h.line w P ∅)
    (hn : B-log (ε/2) ≤ n/2) :
    let Q := q.improve s l n P
    Ready q.bound Q ∧ Flags.mass (Conditioning.weight h.line w Q) ≤ (1+ε)*Conditioning.weight h.line w Q ∅ :=
  Params.finish hq hw le_rfl (fun _ hx i => h.splits hw hu hk ha hx.1 i) hs hp hl he he' hm hb hn

end Grouped


end JointAreaLaws.Segment
