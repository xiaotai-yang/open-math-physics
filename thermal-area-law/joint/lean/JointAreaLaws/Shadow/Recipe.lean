import JointAreaLaws.Shadow.Group
import JointAreaLaws.Shadow.Bond
import JointAreaLaws.Shadow.Compress
import JointAreaLaws.Field.Tag

/-! Constructing the elementary core table and both exterior legs from the local gate inputs. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Step Channel
variable {I J A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {G : Gauge I}
    {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (X i)] [∀ i,Nonempty (Y i)]
    {S : Shape G X} {T : Shape G Y} {U : Shape G (fun _ => A)}
    {k : I → ℕ} {W : ∀ i,Fin (k i) → Type}
    [∀ i j,Fintype (W i j)] [∀ i j,DecidableEq (W i j)] [∀ i j,Nonempty (W i j)]
    {V : Shape G (fun i => Layer (W i))}
    {L : ∀ i,Field.Group (X i) (Y i) A A (W i)}
    {P : ∀ i,Field.Pair (X i) (Y i)} {a b c : I → ℝ} {soft : Bool}
    {e : Code.Order A} {d : I → ℕ} [∀ i,NeZero (d i)]
    {R : ∀ i,Field.Schedule A A (W i) (d i)} {z : I → ℂ} {r : I → ℝ}
    {F : Shape G (fun i => Fin (d i))}

structure Recipe (G : Gauge I) (R : ∀ i,Field.Schedule A A (W i) (d i)) : Prop where
  dim : Calc G.C d
  cap : Small G.w d
  power : Calc G.C fun i => (R i).power
  depth : Small G.w fun i => (R i).power
  left : ∀ j,Calc G.C (fun i => ((R i).left j).val)
  right : ∀ j,Calc G.C (fun i => ((R i).right j).val)
  weight : Acc G fun i => (R i).weight
  weight_inv : Moderate G.w fun i => (R i).weight⁻¹
  threshold : Acc G fun i => (R i).threshold
  threshold_inv : Moderate G.w fun i => (R i).threshold⁻¹
  budget : Moderate G.w fun i => exp (R i).budget
  range : Moderate G.w fun i =>
    exp (Kernel.ticks (R i).power*((R i).ends+(R i).ends+(R i).budget))

def Recipe.labels (h : Recipe G R) := Shape.interval (G := G) h.dim h.cap
def Recipe.levels (h : Recipe G R) := Shape.interval (G := G) h.power h.depth

omit [Fintype A] [DecidableEq A] [Nonempty A] [(i : I) → (j : Fin (k i)) → Fintype (W i j)] [(i : I) → (j : Fin (k i)) → DecidableEq (W i j)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] [∀ (i : I), NeZero (d i)] in
theorem Recipe.lift (h : Recipe G R) (he : Extension G.C D f) :
    Recipe (G.lift he) (fun j => R (f j)) :=
  ⟨he.lift h.dim,h.cap.reindex f,he.lift h.power,h.depth.reindex f,fun j => he.lift (h.left j),
    fun j => he.lift (h.right j),h.weight.lift he,h.weight_inv.pull f,h.threshold.lift he,
    h.threshold_inv.pull f,h.budget.pull f,h.range.pull f⟩

structure Primitive (F : Shape G (fun i => Fin (d i))) (S : Shape G X) (T : Shape G Y)
    {C : I → Type} [∀ i,Fintype (C i)] (Z : Shape G C) (Q : ∀ i,Node (d i) (C i) (X i) (Y i)) :
    Prop where
  start : Cube F F Z fun i => (Q i).start
  l : Values F fun i x => (Q i).l x
  r : Values F fun i x => (Q i).r x
  L : Matrices F S S fun i => (Q i).L
  R : Matrices F T T fun i => (Q i).R

omit [Nonempty A] [(i : I) → DecidableEq (X i)] [(i : I) → DecidableEq (Y i)] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] [∀ (i : I), NeZero (d i)] in
theorem construct {P : ∀ i,Side (Fin (d i)) (X i) A} {Q : ∀ i,Side (Fin (d i)) (Y i) A}
    {M : ∀ i,Step.Terms (Space A A (W i))}
    (hl : Endpoint S U F P) (hr : Endpoint T U F Q)
    (h : Grid (U.core V) (U.core V) (fun i => Step.interior (M i) (z i)))
    (B : ∀ i,ℕ → Scan.Level (d i)) :
    Primitive F S T (U.core V) fun i => Step.node (P i) (Q i) (M i) (z i) (B i) := by
  have hp : Cube F F (U.core V)
      (fun i => Step.controlled (M i) (z i) (P i).inside (Q i).inside) := by
    apply Cube.intro
    intro J D f a b x y he ha hb hx hy
    have hu := (hl.inside.lift he).get ha
    have hv := (hr.inside.lift he).get hb
    have hg := pin hu hv (V.lift he)
    have hm : Grid ((U.lift he).core (V.lift he)) ((U.lift he).core (V.lift he))
        (fun i => Step.interior (M (f i)) (z (f i))) := h.lift he
    exact (hg.mul hm).get hx hy
  exact ⟨hp.scale hl.weight hr.weight,hl.weight,hr.weight,hl.outside,hr.outside⟩

omit [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I), NeZero (d i)] in
theorem Recipe.primitive (h : Recipe G R) (hg : Shifted S T (Shape.fixed G e) V L soft P)
    (hz : Near G z)
    (hf : ∀ i,(R i).Fits (a i) (c i) (r i))
    (hc : ∀ i,(L i).Cost (a i))
    (hp : ∀ i,Field.Group.Controlled soft (P i) (L i).value (c i))
    (ht : ∀ i,‖z i‖ ≤ r i) (B : ∀ i,ℕ → Scan.Level (d i)) :
    Primitive h.labels S T ((Shape.fixed G e).core V)
      (fun i => (R i).tag (L i) soft (P i) (z i) (B i)) := by
  have hl := endpoint (m := fun i => (R i).left) h.dim h.cap h.left hg.first hz.neg h.weight
    (fun i => (hf i).positive) h.weight_inv
  have hr := endpoint (m := fun i => (R i).right) h.dim h.cap h.right hg.last hz.neg h.weight
    (fun i => (hf i).positive) h.weight_inv
  exact construct hl hr (hg.core.evolution hz.neg
    (fun i x hx => ((hc i).local_core x hx).2)
    (fun i => ((hf i).steps (hc i) (hp i) (ht i)).1) h.budget) B


end JointAreaLaws.Shadow
