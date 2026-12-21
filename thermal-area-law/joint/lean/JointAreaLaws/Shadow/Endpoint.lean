import JointAreaLaws.Shadow.Pad
import JointAreaLaws.Shadow.Powers

/-! The label containing the identity and the matrix units on a fixed endpoint. Unused labels are zero. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Step
variable {I A : Type} [Fintype A] [DecidableEq A] {G : Gauge I} {X : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] {S : Shape G X}
    {e : Code.Order A} {d : I → ℕ} {m : ∀ i,Side.Alpha A ↪ Fin (d i)}
    {q : I → ℝ} {z : I → ℂ} {P : ∀ i,Op (X i × A)}

structure Endpoint (S : Shape G X) (U : Shape G (fun _ => A))
    (F : Shape G (fun i => Fin (d i))) (L : ∀ i,Side (Fin (d i)) (X i) A) : Prop where
  weight : Values F fun i x => (L i).weight x
  inside : Matrices F U U fun i => (L i).inside
  outside : Matrices F S S fun i => (L i).outside

omit [DecidableEq A] in
theorem fixed_index (e : Code.Order A) (G : Gauge I) (a : A) :
    (Shape.fixed G e).index (fun _ => a) := Calc.const G.C (e a).val

omit [(i : I) → DecidableEq (X i)] [DecidableEq A] in
theorem isolate (h : Grid (S.prod (Shape.fixed G e)) (S.prod (Shape.fixed G e)) P)
    (a b : A) : Grid S S fun i => Side.part (P i) a b := by
  apply Grid.intro
  intro J D f x y he hx hy
  have hh : Grid ((S.lift he).prod (Shape.fixed (G.lift he) e))
      ((S.lift he).prod (Shape.fixed (G.lift he) e)) (fun j => P (f j)) := h.lift he
  exact hh.get (hx.pair (fixed_index _ _ a)) (hy.pair (fixed_index _ _ b))

theorem endpoint (hd : Calc G.C d) (hs : Small G.w d)
    (hm : ∀ a,Calc G.C (fun i => (m i a).val))
    (h : Grid (S.prod (Shape.fixed G e)) (S.prod (Shape.fixed G e)) P)
    (hz : Near G z) (hq : Acc G q) (hp : ∀ i,0 < q i)
    (hb : Moderate G.w (fun i => (q i)⁻¹)) :
    Endpoint S (Shape.fixed G e) (Shape.interval hd hs)
      (fun i => Side.pad (m i) (Side.split (P i) (z i) (q i))) := by
  have hi := hq.inv (fun i => (hp i).ne') (hb.mono fun i =>
    (abs_of_pos (inv_pos.mpr (hp i))).le)
  have hu : Near G (fun i => z i / (q i:ℂ)^2) :=
    (hz.mul ((Near.ofReal hi).fixedPower 2)).congr
      fun _ => by rw [Complex.ofReal_inv,inv_pow,div_eq_mul_inv]
  constructor
  · apply pad_weight hm (x := fun i => (Side.split (P i) (z i) (q i)).weight)
    rintro (_|a)
    · exact Acc.one _
    exact hq
  · apply pad_matrix hm (P := fun i => (Side.split (P i) (z i) (q i)).inside)
    rintro (_|⟨a,b⟩)
    · exact Grid.one _
    exact Grid.single (fixed_index _ _ a) (fixed_index _ _ b) (Near.one _)
  apply pad_matrix hm (P := fun i => (Side.split (P i) (z i) (q i)).outside)
  rintro (_|⟨a,b⟩)
  · exact Grid.one _
  exact (isolate h a b).smul hu

variable {k : I → ℕ} {W : ∀ i,Fin (k i) → Type}
    [∀ i j,Fintype (W i j)] [∀ i j,DecidableEq (W i j)]
    {U : Shape G (fun _ => A)} {V : Shape G (fun i => Layer (W i))}

def Shape.core (U : Shape G (fun _ => A)) (V : Shape G (fun i => Layer (W i))) :
    Shape G fun i => Space A A (W i) := (U.prod U).prod V

omit [DecidableEq A] in
theorem pin {P Q : I → Op A} (h : Grid U U P) (g : Grid U U Q) (V : Shape G (fun i => Layer (W i))) :
    Grid (U.core V) (U.core V) (fun i => Step.pin (W i) (P i) (Q i)) :=
  ((h.kronecker g).kronecker (Grid.one V)).congr fun _ => (word_id_middle ..).symm


end JointAreaLaws.Shadow
