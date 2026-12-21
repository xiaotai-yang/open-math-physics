import JointAreaLaws.Shadow.Repeat
import JointAreaLaws.Shadow.History

/-! Uniformly indexed families of rectangular matrices and stable multilinear operations. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I K : Type} {G : Gauge I} {D : Context K} {f : K → I}
    {X Y J : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)] [∀ i,Fintype (J i)]
    {S : Shape G X} {T : Shape G Y} {U : Shape G J} {n : I → ℕ}
    {P : ∀ i,J i → Matrix (X i) (Y i) ℂ}

def Matrices (U : Shape G J) (S : Shape G X) (T : Shape G Y) (P : ∀ i,J i → Matrix (X i) (Y i) ℂ) :=
  Values (U.prod (S.prod T)) (fun i j => P i j.1 j.2.1 j.2.2)

namespace Matrices
theorem intro (U : Shape G J) (S : Shape G X) (T : Shape G Y)
    (P : ∀ i,J i → Matrix (X i) (Y i) ℂ)
    (h : ∀ (K : Type) (D : Context K) (f : K → I) (j : ∀ k,J (f k)),
      ∀ he : Extension G.C D f,(U.lift he).index j →
        Grid (S.lift he) (T.lift he) (fun k => P (f k) (j k))) : Matrices U S T P := by
  apply Values.intro
  intro K D f a he ha
  have ht : ((U.lift he).prod ((S.lift he).prod (T.lift he))).index a := ha
  exact (h K D f _ he ht.fst).get ht.snd.fst ht.snd.snd

theorem lift (h : Matrices U S T P) (he : Extension G.C D f) :
    Matrices (U.lift he) (S.lift he) (T.lift he) (fun j => P (f j)) :=
  Values.lift (S := U.prod (S.prod T)) (a := fun i j => P i j.1 j.2.1 j.2.2) h he

theorem lower (h : Matrices U S T P) (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) :
    Matrices (U.atBits hc (G.digits.mono hn)) (S.atBits hc (G.digits.mono hn))
      (T.atBits hc (G.digits.mono hn)) P :=
  Values.lower (S := U.prod (S.prod T)) (a := fun i j => P i j.1 j.2.1 j.2.2) h hc hn

theorem entry (h : Matrices U S T P)
    {j : ∀ i,J i} {x : ∀ i,X i} {y : ∀ i,Y i}
    (hj : U.index j) (hx : S.index x) (hy : T.index y) :
    Near G fun i => P i (j i) (x i) (y i) :=
  Values.get (S := U.prod (S.prod T)) (a := fun i j => P i j.1 j.2.1 j.2.2) h
    (hj.pair (hx.pair hy))

theorem get (h : Matrices U S T P) {j : ∀ i,J i} (hj : U.index j) :
    Grid S T (fun i => P i (j i)) := by
  apply Grid.intro
  exact fun _ _ _ _ _ he hx hy => (h.lift he).entry (hj.lift he) hx hy
end Matrices

theorem Cube.scale {P : ∀ i,Kernel.Table (X i) (Y i) (J i)}
    (h : Cube S T U P) {l : ∀ i,X i → ℝ} {r : ∀ i,Y i → ℝ}
    (hl : Values S (fun i x => l i x)) (hr : Values T (fun i y => r i y)) :
    Cube S T U (fun i => Kernel.scale (P i) (l i) (r i)) := by
  apply Cube.intro
  intro K D f a b x y he ha hb hx hy
  exact ((hl.visit he ha).mul (hr.visit he hb)).mul ((h.lift he).get ha hb hx hy)

theorem Grid.times {Q : ∀ i,Matrix (X i) (Y i) ℂ}
    (h : Grid S T Q) {z : I → ℝ} (hz : Acc G z) :
    Grid S T fun i => (z i:ℂ) • Q i := h.smul (Near.ofReal hz)

theorem Grid.sum (U : Shape G J) (P : ∀ i,J i → Matrix (X i) (Y i) ℂ)
    (hf : ∀ (K : Type) (D : Context K) (f : K → I) (j : ∀ k,J (f k)),
      ∀ he : Extension G.C D f, (U.lift he).index j →
        Grid (S.lift he) (T.lift he) (fun k => P (f k) (j k))) :
    Grid S T fun i => ∑ j,P i j := by
  apply Grid.intro
  intro K D f x y he hx hy
  simp only [Matrix.sum_apply]
  apply Near.sum (U.lift he)
  intro A E g j hu hj
  exact (hf _ _ _ j (he.trans hu) hj).get (hx.lift hu) (hy.lift hu)

theorem Grid.sumRange {F : ∀ i,ℕ → Matrix (X i) (Y i) ℂ}
    (h : Calc G.C n) (hs : Small G.w n)
    (hf : ∀ (K : Type) (D : Context K) (f : K → I) (j : ∀ k,Fin (n (f k))),
      ∀ he : Extension G.C D f, Calc D (fun i => (j i).val) →
        Grid (S.lift he) (T.lift he) (fun k => F (f k) (j k))) :
    Grid S T fun i => ∑ j ∈ range (n i),F i j :=
  (Grid.sum (Shape.interval h hs) (fun i j => F i j.val) hf).congr
    fun i => Fin.sum_univ_eq_sum_range (F i) (n i)


end JointAreaLaws.Shadow
