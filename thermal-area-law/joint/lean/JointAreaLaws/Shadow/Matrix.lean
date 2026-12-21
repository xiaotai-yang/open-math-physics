import JointAreaLaws.Shadow.Values

/-! Entrywise approximation of rectangular matrices. Evaluation, adjoints, Kronecker products, and matrix multiplication preserve polynomial loss. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y Z W : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    [∀ i,Fintype (Z i)] [∀ i,Fintype (W i)]
    {S : Shape G X} {T : Shape G Y} {U : Shape G Z} {V : Shape G W}
    {A B : ∀ i, Matrix (X i) (Y i) ℂ} {C : ∀ i, Matrix (Y i) (Z i) ℂ}
    {P Q : ∀ i,Op (X i)} {z : I → ℂ}

def Grid (S : Shape G X) (T : Shape G Y) (A : ∀ i,Matrix (X i) (Y i) ℂ) :=
  Values (S.prod T) fun i p => A i p.1 p.2

namespace Grid
theorem intro (S : Shape G X) (T : Shape G Y) (A : ∀ i,Matrix (X i) (Y i) ℂ)
    (h : ∀ (J : Type) (D : Context J) (f : J → I) (x : ∀ j,X (f j)) (y : ∀ j,Y (f j)),
      ∀ he : Extension G.C D f,(S.lift he).index x → (T.lift he).index y →
      Near (G.lift he) (fun j => A (f j) (x j) (y j))) : Grid S T A := by
  apply Values.intro
  intro J D f xy he hx
  have ht : ((S.lift he).prod (T.lift he)).index xy := hx
  exact h J D f _ _ he ht.fst ht.snd

theorem get (h : Grid S T A) {x : ∀ i,X i} {y : ∀ i,Y i} (hx : S.index x) (hy : T.index y) :
    Near G fun i => A i (x i) (y i) := Values.get (S := S.prod T) (a := fun i p => A i p.1 p.2) h (x := fun i => (x i,y i)) (hx.pair hy)

theorem lift (h : Grid S T A) (he : Extension G.C D f) :
    Grid (S.lift he) (T.lift he) fun j => A (f j) :=
  Values.lift (S := S.prod T) (a := fun i p => A i p.1 p.2) h he

theorem visit (h : Grid S T A) (he : Extension G.C D f)
    {x : ∀ j,X (f j)} {y : ∀ j,Y (f j)}
    (hx : (S.lift he).index x) (hy : (T.lift he).index y) :
    Near (G.lift he) fun j => A (f j) (x j) (y j) :=
  (h.lift he).get hx hy

theorem pull (h : Grid S T A) (f : J → I) :
    Grid (S.pull f) (T.pull f) fun j => A (f j) := h.lift (Extension.pull _ f)

theorem congr (h : Grid S T A) (e : ∀ i,A i = B i) : Grid S T B := by rwa [← funext e]

theorem zero (S : Shape G X) (T : Shape G Y) : Grid S T fun _ => 0 :=
  intro _ _ _ fun _ _ _ _ _ _ _ _ => Near.zero _

theorem add (h : Grid S T A) (g : Grid S T B) : Grid S T fun i => A i+B i :=
  Near.add h g

theorem sub (h : Grid S T A) (g : Grid S T B) : Grid S T fun i => A i-B i :=
  Near.sub h g

theorem neg (h : Grid S T A) : Grid S T fun i => -A i := Near.neg h

theorem smul (h : Grid S T A) (hz : Near G z) : Grid S T fun i => z i • A i :=
  (hz.lift (S.prod T).keep).mul h

theorem adjoint (h : Grid S T A) : Grid T S fun i => (A i)ᴴ :=
  intro _ _ _ fun _ _ _ _ _ he hx hy => (h.visit he hy hx).star

theorem mul (h : Grid S T A) (g : Grid T U C) : Grid S U fun i => A i*C i := by
  apply intro
  intro J D f x y he hx hy
  simp only [mul_apply]
  apply Near.sum (T.lift he)
  intro K E l v hu hv
  exact (h.visit (he.trans hu) (hx.lift hu) hv).mul
    (g.visit (he.trans hu) hv (hy.lift hu))

theorem kronecker {B : ∀ i,Matrix (Z i) (W i) ℂ}
    (h : Grid S T A) (g : Grid U V B) : Grid (S.prod U) (T.prod V) fun i => A i ⊗ₖ B i := by
  apply intro
  intro J D f x y he hx hy
  have ha : ((S.lift he).prod (U.lift he)).index x := hx
  have hb : ((T.lift he).prod (V.lift he)).index y := hy
  exact (h.visit he ha.fst hb.fst).mul (g.visit he ha.snd hb.snd)

theorem trace (h : Grid S S P) : Near G fun i => (P i).trace :=
  Near.sum S (fun i j => P i j j) fun _ _ _ _ he hx => h.visit he hx hx

theorem mulVec (h : Grid S T A) {v : ∀ i,Y i → ℂ} (g : Values T v) :
    Values S fun i => A i *ᵥ v i := by
  apply Values.intro
  intro J D f x he hx
  simp only [Matrix.mulVec,dotProduct]
  apply Near.sum (T.lift he)
  intro K E l v hu hv
  exact (h.visit (he.trans hu) (hx.lift hu) hv).mul (g.visit (he.trans hu) hv)

theorem one [∀ i,DecidableEq (X i)] (S : Shape G X) :
    Grid S S fun _ => 1 := by
  apply intro
  intro J D f x y he hx hy
  exact (Near.ite (hx.eq hy) (Near.one _) (Near.zero _)).congr fun _ => by simp [one_apply]

theorem single [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)]
    {x : ∀ i,X i} {y : ∀ i,Y i} (hx : S.index x) (hy : T.index y) (hz : Near G z) :
    Grid S T fun i => Matrix.single (x i) (y i) (z i) := by
  apply intro
  intro J D f a b he ha hb
  exact (Near.ite ((ha.eq (hx.lift he)).and (hb.eq (hy.lift he))) (hz.lift he)
    (Near.zero _)).congr fun _ => by
      simp only [single_apply,Bool.and_eq_true,decide_eq_true_eq]
      simp only [eq_comm]
end Grid


end JointAreaLaws.Shadow
