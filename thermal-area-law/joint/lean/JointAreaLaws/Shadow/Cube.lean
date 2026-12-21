import JointAreaLaws.Shadow.Scan
import JointAreaLaws.Shadow.Union

/-! Four-index contractions used by both the central compression and the two neighboring legs. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {A B X Y Z : I → Type} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] [∀ i,Fintype (X i)]
    [∀ i,Fintype (Y i)] [∀ i,Fintype (Z i)]
    {S : Shape G A} {T : Shape G B} {U : Shape G X} {V : Shape G Y} {W : Shape G Z}
    {P Q : ∀ i,Kernel.Table (A i) (B i) (X i)} {R : ∀ i,Kernel.Table (Y i) (Z i) (X i)}
    {p : I → ℕ}

def Shape.cube (S : Shape G A) (T : Shape G B) (U : Shape G X) :=
  (S.prod T).prod (U.prod U)
def vector {A B X : Type} (P : Kernel.Table A B X) (p : (A × B) × (X × X)) :=
  P p.1.1 p.1.2 p.2.1 p.2.2

def Cube (S : Shape G A) (T : Shape G B) (U : Shape G X) (P : ∀ i,Kernel.Table (A i) (B i) (X i)) :=
  Values (S.cube T U) fun i => vector (P i)

namespace Cube
theorem intro (S : Shape G A) (T : Shape G B) (U : Shape G X) (P : ∀ i,Kernel.Table (A i) (B i) (X i))
    (h : ∀ (J : Type) (D : Context J) (f : J → I) (a : ∀ j,A (f j)) (b : ∀ j,B (f j))
      (x y : ∀ j,X (f j)), ∀ he : Extension G.C D f,
      (S.lift he).index a → (T.lift he).index b → (U.lift he).index x → (U.lift he).index y →
      Near (G.lift he) (fun j => P (f j) (a j) (b j) (x j) (y j))) :
    Cube S T U P := by
  apply Values.intro
  intro J D f z he hz
  have hh : (((S.lift he).prod (T.lift he)).prod ((U.lift he).prod (U.lift he))).index z := hz
  exact h J D f _ _ _ _ he hh.fst.fst hh.fst.snd hh.snd.fst hh.snd.snd

theorem get (h : Cube S T U P) {a : ∀ i,A i} {b : ∀ i,B i} {x y : ∀ i,X i}
    (ha : S.index a) (hb : T.index b) (hx : U.index x) (hy : U.index y) :
    Near G fun i => P i (a i) (b i) (x i) (y i) :=
  Values.get (S := S.cube T U) (a := fun i => vector (P i)) h
    ((ha.pair hb).pair (hx.pair hy))

theorem lift (h : Cube S T U P) (he : Extension G.C D f) :
    Cube (S.lift he) (T.lift he) (U.lift he) (fun j => P (f j)) :=
  Values.lift (S := S.cube T U) (a := fun i => vector (P i)) h he

theorem lower (h : Cube S T U P) (hp : Calc G.C p) (hs : ∀ i,p i ≤ G.p i) :
    Cube (S.atBits hp (G.digits.mono hs)) (T.atBits hp (G.digits.mono hs))
      (U.atBits hp (G.digits.mono hs)) P :=
  Values.lower (S := S.cube T U) (a := fun i => vector (P i)) h hp hs

theorem congr (h : Cube S T U P) (he : ∀ i,P i = Q i) : Cube S T U Q := by rwa [← funext he]

theorem grid (h : Cube S T U P) {a : ∀ i,A i} {b : ∀ i,B i} (ha : S.index a) (hb : T.index b) :
    Grid U U fun i => P i (a i) (b i) := by
  apply Grid.intro
  exact fun _ _ _ _ _ he hx hy => (h.lift he).get (ha.lift he) (hb.lift he) hx hy

theorem sheet (h : Cube S T U P) {x y : ∀ i,X i} (hx : U.index x) (hy : U.index y) :
    Grid S T fun i => Kernel.sheet (P i) (x i) (y i) := by
  apply Grid.intro
  exact fun _ _ _ _ _ he ha hb => (h.lift he).get ha hb (hx.lift he) (hy.lift he)

theorem join (h : Cube S T U P) (g : Cube V W U R) :
    Cube (S.prod V) (T.prod W) U fun i => Kernel.join (P i) (R i) := by
  apply intro
  intro J D f a b x y he ha hb hx hy
  have ha' : ((S.lift he).prod (V.lift he)).index a := ha
  have hb' : ((T.lift he).prod (W.lift he)).index b := hb
  exact (((h.lift he).grid ha'.fst hb'.fst).mul ((g.lift he).grid ha'.snd hb'.snd)).get hx hy

theorem push (h : Cube S T U P) {L : ∀ i,Matrix (Y i) (A i) ℂ} {R : ∀ i,Matrix (Z i) (B i) ℂ}
    (hl : Grid V S L) (hr : Grid W T R) :
    Cube V W U fun i => Kernel.push (L i) (R i) (P i) := by
  apply intro
  intro J D f a b x y he ha hb hx hy
  exact (((hl.lift he).mul ((h.lift he).sheet hx hy)).mul (hr.lift he).adjoint).get ha hb

theorem scanLeft [∀ i,DecidableEq (A i)] (h : Cube S T U P) {δ : I → ℝ}
    (hb : Acc G δ) (hp : ∀ i,0 < δ i) (hm : Moderate G.w (fun i => (δ i)⁻¹))
    {d : I → ℕ} (hd : Calc G.C d) (hs : Small G.w d) :
    ∃ L : ∀ i,Matrix (A i) (Fin (d i)) ℂ, (∀ i,Scan.Scanned (Scan.slices (P i)) (δ i) (L i)) ∧
      Grid S (Shape.interval hd hs) L := by
  apply scanned (K := U.prod U) (T := T) hb hp hm hd hs
  apply Grid.intro
  intro J D f a xy he ha ht
  have hu : (((U.lift he).prod (U.lift he)).prod (T.lift he)).index xy := ht
  exact (h.lift he).get ha hu.snd hu.fst.fst hu.fst.snd

theorem scanRight [∀ i,DecidableEq (B i)] (h : Cube S T U P) {δ : I → ℝ}
    (hb : Acc G δ) (hp : ∀ i,0 < δ i) (hm : Moderate G.w (fun i => (δ i)⁻¹))
    {d : I → ℕ} (hd : Calc G.C d) (hs : Small G.w d) :
    ∃ R : ∀ i,Matrix (B i) (Fin (d i)) ℂ,
      (∀ i,Scan.Scanned (Scan.adj (Scan.slices (P i))) (δ i) (R i)) ∧ Grid T (Shape.interval hd hs) R := by
  apply scanned (K := U.prod U) (T := S) hb hp hm hd hs
  apply Grid.intro
  intro J D f b xy he hb ht
  have hu : (((U.lift he).prod (U.lift he)).prod (S.lift he)).index xy := ht
  exact ((h.lift he).get hu.snd hb hu.fst.fst hu.fst.snd).star

end Cube


end JointAreaLaws.Shadow
