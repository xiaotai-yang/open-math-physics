import JointAreaLaws.Shadow.Recipe

/-! Pointwise access to a complete tensor package, including both neighboring connectors. This interface is closed under linear combinations with a new virtual label. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Channel
variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y Z K A : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    [∀ i,Fintype (Z i)] [∀ i,Fintype (K i)] [∀ i,Fintype (A i)]
    {S : Shape G X} {T : Shape G Y} {U : Shape G Z} {V : Shape G K} {W : Shape G A}
    {n d : I → ℕ} {N : Shape G (fun i => Fin (n i))} {F : Shape G (fun i => Fin (d i))}
    {P Q : ∀ i,Data (d i) (K i) (X i) (Y i) (Z i)}
    {a : ∀ i,K i}

def Visible (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i)))
    (V : Shape G K) (S : Shape G X) (T : Shape G Y) (U : Shape G Z)
    (P : ∀ i,Data (d i) (K i) (X i) (Y i) (Z i)) :=
  ∀ (J : Type) (D : Context J) (f : J → I) (a : ∀ j,K (f j)),
    ∀ he : Extension G.C D f, (V.lift he).index a →
      Grid (S.lift he) (S.lift he) (fun j => (P (f j)).center (a j)) ∧
      Wing (N.lift he) (F.lift he) (T.lift he) (fun j => (P (f j)).first (a j)) ∧
      Wing (N.lift he) (F.lift he) (U.lift he) (fun j => (P (f j)).last (a j))

namespace Visible
theorem lift (h : Visible N F V S T U P) (he : Extension G.C D f) :
    Visible (N.lift he) (F.lift he) (V.lift he) (S.lift he) (T.lift he) (U.lift he)
      (fun j => P (f j)) :=
  fun _ _ _ _ hg hx => h _ _ _ _ (he.trans hg) hx

theorem get (h : Visible N F V S T U P) (ha : V.index a) :
    Grid S S (fun j => (P j).center (a j)) ∧
      Wing N F T (fun j => (P j).first (a j)) ∧ Wing N F U (fun j => (P j).last (a j)) :=
  h I G.C id a (Extension.pull _ _) ha

theorem congr (h : Visible N F V S T U P) (he : ∀ i,P i = Q i) :
    Visible N F V S T U Q := by rwa [← funext he]

theorem combine {R : ∀ i,A i → Data (d i) (K i) (X i) (Y i) (Z i)} {c : ∀ i,A i → ℂ}
    (hc : Values W c)
    (h : Visible (N.lift W.keep) (F.lift W.keep) (V.lift W.keep)
      (S.lift W.keep) (T.lift W.keep) (U.lift W.keep)
      (fun j => R j.1 j.2)) :
    Visible N F (W.prod V) S T U (fun i => Data.combine (c i) (R i)) := by
  intro J D f a he ha
  have hv : ((W.lift he).prod (V.lift he)).index a := ha
  have hj := W.focus_lift he (v := fun j => (a j).1) hv.fst
  have hh : Visible (N.lift he) (F.lift he) (V.lift he) (S.lift he) (T.lift he) (U.lift he)
      (fun j => R (f j) (a j).1) := h.lift hj
  obtain ⟨hg,hl,hr⟩ := hh.get hv.snd
  have hq : Near (G.lift he) (fun j => c (f j) (a j).1) := (hc.lift he).get hv.fst
  exact ⟨hg.smul hq,hl,hr⟩

theorem absent [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)]
    [∀ i,DecidableEq (Z i)] [∀ i,DecidableEq (K i)] [∀ i,NeZero (d i)]
    (N : Shape G (fun i => Fin (n i))) {hd : Calc G.C d} {hs : Small G.w d}
    (ha : V.index a) (S : Shape G X) (T : Shape G Y) (U : Shape G Z) :
    Visible N (Shape.interval hd hs) V S T U (fun i => Data.absent (d i) (a i)) := by
  intro J D f k he hk
  have hg := grid_ite (((ha.lift he).eq hk)) (Grid.one (S.lift he))
    (Grid.zero (S.lift he) (S.lift he))
  exact ⟨hg.congr fun _ => by simp [Data.absent],
    Wing.idle (hd := he.lift hd) (hs := hs.reindex f) _ _,
    Wing.idle (hd := he.lift hd) (hs := hs.reindex f) _ _⟩

theorem node [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [∀ i,DecidableEq (Z i)]
    {R : ∀ i,Node (d i) (X i) (Y i) (Z i)}
    (hr : Primitive F T U S R)
    (ha : Available N F S (fun i => Scan.values (R i).start (R i).T (n i)) (fun i => (R i).T)) :
    Visible N F (F.prod F) S T U fun i => (R i).data (n i) := by
  intro J D f k he hk
  have hu : ((F.lift he).prod (F.lift he)).index k := hk
  exact ⟨(ha.values.lift he).grid hu.fst hu.snd,
    ⟨hr.l.lift he,hr.L.lift he,ha.left.lift he,hu.fst⟩,
    ⟨hr.r.lift he,hr.R.lift he,ha.right.lift he,hu.snd⟩⟩

end Visible


end JointAreaLaws.Shadow
