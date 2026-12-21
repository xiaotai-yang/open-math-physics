import JointAreaLaws.Wiring.Gate

/-! Deciding an entire cell entry in a varying number of layers. Inner letters are extracted from the base-cardinality expansion of the register index. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {a : ∀ i,Place (f i)} {l : ∀ i,Packing.Local R (width (f i))}
variable {p : ℕ} {L : I → List ℕ} {u : I → Pairing d p}
    {G : Shadow.Gauge I} {e : Code.Order (Letter d R)}
    {b : ∀ i,Fin (width (f i)+2)} {w : Fin 3}

theorem flip_index (h : Basics C f) (w : Fin 3) (hb : Calc C fun i => (b i).val) :
    Calc C fun i => (flipAt w (b i)).val := by
  by_cases he : w=2
  · exact (h.k.succ.succ.sub hb.succ).congr fun i => by
      simp only [flipAt,he,if_true,Fin.val_rev]
  simpa only [flipAt,if_neg he]

theorem mid_digit {x : ∀ i,Fin (width (f i)) → Letter d R}
    {j : ∀ i, Fin (width (f i))} (h : Basics C f)
    (hx : Calc C fun i => (tuple e _ (x i)).val) (hj : Calc C fun i => (j i).val) :
    Calc C fun i => (e (x i (j i))).val :=
  ((hx.div ((Calc.const _ (Fintype.card (Letter d R))).pow hj
    ((h.size.trans (small_width f)).mono fun i => (j i).isLt.le))).mod
      (Calc.const _ (Fintype.card (Letter d R)))).congr fun _ => (tuple_digit e _ _).symm

abbrev Reg (j : Job M d R t) := Cell d R (width j)
structure Register (C : Context I) (e : Code.Order (Letter d R))
    (f : I → Job M d R t) (x : ∀ i,Reg (f i)) : Prop where
  left : Calc C fun i => (e (x i).1.1).val
  right : Calc C fun i => (e (x i).1.2).val
  body : Calc C fun i => (tuple e _ (x i).2).val

variable {x y : ∀ i,Reg (f i)}

theorem Register.lift (hx : Register C e f x) (he : Extension C D g) :
    Register D e (fun j => f (g j)) (fun j => x (g j)) :=
  by
    have h₁ := he.lift hx.left
    have h₂ := he.lift hx.right
    have h₃ := he.lift hx.body
    exact ⟨h₁,h₂,h₃⟩

theorem Register.middle (hx : Register C e f x) (h : Basics C f)
    {j : ∀ i, Fin (width (f i))} (hj : Calc C fun i => (j i).val) :
    Calc C fun i => (e ((x i).2 (j i))).val :=
  mid_digit (e := e) (x := fun i => (x i).2) (j := j) h hx.body hj

theorem section_check (ha : Directory C f a) (hu : UnitCode C L u) (w : Fin 3)
    (hx : Register C e f x) (hy : Register C e f y) :
    Check C fun i => ∀ z,lit (f i).Λ (L i) (u i) (a i) w (x i) (y i) z := by
  let P i := lit (f i).Λ (L i) (u i) (a i) w (x i) (y i)
  have hl : Check C fun i => P i 0 :=
    plate_check (e := e) (x := fun i => (x i).1.1) (y := fun i => (y i).1.1)
      ha hu w (b := fun _ => flipAt w 0)
      (flip_index ha.toBasics w (b := fun _ => 0) (Calc.const _ 0)) hx.left hy.left
  have hr : Check C fun i => P i (Fin.last _) := by
    unfold P lit;simp only [layers_end]
    exact plate_check (e := e) (x := fun i => (x i).1.2) (y := fun i => (y i).1.2)
      ha hu w (b := fun _ => flipAt w (Fin.last _))
      (flip_index ha.toBasics w (b := fun _ => Fin.last _) ha.k.succ) hx.right hy.right
  have hm : Check C fun i => ∀ j : Fin (width (f i)), P i j.castSucc.succ := by
    apply Check.all ha.k (ha.size.trans (small_width f))
    intro J D g j he hj
    unfold P lit;simp only [layers_mid]
    have ht := ha.lift he
    exact plate_check (e := e) (x := fun s => (x (g s)).2 (j s)) (y := fun s => (y (g s)).2 (j s))
      ht (hu.lift he) w (b := fun s => flipAt w (j s).castSucc.succ)
      (flip_index ht.toBasics w (b := fun s => (j s).castSucc.succ) hj.succ)
      ((hx.lift he).middle ht.toBasics (j := j) hj)
      ((hy.lift he).middle ht.toBasics (j := j) hj)
  exact ((hl.both hr).both hm).congr fun i => every_layer (P i)

theorem section_grid (ha : Directory G.C f a) (hu : UnitCode G.C L u)
    (sc : Scale G M.L fun i => (f i).plan) (e : Code.Order (Letter d R)) (w : Fin 3) :
    Grid (sc.cell e) (sc.cell e) fun i =>
      sectionOp (f i).Λ (L i) (u i) (a i) w R (width (f i)) := by
  apply Grid.intro
  intro J D g x y he hx hy
  simp only [section_entry]
  let U := Shadow.Shape.fixed (G.lift he) e
  let V := (sc.lift he).layer e
  change ((U.prod U).prod V).index x at hx
  change ((U.prod U).prod V).index y at hy
  have ux : Register D e (fun j => f (g j)) x :=
    ⟨hx.fst.fst.calc,hx.fst.snd.calc,hx.snd.calc⟩
  have uy : Register D e (fun j => f (g j)) y :=
    ⟨hy.fst.fst.calc,hy.fst.snd.calc,hy.snd.calc⟩
  exact decision (section_check (ha.lift he) (hu.lift he) w ux uy)


end JointAreaLaws.Wiring
