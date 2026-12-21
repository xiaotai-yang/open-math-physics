import JointAreaLaws.Serialize.Address

/-! Reading an arbitrary digit from the compact code of a padded group. The inner digit calculation includes the reflection of the right cell. -/
noncomputable section
namespace JointAreaLaws.Serialize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap Ribbon Unroll
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}
variable {Y : I → Type} [∀ i,Fintype (Y i)] {S : Shadow.Shape (Engine.zero U.setup.known) Y}
    {a : ∀ j,Place (f (g j))} {F : ∀ i,Chain (f i) (Y i)}
variable {l : ∀ j,Packing.Local R (width (f (g j)))}
    {x y : ∀ j,Face (f (g j))}

theorem layers_value {A : Type} [Fintype A] (e : Code.Order A) {k : ℕ}
    (v : Packing.Reg A k) (i : Fin (k+2)) :
    (e (layers v i)).val =
      if i.val = 0 then (e v.1.1).val else if i.val = k+1 then (e v.1.2).val else
        Input.axis (Fintype.card A) (tuple e k v.2) (i.val-1) := by
  refine Fin.cases ?_ (fun p => ?_) i
  · simp
  refine Fin.lastCases ?_ (fun r => ?_) p
  · rw [show (Fin.last k).succ=Fin.last (k+1) from rfl];simp
  simp only [layers_mid,Fin.val_succ,Fin.val_castSucc,Nat.succ_ne_zero,if_false,
    Nat.succ.injEq,r.isLt.ne,Nat.add_sub_cancel]
  exact tuple_digit e v.2 r

variable {e : Code.Order (Letter d R)}
    {z : ∀ i,Wiring.Reg (f i)} {b : ∀ i,Fin (width (f i)+2)}
theorem cell_digit (h : Basics C f) (hz : Register C e f z)
    (hb : Calc C fun i => (b i).val) :
    Calc C fun i => (e (layers (z i) (b i))).val := by
  have hv : Code.Small C.r fun i => (b i).val-1 :=
    ((h.size.trans (small_width f)).add_right 2).mono fun _ => by omega
  have hu := axis_code (Fintype.card (Letter d R)) hz.body hb.pred hv
  have ht := (Check.eq hb h.k.succ).select hz.right hu
  exact ((Check.eq hb (Calc.const _ 0)).select hz.left ht).congr
    fun _ => (layers_value e _ _).symm

theorem variable_flip (h : Basics C f) {w : I → Fin 3}
    (hw : Calc C fun i => (w i).val) (hb : Calc C fun i => (b i).val) :
    Calc C fun i => (flipAt (w i) (b i)).val := by
  apply ((Check.eq hw (Calc.const _ 2)).select (h.k.succ.succ.sub hb.succ) hb).congr
  intro i
  by_cases ht : w i = 2
  · simp only [ht,flipAt,if_true,Fin.val_rev,show (2:Fin 3).val = 2 from rfl]
  have hv : (w i).val ≠ 2 := fun e => ht (Fin.ext e)
  simp only [flipAt,if_neg ht,if_neg hv]

theorem glyph_code (h : Ribbon.Edge U D g a)
    (hx : ((cells U).lift h.ext).index x)
    (hc : Coordinate D (f := fun j => f (g j)) l) :
    Calc D fun j => (readAt (x j) (l j)).val := by
  obtain ⟨h₁,h₂,h₃⟩ := registers h hx
  let w j := (l j).1
  let b j := flipAt (w j) (l j).2.1
  have h' := h.record.toBasics
  have hb : Calc D (fun j => (b j).val) := variable_flip h' (w := w)
    (b := fun j => (l j).2.1) hc.w hc.b
  have hL := cell_digit (b := b) h' h₂ hb
  have hM := cell_digit (b := b) h' h₁ hb
  have hR := cell_digit (b := b) h' h₃ hb
  have hi := (Check.eq hc.w (Calc.const _ 0)).select hL
    ((Check.eq hc.w (Calc.const _ 1)).select hM hR)
  have ht : Calc D fun j => (U.pool.e (layers (wing (x j) (w j)) (b j))).val := by
    apply hi.congr
    intro j
    unfold w
    split_ifs <;> first | rfl | (unfold wing;split_ifs <;> first | rfl | omega)
  exact letter_digit (e := U.pool.e) (x := fun j => layers (wing (x j) (w j)) (b j))
    (r := fun j => (l j).2.2.1) (t := fun j => (l j).2.2.2) ht hc.r hc.x


end JointAreaLaws.Serialize
