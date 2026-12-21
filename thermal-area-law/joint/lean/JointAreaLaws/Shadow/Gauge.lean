import JointAreaLaws.Shadow.Moderate

/-! A local program has both a size parameter and a working precision. Error growth may depend exponentially on a polynomial of the first parameter. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

structure Gauge (I : Type) where
  C : Context I
  w : I → ℕ
  p : I → ℕ
  budget : Small C.r w
  digits : Small C.r p
  width : Calc C w
  precision : Calc C p

variable {I J K A : Type} [Format A] {G : Gauge I} {D : Context J} {E : Context K}
    {f : J → I} {g : K → J} {x y : I → ℝ} {a : I → A} {n : I → ℕ}

namespace Gauge
def lift (G : Gauge I) (he : Extension G.C D f) : Gauge J :=
  ⟨D,_,_,he.small G.budget,he.small G.digits,he.lift G.width,he.lift G.precision⟩
def pull (G : Gauge I) (f : J → I) : Gauge J := G.lift (Extension.pull G.C f)
def cut (G : Gauge I) (b : I → Prop) := G.pull (@Subtype.val I b)
def atBits (G : Gauge I) (h : Calc G.C n) (hn : Small G.C.r n) : Gauge I :=
  ⟨G.C,G.w,n,G.budget,hn,G.width,h⟩
def limit (G : Gauge I) (k : ℕ) (i : I) := (G.w i+2)^k
abbrev high (G : Gauge I) (k : ℕ) (i : I) := G.limit k i ≤ G.p i
def above (G : Gauge I) (k : ℕ) := G.cut (G.high k)

theorem le (G : Gauge I) {k l : ℕ} (h : k ≤ l) (i : I) : G.limit k i ≤ G.limit l i :=
  Nat.pow_le_pow_right (by omega) h
theorem small (G : Gauge I) (k : ℕ) : Small G.w (G.limit k) := ⟨k,fun _ => le_rfl⟩
theorem value (G : Gauge I) (k : ℕ) : Calc G.C (G.limit k) :=
  (G.width.add (Calc.const _ 2)).pow_const k
theorem check (G : Gauge I) (k : ℕ) : Calc G.C (fun i => decide (G.high k i)) :=
  (G.value k).le G.precision
theorem base {n : I → ℕ} (G : Gauge I) (h : Small G.w n) : Small G.C.r n := G.budget.trans h

end Gauge

def Soft (G : Gauge I) (x : I → A) := ∃ k : ℕ, Calc (G.above k).C (fun j => x j.val)

namespace Soft
theorem of_calc (h : Calc G.C a) : Soft G a := ⟨0,h.restrict _⟩
theorem lift (h : Soft G a) (he : Extension G.C D f) :
    Soft (G.lift he) (fun j => a (f j)) := by
  obtain ⟨k,hk⟩ := h
  let H := G.lift he
  let v : Subtype (H.high k) → Subtype (G.high k) := fun j => ⟨f j.val,j.property⟩
  have hv : Extension (G.above k).C (H.above k).C v :=
    ⟨(he.1.reindex Subtype.val),(he.2.reindex Subtype.val)⟩
  exact ⟨k,hv.lift hk⟩
theorem pull (h : Soft G a) (f : J → I) : Soft (G.pull f) fun j => a (f j) :=
  h.lift (Extension.pull G.C f)

theorem above (h : Soft G a) : ∃ k,∀ l,k ≤ l → Calc (G.above l).C (fun j => a j.val) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun l hl => ?_⟩
  exact hk.pull (fun j : Subtype (G.high l) => (⟨j.val,(G.le hl _).trans j.property⟩ : Subtype (G.high k)))

theorem pair {B : Type} [Format B] {b : I → B} (h : Soft G a) (k : Soft G b) :
    Soft G fun i => (a i,b i) := by
  obtain ⟨m,hm⟩ := h.above;obtain ⟨n,hn⟩ := k.above
  exact ⟨m+n,(hm _ (by omega)).pair (hn _ (by omega))⟩

end Soft

structure Acc (G : Gauge I) (x : I → ℝ) : Prop where
  bound : Moderate G.w fun i => |x i|
  compute : ∃ v : I → ℚ,Calc G.C v ∧ Loss G.w G.p (fun i => |(v i:ℝ)-x i|)

namespace Acc

theorem lift (h : Acc G x) (he : Extension G.C D f) : Acc (G.lift he) fun j => x (f j) :=
  let ⟨_,hv,ha⟩ := h.compute;⟨h.bound.pull f,_,he.lift hv,ha.pull f⟩
theorem pull (h : Acc G x) (f : J → I) : Acc (G.pull f) fun j => x (f j) :=
  h.lift (Extension.pull G.C f)
theorem cut (h : Acc G x) (b : I → Prop) : Acc (G.cut b) (fun j => x j.val) := h.pull _
theorem lower (h : Acc G x) (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) :
    Acc (G.atBits hc (G.digits.mono hn)) x :=
  let ⟨v,hv,ha⟩ := h.compute;⟨h.bound,v,hv,ha.decrease (fun _ => abs_nonneg _) hn⟩

theorem congr (h : Acc G x) (e : ∀ i,x i = y i) : Acc G y := by rwa [← funext e]

theorem exactRat {v : I → ℚ} (h : Calc G.C v)
    (hb : Moderate G.w fun i => |(v i:ℝ)|) : Acc G fun i => (v i:ℝ) :=
  ⟨hb,v,h,(Loss.zero _ _).mono fun _ => by simp⟩

theorem const (G : Gauge I) (q : ℚ) : Acc G fun _ => q :=
  exactRat (Calc.const _ q) (Moderate.const _ _)

theorem zero (G : Gauge I) : Acc G (fun _ => 0) := (const G 0).congr fun _ => by norm_num
theorem one (G : Gauge I) : Acc G (fun _ => 1) := (const G 1).congr fun _ => by norm_num

theorem nat (h : Calc G.C n) (hs : Small G.w n) : Acc G fun i => n i :=
  (exactRat h.toRat ((Moderate.nat hs).mono fun i => by simp)).congr fun _ => by simp

theorem cases {b : I → Bool} (h : Calc G.C b)
    (ht : Acc (G.cut (fun i => b i = true)) (fun j => x j.val))
    (hf : Acc (G.cut (fun i => b i ≠ true)) (fun j => x j.val)) : Acc G x := by
  obtain ⟨a,ha,la⟩ := ht.compute;obtain ⟨c,hc,lc⟩ := hf.compute
  let v i := if h : b i = true then a ⟨i,h⟩ else c ⟨i,h⟩
  refine ⟨Moderate.of_parts ht.bound hf.bound,v,h.cases _ ?_ ?_,?_⟩
  · exact ha.congr fun j => by simp [v,j.property]
  · exact hc.congr fun j => by simp [v,j.property]
  apply Moderate.of_parts (b := fun i => b i = true)
  · exact Moderate.mono la fun j => by simp [v,j.property];exact le_rfl
  exact Moderate.mono lc fun j => by simp [v,j.property];exact le_rfl

theorem ite {b : I → Bool} (h : Calc G.C b) (ht : Acc G x) (hf : Acc G y) :
    Acc G fun i => if b i then x i else y i :=
  cases h ((ht.cut _).congr fun j => by rw [if_pos j.property])
    ((hf.cut _).congr fun j => by rw [if_neg j.property])

end Acc


end JointAreaLaws.Shadow
