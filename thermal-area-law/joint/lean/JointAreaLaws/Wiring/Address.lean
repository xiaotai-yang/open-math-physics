import JointAreaLaws.Wiring.Header

/-! Computing the number of groups, interval endpoints, and destination keys. The group index may be exponentially larger than the local workspace, but its binary representation fits. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

open Kernel
variable {x y : I → ℕ} {l : I → List ℕ}

theorem height_le (j : Job M d R t) : height j ≤ j.p := by
  unfold height depth
  by_cases he : j.n / span R (width j) = 0
  · rw [he];exact Nat.zero_le _
  exact (Nat.lt_size.mpr (Nat.log2_self_le he)).le.trans
    (Nat.size_le.mpr ((Nat.div_le_self _ _).trans_lt j.length_le))

theorem rows_le (j : Job M d R t) : rows j ≤ 2^j.p := by
  rw [Packing.rows,groups,ticks_eq]
  exact Nat.pow_le_pow_right (by omega) (height_le j)

theorem small_width (f : I → Job M d R t) :
    Small (fun i => (f i).r) (fun i => width (f i)) :=
  ((small_u f).scale 2).scale 8

theorem small_span (f : I → Job M d R t) :
    Small (fun i => (f i).r) (fun i => span R (width (f i))) :=
  (((small_width f).add_right 2).scale 3).mul (Small.const _ _)

namespace Basics
variable (h : Basics C f)
include h
theorem u_small : Small C.r fun i => (f i).u := h.size.trans (small_u f)
theorem p_small : Small C.r fun i => (f i).p := h.size.trans (small_p f)
theorem budget : Calc C fun i => (f i).r := (Calc.const _ 2).pow h.u h.u_small
theorem scale (hc : Calc C C.r) : Scale (Engine.zero hc) M.L (fun i => (f i).plan) :=
  ⟨fun _ => rfl,h.p,h.u,h.size⟩

theorem k : Calc C fun i => width (f i) :=
  (Calc.const _ 8).mul ((Calc.const _ 2).mul h.u)
theorem step : Calc C fun i => span R (width (f i)) :=
  ((Calc.const _ 3).mul h.k.succ.succ).mul (Calc.const _ R)
theorem levels : Calc C fun i => height (f i) := (h.n.div h.step).log2
theorem low : Small C.r fun i => height (f i) := h.p_small.mono fun _ => height_le _
theorem number : Calc C fun i => rows (f i) :=
  ((Calc.const _ 2).pow h.levels h.low).congr fun _ => (ticks_eq _).symm
theorem excess : Calc C fun i => extra R (width (f i)) (f i).n (rows (f i)) :=
  h.n.sub (h.number.mul h.step)
theorem position (hx : Calc C x) : Calc C fun i =>
    Packing.rank (extra R (width (f i)) (f i).n (rows (f i))) (x i) :=
  ((hx.lt ((Calc.const C 2).mul h.excess)).ite (hx.div (Calc.const _ 2))
    (hx.sub h.excess)).congr fun _ => by simp [Packing.rank]
theorem row_at (hx : Calc C x) : Calc C fun i =>
    row R (width (f i)) (f i).n (rows (f i)) (x i) := (h.position hx).div h.step
theorem cell_at (hx : Calc C x) : Calc C fun i =>
    side (width (f i)) (level R (width (f i)) (f i).n (rows (f i)) (x i)) :=
  ((h.position hx).div (Calc.const _ R)).div h.k.succ.succ
theorem key (hl : Calc C l) : Calc C fun i =>
    Packing.owner R (width (f i)) (f i).n (rows (f i)) (l i) := h.row_at (hl.headD 0)
theorem bin (hl : Calc C l) : Calc C fun i =>
    bucket R (width (f i)) (f i).n (rows (f i)) (l i) :=
  (h.cell_at (hl.headD 0)).add (h.cell_at (hl.reverse.headD 0))
theorem edge (hx : Calc C x) : Calc C fun i =>
    cut R (width (f i)) (f i).n (rows (f i)) (x i) :=
  h.n.min ((hx.mul h.step).add ((hx.mul h.step).min h.excess))
theorem next {j : ∀ i,Place (f i)} (hj : Calc C fun i => (j i).val) :
    Calc C fun i => (finRotate (rows (f i)) (j i)).val :=
  (hj.succ.mod h.number).congr fun _ => (Fold.rotate_mod _).symm
end Basics

namespace Setup
variable (h : Setup C T f)
include h
theorem known : Calc C C.r := h.budget.congr fun i => (congrFun h.rate i).symm
theorem tape_rate : T.r = fun i => (f i).r := h.context.size.symm.trans h.rate
theorem dims : Feed T fun i => dimensions (f i).Λ :=
  ⟨h.input.fst,by rw [h.tape_rate];exact (chain_valid f).addresses⟩
theorem addresses (hr : 0 < R) : Feed T fun i => List.range (rows (f i)) :=
  Feed.indices (n := fun i => (f i).n)
    (X := fun i s => (f i).Λ.spin ((f i).Λ.site s)+1) h.dims h.context h.n.size h.number
    (fun i => (geometry (f i) hr).bound)
theorem parts : Feed T fun i => (f i).chain.2.2 :=
  ⟨h.input.snd.snd,by rw [h.tape_rate];exact (chain_valid f).terms⟩
end Setup


end JointAreaLaws.Wiring
