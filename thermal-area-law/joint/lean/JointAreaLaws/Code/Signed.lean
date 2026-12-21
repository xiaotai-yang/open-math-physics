import JointAreaLaws.Code.Counted

/-! Signed binary integers. Intermediate differences can be negative, including in the floor divisions used for fixed point rounding. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I : Type} {C : Context I} {r n m : I → ℕ} {x y : I → ℤ}

theorem Size.abs (h : Size r x) : Size r fun i => (x i).natAbs := by
  have hp : Size r (fun i => (decide (x i < 0),(x i).natAbs)) := h
  exact hp.snd

theorem Size.int (h : Size r (fun i => (x i).natAbs)) : Size r x :=
  (Size.bool r (fun i => decide (x i < 0))).prod h

theorem Size.int_le {a : I → ℕ} (h : Size r a) (he : ∀ i,(x i).natAbs ≤ a i) : Size r x :=
  (h.below he).int

namespace Calc

theorem int_code (h : Calc C x) : Calc C fun i => (decide (x i < 0),(x i).natAbs) :=
  h.recode fun _ => int_bits _
theorem negative (h : Calc C x) : Calc C fun i => decide (x i < 0) := h.int_code.fst
theorem abs (h : Calc C x) : Calc C fun i => (x i).natAbs := h.int_code.snd

theorem ofNat (h : Calc C n) : Calc C fun i => (n i:ℤ) :=
  ((const _ false).pair h).recode fun i => by rw [int_bits];simp

theorem diff (h : Calc C n) (g : Calc C m) : Calc C fun i => (n i:ℤ)-m i := by
  refine ((h.lt g).pair ((h.sub g).add (g.sub h))).recode ?_
  intro i;rw [int_bits]
  congr 2
  · simp
  omega

theorem positivePart (h : Calc C x) : Calc C fun i => (x i).toNat := by
  apply (h.negative.ite (const _ 0) h.abs).congr
  intro i;simp only [decide_eq_true_eq];split <;> omega
theorem negativePart (h : Calc C x) : Calc C fun i => (-x i).toNat := by
  apply (h.negative.ite h.abs (const _ 0)).congr
  intro i;simp only [decide_eq_true_eq];split <;> omega

theorem ineg (h : Calc C x) : Calc C fun i => -x i :=
  (h.negativePart.diff h.positivePart).congr fun _ => by omega

theorem iadd (h : Calc C x) (g : Calc C y) : Calc C fun i => x i+y i :=
  ((h.positivePart.add g.positivePart).diff (h.negativePart.add g.negativePart)).congr
    fun _ => by omega

theorem isub (h : Calc C x) (g : Calc C y) : Calc C fun i => x i-y i :=
  (h.iadd g.ineg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem imul (h : Calc C x) (g : Calc C y) : Calc C fun i => x i*y i := by
  have hh := (h.abs.mul g.abs).ofNat
  refine ((h.negative.bool_map₂ g.negative Bool.xor).ite hh.ineg hh).congr ?_
  intro i
  have he (x : ℤ) : (x.natAbs:ℤ) = if x < 0 then -x else x := by split <;> omega
  rw [Int.natCast_mul,he,he]
  by_cases ha : x i < 0 <;> by_cases hb : y i < 0 <;> simp [ha,hb]

theorem ilt (h : Calc C x) (g : Calc C y) : Calc C fun i => decide (x i < y i) :=
  (h.isub g).negative.congr fun _ => by simp

theorem ile (h : Calc C x) (g : Calc C y) : Calc C fun i => decide (x i ≤ y i) :=
  (g.ilt h).not.congr fun _ => by apply Bool.eq_iff_iff.mpr;simp

theorem ieq (h : Calc C x) (g : Calc C y) : Calc C fun i => decide (x i = y i) :=
  ((h.ile g).and (g.ile h)).congr fun _ => by apply Bool.eq_iff_iff.mpr;simp;omega

theorem idiv_nat (h : Calc C x) (g : Calc C n) : Calc C fun i => x i/(n i:ℤ) := by
  have hh := (h.abs.div g).ofNat
  have hb := ((h.abs.mod g).nonzero.and g.nonzero).ite (const _ (1:ℤ)) (const _ (0:ℤ))
  apply (h.negative.ite (hh.ineg.isub hb) hh).congr
  intro i
  rw [Int.natCast_ediv]
  by_cases hn : n i = 0
  · simp [hn]
  have hs : Int.sign (n i:ℤ) = 1 := Int.sign_eq_one_of_pos (by omega)
  by_cases hx : x i < 0
  · have hu : ((x i).natAbs:ℤ) = -(x i) := by omega
    have hd : (x i).natAbs % n i = 0 ↔ (n i:ℤ) ∣ x i := by
      rw [← Nat.dvd_iff_mod_eq_zero,← Int.natCast_dvd_natCast,hu,Int.dvd_neg]
    have hv := Int.neg_ediv (a := ((x i).natAbs:ℤ)) (b := (n i:ℤ))
    rw [show -((x i).natAbs:ℤ) = x i by omega,hs] at hv
    rw [decide_eq_true hx,if_pos rfl]
    rw [hv]
    simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,hn,not_false_eq_true,and_true,hd]
    by_cases hh' : (n i:ℤ) ∣ x i <;> simp [hh',hu]
  have hu : ((x i).natAbs:ℤ) = x i := by omega
  simp [hx,hu]

theorem idiv (h : Calc C x) (g : Calc C y) : Calc C fun i => x i/y i := by
  let q := h.idiv_nat g.abs
  apply (g.negative.ite q.ineg q).congr
  intro i
  by_cases hy : y i < 0
  · rw [decide_eq_true hy,if_pos rfl,← Int.ediv_neg]
    congr 1;omega
  simp [hy,show ((y i).natAbs:ℤ) = y i by omega]

theorem imod (h : Calc C x) (g : Calc C y) : Calc C fun i => x i%y i :=
  (h.isub (g.imul (h.idiv g))).congr fun _ => (Int.emod_def _ _).symm

end Calc


end JointAreaLaws.Code
