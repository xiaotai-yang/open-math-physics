import JointAreaLaws.Code.Gcd

/-! Exact rational operations with reduced self-delimiting output, including the integer floor used for all dyadic grids. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I : Type} {C : Context I} {r n : I → ℕ} {x y : I → ℤ} {a b : I → ℚ}

theorem Size.rational (h : Size r (fun i => (a i).num)) (k : Size r (fun i => (a i).den)) :
    Size r a := h.prod k

theorem Size.num (h : Size r a) : Size r fun i => (a i).num :=
  Size.fst (show Size r (fun i => ((a i).num,(a i).den)) from h)

theorem Size.den (h : Size r a) : Size r fun i => (a i).den :=
  Size.snd (show Size r (fun i => ((a i).num,(a i).den)) from h)

namespace Calc
theorem ipow (hx : Calc C x) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => x i ^ n i := by
  refine hn.counted hs (fun i k => x i^k) ((const _ 1).congr (by simp)) ?_ ?_
  · have he := ((hx.size.abs.add (Size.const _ 1)).pow hs).reindex (owner (n := n))
    apply Size.int_le he
    intro j
    rw [Int.natAbs_pow]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) j.property)
  intro J D f k he hk hu hv
  exact (hv.imul (he.lift hx)).congr fun _ => (pow_succ _ _).symm

theorem normalize (hx : Calc C x) (hn : Calc C n) (h : ∀ i,n i ≠ 0) :
    Calc C fun i => Rat.normalize (x i) (n i) (h i) := by
  have hg := hx.abs.gcd hn
  apply ((hx.idiv_nat hg).pair (hn.div hg)).recode
  intro i;rw [rat_bits,Rat.num_normalize,Rat.den_normalize]

theorem makeRat (hx : Calc C x) (hn : Calc C n) : Calc C fun i => mkRat (x i) (n i) := by
  apply hn.nonzero.cases
  · refine ((hx.restrict _).normalize (hn.restrict _) (fun i => of_decide_eq_true i.property)).congr ?_
    intro i;exact Rat.normalize_eq_mkRat _
  apply (const _ (0:ℚ)).congr
  intro i
  have hs : n i.val = 0 := by simpa using i.property
  rw [hs,Rat.mkRat_eq_divInt,Int.natCast_zero,Rat.divInt_zero]

theorem ratio (hx : Calc C x) (hy : Calc C y) : Calc C fun i => Rat.divInt (x i) (y i) := by
  apply ((hy.negative.ite hx.ineg hx).makeRat hy.abs).congr
  intro i
  rw [Rat.mkRat_eq_divInt]
  by_cases h : y i < 0
  · simp [h,show ((y i).natAbs:ℤ) = -y i by omega,Rat.divInt_neg]
  simp [h,show ((y i).natAbs:ℤ)=y i by omega]

theorem ofInt (hx : Calc C x) : Calc C fun i => (x i:ℚ) :=
  (hx.ratio (const _ 1)).congr fun _ => Rat.divInt_one _

theorem toRat (hn : Calc C n) : Calc C fun i => (n i:ℚ) :=
  hn.ofNat.ofInt.congr fun _ => by simp

theorem ratParts (ha : Calc C a) : Calc C fun i => ((a i).num,(a i).den) :=
  ha.recode fun _ => rat_bits _
theorem num (ha : Calc C a) : Calc C fun i => (a i).num := ha.ratParts.fst
theorem den (ha : Calc C a) : Calc C fun i => (a i).den := ha.ratParts.snd
theorem floor (ha : Calc C a) : Calc C fun i => ⌊a i⌋ :=
  (ha.num.idiv_nat ha.den).congr fun _ => Rat.floor_def'.symm

theorem qneg (ha : Calc C a) : Calc C fun i => -a i :=
  (ha.num.ineg.pair ha.den).recode fun _ => by rw [rat_bits,Rat.neg_num,Rat.neg_den]

theorem qadd (ha : Calc C a) (hb : Calc C b) : Calc C fun i => a i + b i :=
  (((ha.num.imul hb.den.ofNat).iadd (ha.den.ofNat.imul hb.num)).ratio
    (ha.den.ofNat.imul hb.den.ofNat)).congr fun _ => (Rat.add_num_den _ _).symm

theorem qsub (ha : Calc C a) (hb : Calc C b) : Calc C fun i => a i - b i :=
  (ha.qadd hb.qneg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem qmul (ha : Calc C a) (hb : Calc C b) : Calc C fun i => a i * b i := by
  apply ((ha.num.imul hb.num).ratio (ha.den.ofNat.imul hb.den.ofNat)).congr
  intro i
  rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem qdiv (ha : Calc C a) (hb : Calc C b) : Calc C fun i => a i / b i := by
  apply ((ha.num.imul hb.den.ofNat).ratio (ha.den.ofNat.imul hb.num)).congr
  intro i
  rw [← Rat.divInt_div_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem qpow (ha : Calc C a) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => a i ^ n i :=
  ((ha.num.ipow hn hs).pair (ha.den.pow hn hs)).recode fun _ => by
    rw [rat_bits,Rat.num_pow,Rat.den_pow]

theorem qle (ha : Calc C a) (hb : Calc C b) : Calc C fun i => decide (a i ≤ b i) := by
  apply ((ha.num.imul hb.den.ofNat).ile (hb.num.imul ha.den.ofNat)).congr
  intro i
  have he := Rat.divInt_le_divInt (a := (a i).num) (c := (b i).num)
    (by exact_mod_cast Rat.den_pos (a i) : (0:ℤ) < (a i).den)
    (by exact_mod_cast Rat.den_pos (b i) : (0:ℤ) < (b i).den)
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at he
  apply Bool.eq_iff_iff.mpr;simp [he]

end Calc


end JointAreaLaws.Code
