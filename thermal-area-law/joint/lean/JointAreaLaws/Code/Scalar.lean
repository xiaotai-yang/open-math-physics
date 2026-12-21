import JointAreaLaws.Code.Block
import JointAreaLaws.Numeric.Queries

/-! Actual bit routines for rational logarithms, integer query scores, and the ratio of two contracted traces. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Numeric
variable {I : Type} {C : Context I} {n q p : I → ℕ} {x y : I → ℤ} {a b : I → ℚ}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {e : ∀ i,Order (X i)} {f : ∀ i,Order (Y i)} {P : ∀ i,Block (X i)} {Q : ∀ i,Block (Y i)}

theorem Calc.series (ha : Calc C a) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => Numeric.series (n i) (a i) := by
  apply hn.sumRange hs (fun i k => a i ^ (k+1)/(k+1:ℚ))
  intro J D u k he hk
  have h := (he.small hs).mono (a := fun j => (k j).val+1) fun j => (k j).isLt
  exact ((he.lift ha).qpow hk.succ h).qdiv (hk.toRat.qadd (const _ 1))

theorem Calc.digits (hn : Calc C n) : Calc C fun i => Numeric.digits (n i) := hn.log2.succ

theorem Size.digits (hn : Size C.r n) : Small C.r fun i => Numeric.digits (n i) := by
  refine (hn.nat.add_right 1).mono fun i => Nat.add_le_add_right ?_ _
  by_cases hz : n i = 0
  · rw [hz];exact le_rfl
  exact (Nat.lt_size.mpr (Nat.log2_self_le hz)).le

theorem Calc.binaryLog (hn : Calc C n) (hs : Small C.r n) (hq : Calc C q) (hx : Calc C x) :
    Calc C fun i => Numeric.binaryLog (n i) (q i) (x i) := by
  have hd := hq.digits
  have ht := (const C (2:ℚ)).qpow hd hq.size.digits
  have hu := (hx.ofInt.qadd hd.toRat).qmul ((const C ((1:ℚ)/2)).series hn hs)
  exact hu.qsub (((const C 1).qsub (hq.toRat.qdiv ht)).series hn hs)

theorem Packed.log (hp : Packed C e P) (hw : Width C X) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => (P i).log (n i) := hn.binaryLog hs (hp.integer hw).abs hp.power

theorem Calc.query (h : Calc C a) (g : Calc C b) {mesh : I → ℚ} (hm : Calc C mesh) :
    Calc C fun i => Numeric.query (mesh i) (a i) (b i) :=
  (((h.qsub g).qdiv (hm.qpow (const _ 2) (Small.const _ 2))).qadd
    (const C ((1:ℚ)/2))).floor

theorem Calc.taxApprox (hw : Width C X) (hq : Calc C q) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => Numeric.taxApprox (X i) (q i) (n i) :=
  hn.binaryLog hs hw.known hq.double.ofNat.ineg

theorem Calc.zpow (h : Calc C a) (hx : Calc C x) (hs : Small C.r fun i => (x i).natAbs) :
    Calc C fun i => (a i)^(x i) := by
  have hp := h.qpow hx.abs hs
  apply (hx.negative.ite ((const _ 1).qdiv hp) hp).congr
  intro i
  by_cases hh : x i < 0
  · have ht : x i = -((x i).natAbs:ℤ) := by omega
    rw [decide_eq_true hh,if_pos rfl,one_div,← zpow_natCast,← zpow_neg,← ht]
  rw [if_neg (by simpa using hh),← zpow_natCast,Int.natAbs_of_nonneg (le_of_not_gt hh)]

theorem Packed.rational (hp : Packed C e P) (hq : Packed C f Q)
    (hw : Width C X) (hv : Width C Y) (hn : Calc C n) (hs : Small C.r n)
    {b : I → ℕ} (hb : Small C.r b)
    (h : ∀ i, (P i).sumDigit ≠ 0 → (P i).power-(Q i).power ≤ (b i:ℤ)) :
    Calc C fun i => Numeric.rational (n i) (P i) (Q i) := by
  have ha := hp.sumDigit hw
  have hk := hp.power.isub hq.power
  let k i := (P i).power-(Q i).power
  let z i := (P i).sumDigit = 0 ∨ k i < -(n i:ℤ)
  have hz : Calc C (fun i => decide (z i)) := by
    refine (((ha.fst.ieq (Calc.const _ 0)).and (ha.snd.ieq (Calc.const _ 0))).or
      (hk.ilt hn.ofNat.ineg)).congr ?_
    intro i;apply Bool.eq_iff_iff.mpr;simp [z,k,Prod.ext_iff]
  apply hz.cases
  · refine (Calc.const _ (0:ℚ × ℚ)).congr ?_
    intro i
    have hh := of_decide_eq_true i.property
    unfold z k at hh
    simp only [Numeric.rational,if_pos hh];rfl
  let ok (i : I) := decide (z i) ≠ true
  have hu (i : Subtype ok) : ¬ z i.val := fun e => i.property (decide_eq_true e)
  have hl : Small (C.restrict ok).r (fun i => (k i.val).natAbs) := by
    refine ((hb.add hs).reindex (@Subtype.val I ok)).mono ?_
    intro i
    have hg := not_or.mp (hu i)
    have he : k i.val ≤ (b i.val:ℤ) := h _ hg.1
    have ht := hg.2
    omega
  have he := ((Calc.const (C.restrict ok) (2:ℚ)).zpow (hk.restrict ok) hl).qdiv
    ((hq.integer hv).ofInt.restrict ok)
  apply ((he.qmul (ha.fst.ofInt.restrict ok)).pair (he.qmul (ha.snd.ofInt.restrict ok))).congr
  intro i
  have hh := hu i
  unfold z k at hh
  simp only [Numeric.rational,if_neg hh]


end JointAreaLaws.Code
