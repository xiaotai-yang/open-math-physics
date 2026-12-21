import JointAreaLaws.Code.Arithmetic

/-! Binary long division returns quotient and remainder together. Zero divisors follow Lean's convention. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I : Type} {C : Context I} {x y : I → ℕ}

def shift (n m : ℕ) := Nat.bit n.bodd (n.div2 % m)
def divStep (n m : ℕ) :=
  if m ≤ shift n m then (2*(n.div2/m)+1,shift n m - m)
  else (2*(n.div2/m), shift n m)

theorem div_step (n m : ℕ) (hm : m ≠ 0) : divStep n m = (n/m,n%m) := by
  have hd : n = 2*(n.div2/m)*m + shift n m := by
    have h := splitDigit n
    have ht := Nat.mod_add_div n.div2 m
    cases e : n.bodd <;> simp [shift,e,Nat.bit] at h ⊢ <;> linarith
  have hl : shift n m < 2*m := by
    have hh := Nat.mod_lt n.div2 (Nat.pos_of_ne_zero hm)
    cases e : n.bodd <;> simp [shift,e,Nat.bit] <;> omega
  unfold divStep
  split
  · have hh : n/m = 2*(n.div2/m)+1 := Nat.div_eq_of_lt_le (by linarith) (by linarith)
    rw [Nat.mod_eq_sub_mul_div,hh,mul_add,mul_one,← mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,
      Nat.mul_comm m (n.div2/m),← Nat.mul_assoc]
    congr 1;omega
  have hh : n/m = 2*(n.div2/m) := Nat.div_eq_of_lt_le (by linarith) (by linarith)
  rw [Nat.mod_eq_sub_mul_div,hh,Nat.mul_comm m (2*_)]
  congr 1;omega

namespace Calc

theorem divMod (h : Calc C x) (g : Calc C y) : Calc C fun i => (x i/y i,x i%y i) := by
  refine h.halving (fun i n => (n/y i,n%y i))
    (fun _ _ _ _ _ _ a => (a.below fun _ => Nat.div_le_self _ _).prod
      (a.below fun _ => Nat.mod_le _ _))
    ((const _ ((0:ℕ),(0:ℕ))).congr (by simp)) ?_
  intro J D f n he hn hp hu hv
  have hy := he.lift g
  have hs := hv.snd.bit hu.bodd
  have ht := (hy.le hs).ite ((hv.fst.double.succ).pair (hs.sub hy)) (hv.fst.double.pair hs)
  apply (hy.nonzero.ite ht ((const _ 0).pair hu)).congr
  intro j;split
  · rename_i hh;simp only [decide_eq_true_eq];exact div_step (n j) _ (of_decide_eq_true hh)
  rename_i hh
  have hz : y (f j) = 0 := by simpa using hh
  simp [hz]

theorem div (h : Calc C x) (g : Calc C y) : Calc C fun i => x i/y i := (h.divMod g).fst
theorem mod (h : Calc C x) (g : Calc C y) : Calc C fun i => x i%y i := (h.divMod g).snd

theorem min (h : Calc C x) (g : Calc C y) : Calc C fun i => Min.min (x i) (y i) :=
  ((h.le g).ite h g).congr fun _ => by simp [min_def]
theorem max (h : Calc C x) (g : Calc C y) : Calc C fun i => Max.max (x i) (y i) :=
  ((h.le g).ite g h).congr fun _ => by simp [max_def]

theorem bitSize (h : Calc C x) : Calc C fun i => (x i).size := by
  refine h.halving (fun _ n => n.size)
    (fun _ _ _ _ _ _ a => Small.encoded a.nat) (const _ 0) ?_
  intro J D f n he hn hp hu hv
  apply hv.succ.congr;intro i
  have hh := Nat.size_bit (b := (n i).bodd) (n := (n i).div2)
    (by rw [Nat.bit_bodd_div2];exact hp _)
  rw [Nat.bit_bodd_div2] at hh;exact hh.symm

theorem log2 (h : Calc C x) : Calc C fun i => (x i).log2 := by
  apply h.bitSize.pred.congr
  intro i
  by_cases hi : x i = 0
  · rw [hi];rfl
  have hp := Nat.lt_size.mpr (Nat.log2_self_le hi)
  have hl := Nat.size_le.mpr (Nat.lt_log2_self (n := x i))
  omega

end Calc


end JointAreaLaws.Code
