import JointAreaLaws.Code.Binary

/-! Binary increment, predecessor, comparison, exact addition, truncated subtraction and multiplication. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I : Type} {C : Context I} {x y : I → ℕ}

theorem splitDigit (v : ℕ) : v = 2*v.div2 + (if v.bodd then 1 else 0) := by
  have hh := Nat.bit_bodd_div2 v
  cases e : v.bodd <;> simp [e,Nat.bit] at hh ⊢ <;> omega

namespace Calc

theorem succ (h : Calc C x) : Calc C fun i => x i + 1 := by
  refine h.halving (fun _ n => n+1) (fun _ _ _ _ _ _ h => h.add (Size.const _ 1))
    (const _ _) ?_
  intro J D f n he hn hp hu hv
  refine ((hu.bodd.ite hv hu.half).bit hu.bodd.not).congr ?_
  intro i
  have ht := splitDigit (n i)
  cases e : (n i).bodd <;> simp [e,Nat.bit] at ht ⊢ <;> omega

theorem pred (h : Calc C x) : Calc C fun i => x i - 1 := by
  refine h.halving (fun _ n => n-1)
    (fun _ _ _ _ _ _ h => h.below fun _ => Nat.sub_le _ _) (const _ _) ?_
  intro J D f n he hn hp hu hv
  refine ((hu.bodd.ite hu.half hv).bit hu.bodd.not).congr ?_
  intro i
  have ht := splitDigit (n i)
  have := hp i
  cases e : (n i).bodd <;> simp [e,Nat.bit] at ht ⊢ <;> omega

theorem add (h : Calc C x) (g : Calc C y) : Calc C fun i => x i + y i := by
  refine h.paired g (fun _ n m => n+m) (fun _ _ _ _ _ _ _ _ a b => a.add b)
    (const _ _) ?_
  intro J D f n m he hn hm hp hu hv hr
  have hcarry := hu.bodd.and hv.bodd
  have hbit := hu.bodd.bool_map₂ hv.bodd Bool.xor
  refine ((hcarry.ite hr.succ hr).bit hbit).congr ?_
  intro i
  have ha := splitDigit (n i)
  have hb := splitDigit (m i)
  cases a : (n i).bodd <;> cases b : (m i).bodd <;>
    simp [a,b,Nat.bit] at ha hb ⊢ <;> omega

def lowerBit (a b : Bool) := (!a) && b

theorem compare_bit (n m : ℕ) :
    (if decide (n.div2 < m.div2) then true else if decide (m.div2 < n.div2) then false
      else lowerBit n.bodd m.bodd) = decide (n < m) := by
  have ha := splitDigit n
  have hb := splitDigit m
  apply Bool.eq_iff_iff.mpr
  cases a : n.bodd <;> cases b : m.bodd <;> simp [a,b,lowerBit] at ha hb ⊢ <;> omega

theorem lt (h : Calc C x) (g : Calc C y) : Calc C fun i => decide (x i < y i) := by
  let F (_ : I) (n m : ℕ) := (decide (n < m),decide (m < n))
  have ht : Calc C (fun i => F i (x i) (y i)) := by
    refine h.paired g F (fun _ _ _ _ _ _ _ _ _ _ => (Size.bool _ _).prod (Size.bool _ _))
      (const _ _) ?_
    intro J D f n m he hn hm hp hu hv hr
    exact ((hr.fst.ite (const _ true) (hr.snd.ite (const _ false)
        (hu.bodd.bool_map₂ hv.bodd lowerBit))).congr (fun i => compare_bit (n i) (m i))).pair
      ((hr.snd.ite (const _ true) (hr.fst.ite (const _ false)
        (hv.bodd.bool_map₂ hu.bodd lowerBit))).congr (fun i => compare_bit (m i) (n i)))
  exact ht.fst

theorem le (h : Calc C x) (g : Calc C y) : Calc C fun i => decide (x i ≤ y i) :=
  (g.lt h).not.congr fun _ => by apply Bool.eq_iff_iff.mpr;simp

theorem eq (h : Calc C x) (g : Calc C y) : Calc C fun i => decide (x i = y i) :=
  ((h.le g).and (g.le h)).congr fun _ => by apply Bool.eq_iff_iff.mpr;simp;omega

theorem sub (h : Calc C x) (g : Calc C y) : Calc C fun i => x i - y i := by
  refine h.paired g (fun _ n m => n-m)
    (fun _ _ _ _ _ _ _ _ u _ => u.below fun _ => Nat.sub_le _ _) (const _ _) ?_
  intro J D f n m he hn hm hp hu hv hr
  have hborrow := hu.bodd.bool_map₂ hv.bodd lowerBit
  have hbit := hu.bodd.bool_map₂ hv.bodd Bool.xor
  refine ((hu.le hv).ite (const _ 0) ((hborrow.ite hr.pred hr).bit hbit)).congr ?_
  intro i
  have ha := splitDigit (n i)
  have hb := splitDigit (m i)
  cases a : (n i).bodd <;> cases b : (m i).bodd <;>
    simp [a,b,Nat.bit,lowerBit] at ha hb ⊢ <;> split_ifs <;> omega

theorem double (h : Calc C x) : Calc C fun i => 2*x i :=
  (h.add h).congr fun _ => by rw [two_mul]

theorem mul (h : Calc C x) (g : Calc C y) : Calc C fun i => x i * y i := by
  refine h.halving (fun i n => n*y i) (fun _ _ _ _ he _ hu => hu.mul (he.bound g.size))
    ((const _ (0:ℕ)).congr fun _ => by simp) ?_
  intro J D f n he hn hp hu hv
  refine (hu.bodd.ite (hv.double.add (he.lift g)) hv.double).congr ?_
  intro i
  have ht := congrArg (fun t => t*y (f i)) (splitDigit (n i))
  cases a : (n i).bodd <;> simp [a,add_mul,mul_assoc] at ht ⊢ <;> omega

end Calc


end JointAreaLaws.Code
