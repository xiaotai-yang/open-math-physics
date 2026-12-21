import JointAreaLaws.Distill.Parity

/-! Existence of parity checks with no collisions on a small set. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def clash (M : Checks I J) (x y : Str (I ⊕ J)) : ℕ :=
  if x ≠ y ∧ syndrome M x = syndrome M y then 1 else 0

def addColumn (j : J) (w : Str I) : Checks I J := fun i t => if t=j then w i else 0

omit [Fintype I] [DecidableEq I] in
theorem shift (M : Checks I J) (x : Str (I ⊕ J)) (j : J) (w : Str I) :
    syndrome (M + addColumn j w) x =
    syndrome M x + (fun i => w i * tailBits x j) := by
  funext i
  simp [syndrome,parity,addColumn,add_mul,ite_mul,sum_add_distrib,add_assoc]

theorem test_sum (x : Str (I ⊕ J)) (j : J) (hx : tailBits x j = 1) :
    size I * (∑ M : Checks I J, if syndrome M x = 0 then 1 else 0) =
      Fintype.card (Checks I J) := by
  let a (M : Checks I J) : ℕ := if syndrome M x = 0 then 1 else 0
  have he (w : Str I) : ∑ M, a M = ∑ M, a (M + addColumn j w) :=
    (Equiv.sum_comp (Equiv.addRight _) a).symm
  change size I * ∑ M, a M = _
  rw [show size I * ∑ M, a M = ∑ _w : Str I, ∑ M,a M by simp [size]]
  simp_rw [show ∀ w : Str I, ∑ M, a (M + addColumn j w) =
      ∑ M, if syndrome M x = w then 1 else 0 from by
        intro w
        exact sum_congr rfl fun M _ => by simp [a,shift,hx,add_zero_bit]] at he
  conv_lhs => arg 2; ext w; rw [he w]
  rw [sum_comm]
  simp

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem syn_add (M : Checks I J) (x y : Str (I ⊕ J)) :
    syndrome M (x+y) = syndrome M x + syndrome M y := by
  change head x + head y + parity M (tailBits x + tailBits y) = _
  rw [parity_add,add_add_add_comm];rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem syn_inj (M : Checks I J) (x y : Str (I ⊕ J)) (h : tailBits x = tailBits y)
    (he : syndrome M x = syndrome M y) : x=y := by
  rw [syndrome,syndrome,h] at he
  exact (halves _ _).mpr ⟨add_right_cancel he,h⟩

theorem clash_bound (x y : Str (I ⊕ J)) :
    size I * (∑ M : Checks I J, clash M x y) ≤ Fintype.card (Checks I J) := by
  by_cases h : tailBits x=tailBits y
  · have he (M : Checks I J) : clash M x y = 0 :=
      if_neg (fun ⟨hne,hc⟩ => hne (syn_inj M x y h hc))
    simp [he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hv : tailBits (x+y) j = 1 := (binary _).resolve_left (by
    change tailBits x j + tailBits y j ≠ 0
    rcases binary (tailBits x j) with a|a <;> rcases binary (tailBits y j) with b|b <;>
      simp_all)
  rw [← test_sum _ j hv]
  refine Nat.mul_le_mul_left _ (sum_le_sum fun M _ => ?_)
  simp only [syn_add,add_zero_bit,clash]
  split
  · rename_i h;rw [if_pos h.2]
  exact Nat.zero_le _

theorem collision_free (S : Finset (Str (I ⊕ J))) (h : S.card^2 < size I) :
    ∃ M : Checks I J, Set.InjOn (syndrome M) ↑S := by
  by_contra! hno
  have hone (M : Checks I J) : 1 ≤ ∑ x ∈ S, ∑ y ∈ S, clash M x y := by
    have he := hno M
    unfold Set.InjOn at he
    push Not at he
    obtain ⟨x,hx,y,hy,eq,ne⟩ := he
    calc
      1 = clash M x y := (if_pos ⟨ne,eq⟩).symm
      _ ≤ ∑ y ∈ S, clash M x y := single_le_sum (fun _ _ => Nat.zero_le _) hy
      _ ≤ _ := single_le_sum (f := fun z => ∑ y ∈ S, clash M z y) (fun _ _ => Nat.zero_le _) hx
  let m := Fintype.card (Checks I J)
  have hb : size I * m ≤ S.card^2 * m := by
    have ha : m ≤ ∑ M, ∑ x ∈ S, ∑ y ∈ S, clash M x y :=
      (show m = ∑ _ : Checks I J, 1 by simp [m]).le.trans (sum_le_sum (fun M _ => hone M))
    apply (Nat.mul_le_mul_left (size I) ha).trans
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, m := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_comm,mul_sum]
        exact sum_le_sum fun y _ => clash_bound x y
      _ = _ := by simp only [sum_const,smul_eq_mul,sq,mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (show 0 < m from Fintype.card_pos)).not_ge hb

end JointAreaLaws.Distill
