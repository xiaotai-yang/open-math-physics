import JointAreaLaws.Code.Signed

/-! Rational normalization uses two Euclidean divisions per binary digit of the first operand. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def euclid (v : ℕ × ℕ) :=
  if v.1 ≠ 0 then (v.2%v.1,v.1) else v

def pairDiv (v : ℕ × ℕ) := euclid (euclid v)

theorem reduce (v : ℕ × ℕ) : (pairDiv v).1 ≤ v.1/2 := by
  rcases v with ⟨a,b⟩
  by_cases ha : a = 0
  · subst a;simp [pairDiv,euclid]
  have ht := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
  by_cases hz : b%a = 0
  · simp [pairDiv,euclid,ha,hz]
  simp only [pairDiv,euclid,ha,hz,ne_eq,not_false_eq_true,if_true]
  by_cases he : b%a ≤ a/2
  · have := Nat.mod_lt a (Nat.pos_of_ne_zero hz);omega
  rw [Nat.mod_eq_sub_mod ht.le]
  have := Nat.mod_le (a-b%a) (b%a)
  omega

theorem euclid_invariant (v : ℕ × ℕ) :
    (euclid v).1.gcd (euclid v).2 = v.1.gcd v.2 ∧
    (euclid v).1 ≤ max v.1 v.2 ∧ (euclid v).2 ≤ max v.1 v.2 := by
  unfold euclid;split
  · exact ⟨(Nat.gcd_rec _ _).symm,(Nat.mod_le _ _).trans (le_max_right _ _),le_max_left _ _⟩
  exact ⟨rfl,le_max_left _ _,le_max_right _ _⟩

def descent (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | k+1 => pairDiv (descent a b k)

theorem descent_spec (a b k : ℕ) :
    (descent a b k).1.gcd (descent a b k).2 = a.gcd b ∧
    (descent a b k).1 ≤ high a k ∧ (descent a b k).2 ≤ a+b := by
  induction k with
  | zero => simp [descent]
  | succ k ih =>
    rw [descent,high_succ,Nat.div2_val]
    obtain ⟨hg,hh,hl⟩ := euclid_invariant (descent a b k)
    obtain ⟨ht,_,hr⟩ := euclid_invariant (euclid (descent a b k))
    refine ⟨ht.trans (hg.trans ih.1),(reduce _).trans (Nat.div_le_div_right ih.2.1),?_⟩
    have ha := high_le a k
    exact hr.trans ((max_le hh hl).trans (max_le (ih.2.1.trans (ha.trans (by omega))) ih.2.2))

theorem descent_done (a b : ℕ) : (descent a b a.size).2 = a.gcd b := by
  obtain ⟨h,he,_⟩ := descent_spec a b a.size
  rw [(high_done _ _).mpr le_rfl] at he
  rwa [Nat.eq_zero_of_le_zero he,Nat.gcd_zero_left] at h

namespace Calc
variable {I : Type} {C : Context I} {x y : I → ℕ}

theorem euclidean {v : I → ℕ × ℕ} (hv : Calc C v) :
    Calc C fun i => euclid (v i) := by
  apply (hv.fst.nonzero.ite ((hv.snd.mod hv.fst).pair hv.fst) hv).congr
  intro i;simp [euclid]

theorem gcd (h : Calc C x) (g : Calc C y) : Calc C fun i => (x i).gcd (y i) := by
  let S i := descent (x i) (y i)
  have hs : Sized C.r (fun i => (x i).size) S := by
    apply Sized.pair (S := fun i k => (S i k).1) (T := fun i k => (S i k).2)
    · exact Sized.bounded h.size fun i k _ =>
        (descent_spec _ _ _).2.1.trans (high_le _ _)
    exact Sized.bounded (h.size.add g.size) fun i k _ => (descent_spec _ _ _).2.2
  have he := h.bitSize.counted h.size.nat S (h.pair g) hs
    (fun _ _ _ _ _ _ _ ht => ht.euclidean.euclidean)
  exact he.snd.congr fun _ => descent_done _ _

end Calc


end JointAreaLaws.Code
