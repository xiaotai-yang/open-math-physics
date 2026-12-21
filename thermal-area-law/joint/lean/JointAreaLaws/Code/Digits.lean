import JointAreaLaws.Code.Descent
import Mathlib.Data.Nat.Size

/-! Binary length and primitive digit operations. The cost of an integer depends on its digit count, even when its value is exponentially larger. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I : Type} {C : Context I} {x y r : I → ℕ}

theorem digits_count (n : ℕ) : (bits n).length = 2*n.size+1 := by rw [nat_length,Nat.size_eq_bits_len]

theorem Size.nat (h : Size r x) : Small r fun i => (x i).size :=
  Small.mono h fun i => by dsimp only;rw [digits_count];omega

theorem Small.nat_size (h : Small r fun i => (x i).size) : Size r x :=
  ((h.scale 2).add_right 1).mono fun _ => (digits_count _).le

theorem Small.encoded (h : Small r x) : Size r x :=
  Small.nat_size (h.mono fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)

theorem Size.below (h : Size r y) (hxy : ∀ i,x i ≤ y i) : Size r x :=
  Small.nat_size (h.nat.mono fun i => Nat.size_le_size (hxy i))

theorem Size.add (h : Size r x) (g : Size r y) : Size r (fun i => x i+y i) := by
  apply Small.nat_size (((h.nat.add g.nat).add_right 1).mono _)
  intro i
  dsimp only
  rw [Nat.size_le,pow_succ,Nat.mul_two]
  exact Nat.add_lt_add ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

theorem Size.mul (h : Size r x) (g : Size r y) : Size r (fun i => x i*y i) := by
  apply Small.nat_size ((h.nat.add g.nat).mono _)
  intro i
  dsimp only
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem Size.pow (h : Size r x) (g : Small r y) : Size r (fun i => x i^y i) := by
  apply Small.nat_size (((h.nat.mul g).add_right 1).mono _)
  intro i
  dsimp only
  rw [Nat.size_le,pow_succ,pow_mul]
  have ht := Nat.pow_le_pow_left (Nat.lt_size_self (x i)).le (y i)
  have hv : 0 < (2^(x i).size)^y i := by positivity
  omega

namespace Calc

theorem toBits (h : Calc C x) : Calc C fun i => (x i).bits := h.recode fun _ => nat_bits _
theorem binary (h : Calc C fun i => (x i).bits) : Calc C x :=
  h.recode fun _ => (nat_bits _).symm

theorem nonzero (h : Calc C x) : Calc C fun i => decide (x i ≠ 0) := by
  apply h.toBits.full.congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [ahead,← List.length_eq_zero_iff,Nat.size_eq_bits_len,Nat.size_eq_zero]

theorem bodd (h : Calc C x) : Calc C fun i => (x i).bodd := by
  apply (h.toBits.headD false).congr
  intro i;rw [Nat.bodd_eq_bits_head]
  cases (x i).bits <;> rfl

theorem half (h : Calc C x) : Calc C fun i => (x i).div2 :=
  binary (h.toBits.tail.congr fun _ => (Nat.div2_bits_eq_tail _).symm)

theorem bit (h : Calc C x) {b : I → Bool} (hb : Calc C b) :
    Calc C fun i => Nat.bit (b i) (x i) := by
  have he := h.nonzero.or hb
  refine he.cases _ ?_ ?_
  · apply binary
    apply ((hb.restrict _).cons (h.toBits.restrict _)).congr
    intro i
    exact (Nat.bits_append_bit _ _ (fun hu => by simpa [hu] using i.property)).symm
  apply (Calc.const _ (0:ℕ)).congr
  intro i
  have hu := i.property
  simp at hu
  rw [hu.1,hu.2];rfl

end Calc

def high (n k : ℕ) := n/2^k
@[simp] theorem high_zero (n : ℕ) : high n 0 = n := by simp [high]
theorem high_succ (n k : ℕ) : high n (k+1) = (high n k).div2 := by
  rw [high,high,Nat.div2_val,Nat.div_div_eq_div_mul,pow_succ]

theorem high_done (n k : ℕ) : high n k = 0 ↔ n.size ≤ k :=
  (Nat.div_eq_zero_iff_lt (by positivity : 0 < 2^k)).trans Nat.size_le.symm

theorem high_le (n k : ℕ) : high n k ≤ n := Nat.div_le_self _ _

theorem high_size (h : Size r x) (y : I → ℕ) :
    Sized r y (fun i k => high (x i) k) :=
  (Size.reindex h owner).below (fun _ => high_le _ _)


end JointAreaLaws.Code
