import Magnets.Ward.Second
import Magnets.Ward.Square

/-! # A finite family of radii with a common separation factor -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}

variable {m₀ i j : ℕ}

def side (r m₀ i : ℕ) := r*m₀^i
def outer (r m₀ : ℕ) := side r m₀ m₀
def multFactor (K : ℝ) := 2*crossFactor K + 6*bandFactor K

lemma side_le (p : 0 < m₀) (i₀ : i ≤ j) : side r m₀ i ≤ side r m₀ j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p i₀)

lemma side_min (p : 0 < m₀) (i : ℕ) : r ≤ side r m₀ i := by
  simpa only [side,pow_zero,mul_one] using side_le (r:=r) p (Nat.zero_le i)

lemma scale_pos (p : 0 < m₀) (q : m₀ ≤ r) (i : ℕ) : 0 < side r m₀ i :=
  p.trans_le (q.trans (side_min p _))

lemma scale_lt (p : 0 < m₀) (q : m₀ ≤ r) (l : i < j) :
    (side r m₀ i:ℝ)*invs (side r m₀ j) ≤ 1/m₀ := by
  have k := scale_pos p q j
  rw [le_div_iff₀ (by positivity : (0:ℝ)<m₀),mul_right_comm,invs,←div_eq_mul_inv,
    div_le_iff₀ (by positivity : (0:ℝ)<side r m₀ j),one_mul]
  exact_mod_cast (show side r m₀ i * m₀ ≤ side r m₀ j by
    rw [show side r m₀ i * m₀ = side r m₀ (i+1) by rw [side,side,pow_succ,mul_assoc]]
    exact side_le p l)

lemma scale_loss (p : 0 < m₀) (q : m₀ ≤ r) (l : i < m₀) :
    loss (outer r m₀) (side r m₀ i) 1 ≤ 2/m₀ := by
  have a := scale_lt p q l
  have b := one_div_le_one_div_of_le (Nat.cast_pos.mpr p)
    (Nat.cast_le.mpr (q.trans (side_min p i)) : (m₀:ℝ) ≤ side r m₀ i)
  rw [loss,outer,Nat.cast_one,one_mul]
  rw [one_div] at b
  unfold invs
  unfold invs at a
  linear_combination a + b

lemma scale_pair (p : 0 < m₀) (q : m₀ ≤ r) (l : i < m₀) (v : j ≤ i) :
    loss (outer r m₀) (side r m₀ i) (side r m₀ j) ≤ 2/m₀ + if i=j then 1 else 0 := by
  rw [loss,outer]
  rcases v.eq_or_lt with e|e
  · subst j
    rw [mul_comm _ (invs (side r m₀ i)),invs_cancel (scale_pos p q i),if_pos rfl]
    have h : (0:ℝ) ≤ 1/m₀ := by positivity
    linear_combination scale_lt p q l + h
  rw [if_neg e.ne']
  linear_combination scale_lt p q l + scale_lt p q e

lemma many_first (a : 1 ≤ K) (b : 0 ≤ u) (p : 0 < m₀) (q : m₀ ≤ r) (l : i < m₀) :
    firstCost K u δ M (outer r m₀) (side r m₀ i) ≤
      2*δ*M^3 + 2*u*bandFactor K/m₀ := by
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (scale_loss p q l)
    (mul_nonneg b (factor_pos a).le)).trans_eq (by ring))

lemma many_cross (a : 1 ≤ K) (b : 0 ≤ u) (p : 0 < m₀) (q : m₀ ≤ r) (l : i < m₀)
    (v : j ≤ i) :
    mixedCost K u δ M (outer r m₀) (side r m₀ i) (side r m₀ j) ≤
      23*δ*M^6 + u*multFactor K/m₀ + if i=j then u*crossFactor K else 0 := by
  have h := mul_le_mul_of_nonneg_left (scale_loss p q (v.trans_lt l))
    (mul_nonneg b (factor_pos a).le)
  have o := mul_le_mul_of_nonneg_left (scale_pair p q l v)
    (mul_nonneg b (crossFactor_pos a).le)
  unfold mixedCost multFactor
  split <;> rename_i x
  · rw [if_pos x] at o
    linear_combination 3*h + o
  rw [if_neg x] at o
  linear_combination 3*h + o

end Magnets.Ward
