import Gibbs.Cascade.Estimate

/-! # One volume-independent constant works at every lower order -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cascade
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Sandwich Direct
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {A : Op μ} {F : Family d}
variable {W Y Z : Op (D.V Λ)} {N : ℕ}
  {f g : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ)}

def gain (N p : ℕ) := ((2*N:ℕ):ℝ)^p+3*3^p

lemma positive (N p : ℕ) : 0 < gain N p := by unfold gain;positivity

def Controls (D : Layout d) {Λ : Region d} (f : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ))
    (p : ℕ) (b : ℝ) :=
  ∀ {x : Site d} {q : ℕ} {a : ℝ} {A : Op (D.V Λ)}, q ≤ p →
    Tiny D x q a A → Tiny D x q (a*b) (f A)

theorem Accurate.controls (v : Accurate D f N p) (i : 1 ≤ N) :
    Controls D f p (gain N p) := by
  intro x q a A k t
  have a₀ := Moment.nonneg t
  have j : 1 ≤ 2*N := by omega
  apply tiny j
  · exact mul_le_mul ((embed_norm _ _).trans t.1)
      ((pow_le_pow_right₀ (Nat.one_le_cast.mpr j) k).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity) a₀
  intro n w
  obtain ⟨Y,l,h⟩ := approximate v t i k (show N ≤ n/2 by omega) (show 2*(n/2) ≤ n by omega)
  have o : (n:ℝ) ≤ ((n/2:ℕ):ℝ)*3 := by exact_mod_cast (show n ≤ n/2*3 by omega)
  refine ⟨Y,l,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) o q)
    (norm_nonneg _)).trans
  rw [mul_pow,←mul_assoc]
  apply (mul_le_mul h (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) k)
    (by positivity) (by positivity)).trans
  rw [mul_comm 3 a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) a₀

lemma Controls.comp (v : Controls D f p a) (w : Controls D g p b) :
    Controls D (g.comp f) p (a*b) := by
  intro x q r A k t
  rw [←mul_assoc]
  exact w k (v k t)

end Gibbs.Cascade
