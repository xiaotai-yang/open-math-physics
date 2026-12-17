import Magnets.Ring.Spin

/-! # One step of the contraction for spin influence -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable {x₀ : Λ}

lemma improve_scalar {b μ θ c x y : ℝ}
    (u : 0 ≤ b) (v : 0 ≤ μ) (w : 0 ≤ y) (r : 0 ≤ κ) (s : 0 ≤ ε)
    (l : 1 ≤ M) (h : c ≤ θ) (m : θ ≤ 1)
    (p : ∀ τ : ℝ, |τ| ≤ 1 →
      2*τ*x ≤ c*(2*b*μ+3*κ*y)+114*((κ+2*ε)*y)*M^6) :
    |x| ≤ θ*b*μ + (120*M^6*(κ+ε))*y := by
  have a : 1 ≤ M^6 := one_le_pow₀ l
  have i := p 1 (by simp)
  have j := p (-1) (by simp)
  have z := mul_le_mul_of_nonneg_left a (mul_nonneg r w)
  have q := mul_le_mul_of_nonneg_left a (mul_nonneg s w)
  have d := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*b*μ)
  have e := mul_le_mul_of_nonneg_right (h.trans m) (by positivity : 0 ≤ 3*κ*y)
  exact abs_le.mpr ⟨by linarith only [j,z,q,d,e,mul_nonneg r w,mul_nonneg s w],
    by linarith only [i,z,q,d,e,mul_nonneg r w,mul_nonneg s w]⟩

theorem Prepared.improve {X : Stream (cuff Λ x₀.val n)} (G : Prepared D x₀.val n r X K M ε)
    (g : 0 < N) (h : N ≤ r) (e : n = outer r N)
    (p : Influence D.gibbs x₀ a n b₀ κ) (v : b₀ ∈ Set.Icc (0:ℝ) 1) (k : 0 ≤ κ)
    (l : gainFactor K / N ≤ u) (m : u ≤ 1) :
    Influence D.gibbs x₀ a (6*n) (u*b₀) (120*M^6*(κ+ε)) := by
  intro Q b c
  apply improve_scalar v.1 (Complex.nonneg_iff.mp (D.gibbs.mean_nonneg b)).1
    (norm_nonneg _) k G.tiny G.allow.big l m
  intro τ t
  have y := G.estimate g h e (p.admissible v k b c t G.tiny)
  rw [response_center c G.pos] at y
  exact y.trans_eq (by ring)

lemma Influence.enlarge {w : ℝ} (p : Influence ρ x₀ a n b₀ κ)
    (h : n ≤ s) (j : b₀ ≤ u) (l : κ ≤ w) :
    Influence ρ x₀ a s u w := fun Q b c =>
  (p Q b (central_mono c (ball_step _ h))).trans (add_le_add
    (mul_le_mul_of_nonneg_right j (Complex.nonneg_iff.mp (ρ.mean_nonneg b)).1)
    (mul_le_mul_of_nonneg_right l (norm_nonneg Q)))

end Magnets.Ward
