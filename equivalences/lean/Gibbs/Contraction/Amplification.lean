import Gibbs.Contraction.Iterate
import Gibbs.Analysis.Absorb

/-! # An arbitrary fixed power of the original boundary test with no volume loss -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {F : Family d} {H : Sample d}

lemma volume_error (d a : ℕ) {K c : ℝ} (p : 0 < K) (q : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ (r : ℕ) (S : Region d), Small S (a*r) → S.Nonempty →
      K * (S.card:ℝ)^3 * exp (-c*r) ≤ D * exp (-(c/2)*r) := by
  obtain ⟨A,u,v⟩ := poly_exp (d*3) (show (0:ℝ) ≤ 2*a by positivity) q
  refine ⟨K*A,by positivity,?_⟩
  intro r S y x
  have h : (S.card:ℝ) ≤ (1 + (2*a : ℝ)*r)^d := by
    rw [add_comm, mul_assoc]
    exact_mod_cast small_card y x
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (v r (by positivity))) p.le
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 3) (exp_pos _).le

end Contraction
open Contraction
variable {d R : ℕ} {J : ℝ} {F : Family d}

theorem Bounds.uniform_step (b : Bounds F R J) (a : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ G ⊆ F, ∀ (r : ℕ), R ≤ r → ∀ δ : ℝ, 0 ≤ δ → BoundaryAt G a r δ →
      ∀ H ∈ G, Step H r (a*r) δ (K * exp (-c*r)) := by
  obtain ⟨L,m,p,q,f⟩ := b.shell_contraction
  obtain ⟨K,u,v⟩ := volume_error d a p q
  refine ⟨K,m/2,u,by positivity,?_⟩
  intro G sub r h δ x t H w I i z y e B C l k g
  have j := Diameter.of_boundary (t H w I i z y) x
  have a := f H (sub w) h i z B C δ l x k j (g.subset annulus_sub)
  exact a.relax (add_le_add le_rfl (v _ _ e (z.mono (sub_hood i))))

/-- The reference test at one width controls every test at a larger width,
including disconnected regions. -/
theorem Bounds.amplify (b : Bounds F R J) (a k : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ G ⊆ F, ∀ (r : ℕ), R ≤ r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → BoundaryAt G (a+8*k) r δ →
      ∀ H ∈ G, ∀ I (i : I ⊆ H.sites), I.Nonempty → Small I (a*r) →
      ∀ s : ℕ, 4*k*r ≤ s → InsensitiveAt H I i s (2 * (δ^k + k*(K*exp (-c*r)))) := by
  obtain ⟨K,c,p,q,f⟩ := b.uniform_step (a+8*k)
  refine ⟨K,c,p,q,?_⟩
  intro G sub r h δ x y t H w I i z m s l
  have u := Step.iterate (k := k) (f G sub r h δ x t H w) x y (by positivity) i z m
    (by rw [add_mul])
  exact u.boundary.relax l le_rfl

end Gibbs
