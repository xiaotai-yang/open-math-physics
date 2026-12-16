import Gibbs.Remote.Pull
import Gibbs.Remote.Embedding

/-!
# Carry a product estimate through a recovery channel

If the kept register has already been decoupled at the input, the
output error increases by at most twice the recovery error.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {δ ε : ℝ} {ρ : State μ} {σ τ : State ι}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {A : Op μ}

def ProductTest (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) (σ : State ι) (δ : ℝ) (A : Op μ) :=
  ‖ρ.mean A - ρ.mean (reset e σ A)‖ ≤ δ * ‖A‖

lemma ProductTest.relax (h : ProductTest ρ e σ δ A) (k : δ ≤ ε) :
    ProductTest ρ e σ ε A :=
  le_trans h (mul_le_mul_of_nonneg_right k (norm_nonneg _))

lemma ProductTest.change (h : ProductTest ρ e σ δ A) (a : A.IsHermitian)
    (k : CkgGap.trNorm (σ.mat-τ.mat) ≤ ε) : ProductTest ρ e τ (δ + ε) A := by
  rw [ProductTest,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ρ.mean (reset e σ A)) _).trans
    (add_le_add h (reset_change e ρ σ τ a k))

lemma ProductTest.restrict (f : Op μ →⋆ₐ[ℂ] Op κ) (ω : State κ)
    (h : ProductTest (ω.onAlgebra f) e σ δ A) (a : (f A).IsHermitian) (k : 0 ≤ δ) :
    ProductTest ω (f.comp e) σ δ (f A) := by
  letI := ω.has_index
  rw [ProductTest,reset_embed]
  rw [ProductTest,State.onAlgebra_mean,State.onAlgebra_mean] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_of f a) k)

lemma pay_three {x y u v : ℂ} {δ ε : ℝ}
    (a : ‖x-y‖ ≤ ε) (b : ‖y-u‖ ≤ δ) (c : ‖v-u‖ ≤ ε) :
    ‖x-v‖ ≤ δ + 2*ε := by
  rw [norm_sub_rev] at c
  exact (norm_sub_le_norm_sub_add_norm_sub x y v).trans
    ((add_le_add a ((norm_sub_le_norm_sub_add_norm_sub _ u _).trans
      (add_le_add b c))).trans_eq (by ring))

variable {α : Type*} [Fintype α] [DecidableEq α]
  {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op α →⋆ₐ[ℂ] Op κ} {g : Op ι →⋆ₐ[ℂ] Op α}

lemma recovered (P : Channel j f) (a : A.IsHermitian) (p : 0 ≤ δ)
    (r : CkgGap.trNorm (ρ.mat - (P.send (ρ.onAlgebra f)).mat) ≤ ε)
    (h : ProductTest (ρ.onAlgebra f) (j.comp g) σ δ (P.pull A)) :
    ProductTest ρ (f.comp (j.comp g)) σ (δ + 2*ε) A := by
  letI := ρ.has_index
  have k := (State.tests_iff _ _).mpr r
  have u := k A
  have v := (k (reset (f.comp (j.comp g)) σ A)).trans
    (mul_le_mul_of_nonneg_left (reset_norm _ _ _) ((CkgGap.trNorm_nonneg _).trans r))
  rw [P.send_mean] at u
  rw [P.send_mean,P.pull_reset] at v
  rw [ProductTest,add_mul,mul_assoc]
  exact pay_three u (le_trans h (mul_le_mul_of_nonneg_left (P.pull_bound a) p)) v

end Remote
end Gibbs
