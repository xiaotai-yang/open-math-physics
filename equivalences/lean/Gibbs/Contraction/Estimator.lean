import Gibbs.Contraction.Layer

/-! # The same shell estimator works for all tests, including joint tests -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {α : Type*} [Fintype α] [DecidableEq α]
    {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
    {e : Op α →⋆ₐ[ℂ] Op μ} {ρ : State μ} {F : Op α} {Z : Op μ} {ε : ℝ}

def Estimates (ρ : State μ) (Z : Op μ) (j : Op ι →⋆ₐ[ℂ] Op κ)
    (f : Op κ →⋆ₐ[ℂ] Op μ) (e : Op α →⋆ₐ[ℂ] Op μ) (F : Op α) (ε : ℝ) : Prop :=
  ∀ B, Remote j f B → B.IsHermitian → ‖B‖ ≤ 1 →
    |(ρ.mean ((Z-e F) * B)).re| ≤ 4 * Real.sqrt ε

lemma Layer.estimate (q : Layer j f e) (P : Channel j f)
    (r : CkgGap.trNorm (ρ.mat-(P.send (ρ.onAlgebra f)).mat) ≤ ε)
    (p : Signal e Z) (h : ∃ U, Z = f (j U))
    (d : Equation ρ Z e F) (u : F.IsHermitian) (m : ‖F‖ ≤ 1) :
    Estimates ρ Z j f e F ε := by
  intro B a b v
  have n := (embed_norm e F).trans m
  have w := (norm_sub_le Z (e F)).trans (by linarith [p.bound] : ‖Z‖+‖e F‖ ≤ 2)
  apply variation (p.herm.sub (embed_hermitian e u)) b w v
  intro t ht
  have l : Remote j f (e F + (t:ℂ) • B) :=
    fun A => (q.distant F A).add_left ((a A).smul_left _)
  have g : ((t:ℂ) • B).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,b.eq,Complex.star_def,Complex.conj_ofReal]
  have k : ‖e F + (t:ℂ) • B‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    linarith [mul_le_one₀ ht (norm_nonneg B) v]
  rw [sub_sub]
  exact q.loss_comparison P r p h d u l ((embed_hermitian _ u).add g) k

theorem Layer.estimator (q : Layer j f e) (P : Channel j f)
    (r : CkgGap.trNorm (ρ.mat-(P.send (ρ.onAlgebra f)).mat) ≤ ε)
    (s : ρ.Faithful) (z : Z.IsHermitian) (n : ‖Z‖ ≤ 1)
    (h : ∃ U, Z = f (j U)) :
    ∃ F, F.IsHermitian ∧ ‖F‖ ≤ 1 ∧ Equation ρ Z e F ∧ Estimates ρ Z j f e F ε := by
  have p : Signal e Z := by
    obtain ⟨U,rfl⟩ := h
    exact ⟨z,n,fun A => (q.distant A U).symm⟩
  obtain ⟨F,u,d⟩ := solve s p
  have m := d.bound p s u
  exact ⟨F,u,m,d,q.estimate P r p h d u m⟩

theorem Estimates.interior (x : Estimates ρ Z j f e F ε)
    (z : Z.IsHermitian) (u : F.IsHermitian) (h : ∃ U, Z = f (j U))
    {B : Op μ} (a : Remote j f B) (b : B.IsHermitian) (v : ‖B‖ ≤ 1)
    (k : ∀ A, Commute B (e A)) :
    ‖ρ.mean (Z * B) - ρ.mean (B * e F)‖ ≤ 4 * Real.sqrt ε := by
  have c : Commute Z B := by
    obtain ⟨U,rfl⟩ := h
    exact (a U).symm
  rw [(k F).eq,← State.mean_diff,← Matrix.sub_mul,
    commute_real ρ (z.sub (embed_hermitian e u)) b (c.sub_left (k F).symm)]
  exact x B a b v

end Contraction
end Gibbs
