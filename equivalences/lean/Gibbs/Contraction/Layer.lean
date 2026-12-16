import Gibbs.Contraction.Variation

/-!
# Learning a binary flag from the separating layer

The recovery keeps a large outer algebra j. The shell algebra e is its
commutant inside the input f. Therefore every pullback of a test commuting
with the kept algebra is a shell test.
-/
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

def Remote (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ) (B : Op μ) :=
  ∀ A, Commute B (f (j A))

structure Layer (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ)
    (e : Op α →⋆ₐ[ℂ] Op μ) : Prop where
  distant : ∀ Y, Remote j f (e Y)
  full : ∀ B : Op κ, (∀ A, Commute B (j A)) → ∃ Y, f B = e Y

lemma Layer.test (q : Layer j f e) (P : Channel j f) {B : Op μ}
    (a : Remote j f B) (b : B.IsHermitian) :
    ∃ Y : Op α, Y.IsHermitian ∧ f (P.pull B) = e Y := by
  obtain ⟨X,x⟩ := q.full (P.pull B) (fun _ => P.pull_commutes (a _))
  let Y := (2:ℂ)⁻¹ • (X+Xᴴ)
  have k : Y.IsHermitian := by simp [Y,Matrix.IsHermitian,add_comm]
  refine ⟨Y,k,?_⟩
  rw [show Y = (2:ℂ)⁻¹ • _ from rfl,map_smul,map_add,embed_star,← x,
    (embed_hermitian f (P.pull_hermitian b)).eq,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

lemma Layer.loss_comparison (q : Layer j f e) (P : Channel j f)
    (r : CkgGap.trNorm (ρ.mat-(P.send (ρ.onAlgebra f)).mat) ≤ ε)
    (p : Signal e Z) (h : ∃ U, Z = f (j U))
    (d : Equation ρ Z e F) (u : F.IsHermitian)
    {B : Op μ} (a : Remote j f B) (b : B.IsHermitian) (v : ‖B‖ ≤ 2) :
    loss ρ (Z-e F) ≤ loss ρ (Z-B) + 9*ε := by
  obtain ⟨Y,y,t⟩ := q.test P a b
  have z : f (P.pull Z) = Z := by
    obtain ⟨U,rfl⟩ := h
    rw [Channel.pull_kept]
  have n := (norm_sub_le Z B).trans (by linarith [p.bound] : ‖Z‖+‖B‖ ≤ 3)
  have w := (pulling P ρ (p.herm.sub b)).trans (nearby r n)
  rw [P.pull_sub,map_sub,z,t] at w
  exact (d.minimizes p u y).trans w

end Contraction
end Gibbs
