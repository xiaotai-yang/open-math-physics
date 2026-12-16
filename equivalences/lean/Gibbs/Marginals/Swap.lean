import Gibbs.Marginals.Accuracy

/-! # Exchange with a simultaneous small error criterion for all local tests -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
open Feedback
variable {l : List (Region d)} {b₀ b₁ : Region d → ℝ}

/-- The number of pieces and the dimensions do not enter the accuracy choice. -/
theorem swap (z : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℕ} {Λ : Region d} {ρ σ : State (Bits Λ)}
      {b₀ b₁ : Region d → ℝ} {l : List (Region d)},
      ρ.Faithful → σ.Faithful → Plan ρ σ b₀ l → Plan σ σ b₁ l →
      ∃ T S, Link ρ.mat σ.mat T S ∧
        ∀ U ∈ l, b₀ U ≤ ε^2 → b₁ U ≤ ε^2 →
        ∀ I F : Region d, I ⊆ F → F ⊆ U →
        missed ρ I F Λ ≤ ε^3 → missed σ I F Λ ≤ ε^3 →
        ∀ G : Op (Bits Λ), Supported I G → G.IsHermitian → ‖G‖ ≤ 1 →
          Accurate ρ.mat σ.mat T S G 1 (δ^2) := by
  obtain ⟨k,ε,r,e,h,u⟩ := accuracy z
  refine ⟨ε,e,?_⟩
  intro d Λ ρ σ b₀ b₁ l p q v w
  obtain ⟨T,S,t,f⟩ := Pieces.swap v w r p q
  refine ⟨T,S,t,?_⟩
  intro U a c g I F i j y b G x m n
  have s := j.trans ((subset_cover a).trans v.subset)
  obtain ⟨A,d⟩ := Central.support x (i.trans s)
  have o : (localOp (i.trans s) A).IsHermitian := by rwa [d]
  have l₁ := embed_hermitian (localOp i) (hermitian_of _ o)
  have l₂ := (embed_norm (localOp i) A).trans ((norm_of _ o).trans (d ▸ n))
  have C := f U a F j s _ l₁ l₂
  rw [localOp_trans,d] at C
  have p₁ := threshold p i s (Supported.of_local i A) l₁ l₂ e h y
  have p₂ := threshold q i s (Supported.of_local i A) l₁ l₂ e h b
  have t' := u _ _ _ _ c g p₁ p₂
  have r' : 0 < (k:ℝ) := by exact_mod_cast r
  rw [Accurate,one_mul,one_mul]
  exact ⟨le_of_mul_le_mul_left (C.1.trans t') r',le_of_mul_le_mul_left (C.2.trans t') r'⟩

end Gibbs.Marginals
