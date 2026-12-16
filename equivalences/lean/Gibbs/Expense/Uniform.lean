import Gibbs.Expense.Memory

/-! # Uniform controls on a family with qualitative boundary insensitivity -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Expense
open Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}
variable {η : ℝ} {L : Op (Block H)}
variable {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
  {U₀ : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)}
  {M : ℕ} {z : Site d} {C D₀ e : ℝ} {E : ℕ → ℝ}
variable {D : H.sites → Op (Block H)}

theorem uniform (q : Qualitative F) (h : Regular F) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ H ∈ F,
      ∃ D : H.sites → Op (Block H), Controls H D b C c := by
  obtain ⟨R,J,j⟩ := h
  have r : Regular F := ⟨R,J,j⟩
  obtain ⟨A,a,y,z,m⟩ := double_profile j (q.stretched r)
  obtain ⟨C,c,p,u,t⟩ := q.exact_preparation r
  obtain ⟨D,e,v,w,k⟩ := Parent.localization d R j.nonneg
  obtain ⟨s,x,g⟩ := (m.and (available d R j.nonneg y z p u v w)).exists
  exact ⟨_,C,c,factor_pos d R s J,p,u,
    fixed j x v w (fun H i => k H (j.range H i) (j.incident H i)) p t g⟩

end Gibbs.Expense
