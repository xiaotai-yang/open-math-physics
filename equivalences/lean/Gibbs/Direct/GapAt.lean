import Gibbs.Direct.Eigen

/-! # A single successful radius gives a family gap -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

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

theorem fixed_radius (b₀ : Bounds F R J) (p : DoubleAt F 2 6 s δ)
    (l : 0 < D₀) (m : 0 < e) (loc : ∀ H ∈ F, ∀ I, Parent.Localized H I D₀ e)
    (k : 0 < C) (prep : ∀ H ∈ F, Refinement.Prepares H C c)
    (q : Ready d R s J δ C c D₀ e) : Gap F := by
  refine ⟨rate d R s J,rate_pos _ _ _ _,fun H u => ?_⟩
  obtain ⟨U,t,y⟩ := prep H u
  obtain ⟨τ,a,o⟩ := t.prepares
  have f : Frame (Refinement.origin d) U (reference H) τ C c :=
    ⟨t.unit,o,a,y,k⟩
  exact f.gap b₀ u p l m (loc H u) q

end Direct
end Gibbs
