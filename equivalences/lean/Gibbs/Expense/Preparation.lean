import Gibbs.Expense.Comparison

/-! # One preparation and a single set of local tests for all amplitudes -/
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

open Refinement

structure Controls (H : Sample d) (D : H.sites → Op (Block H)) (b C c : ℝ) : Prop where
  prepared : ∃ (U : Op (Block H × (gear d).layout.V H.sites))
      (T : State ((gear d).layout.V H.sites)),
    Direct.Frame (origin d) U (reference H) T C c ∧
    ∀ x : H.sites, Readout (origin d) U T x.val (D x)
  bound : ∀ Z : Op H.Space, count H D Z ≤ b * Rows.patch H.energy H.sites Z

lemma Controls.psd (h : Controls H D b C c) (x : H.sites) :
    (D x).PosSemidef ∧ ‖D x‖ ≤ 1 := by
  obtain ⟨U,T,f,k⟩ := h.prepared
  exact f.read (k x)

theorem fixed (b₀ : Bounds F R J) (p : DoubleAt F 2 6 s δ)
    (l : 0 < D₀) (m : 0 < e) (loc : ∀ H ∈ F, ∀ I, Parent.Localized H I D₀ e)
    (k : 0 < C) (prep : ∀ H ∈ F, Prepares H C c)
    (q : Ready d R s J δ C c D₀ e) (H : Sample d) (u : H ∈ F) :
    ∃ D : H.sites → Op (Block H), Controls H D (factor d R s J) C c := by
  obtain ⟨U,t,y⟩ := prep H u
  obtain ⟨τ,a,o⟩ := t.prepares
  have f : Direct.Frame (origin d) U (reference H) τ C c :=
    ⟨t.unit,o,a,y,k⟩
  obtain ⟨W,j,g⟩ := compare f b₀ u p l m (loc H u) q
  exact ⟨W,⟨⟨U,τ,f,j⟩,g⟩⟩

end Gibbs.Expense
