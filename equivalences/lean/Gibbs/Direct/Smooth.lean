import Gibbs.Direct.Data

/-! # Turning the scalar bound into a localization estimate at every scale -/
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

def Smooth (d s : ℕ) (b C c D₀ e : ℝ) (M : ℕ) (E : ℕ → ℝ) :=
  21*s ≤ M ∧ ∀ r ≥ M, tail d C c (b*(countAt d s*D₀)) e (r/3) ≤ E r

lemma Frame.test (f : Frame w U₀ (reference H) τ C c)
    (t : Readout w U₀ τ z L) (j : z ∈ H.sites) (s : ℕ) :
    Test H (hood_sub : each H.sites s z ⊆ H.sites) L (profile d C c s) :=
  ⟨(f.read t).1.isHermitian,(f.read t).2,f.read_zero t,f.near t j s⟩

lemma Frame.around (f : Frame w U₀ (reference H) τ C c)
    (t : Readout w U₀ τ z L) (j : z ∈ H.sites)
    (p : Parent.Localized H (boxAt H.sites z s) D₀ e)
    (l : 0 < D₀) (m : 0 < e) (k : 0 ≤ b)
    (g : Cap (penalty H (boxAt H.sites z s) L b) a)
    (h : Smooth d s b C c D₀ e M E) :
    Around w (Λ := H.sites) (lift U₀ (penalty H (boxAt H.sites z s) L b)) z M a E := by
  have y := f.test t j s
  have q := penalty_herm y.1 (boxAt H.sites z s) b
  refine ⟨lift_herm _ q,lift_zero f.unit f.out (penalty_zero y (f.read t).1 _ _),
    g.lift f.unit q,fun r u => ?_⟩
  have i := h.1
  obtain ⟨W,v,w₁,w₂⟩ := local_box (r := r/3) p l m (by omega)
  obtain ⟨B,o,b₁⟩ := f.tail_bound t j k w₁ w₂ v (s := r) (by omega)
  exact ⟨B,o,b₁.trans (h.2 r u)⟩

end Direct
end Gibbs
