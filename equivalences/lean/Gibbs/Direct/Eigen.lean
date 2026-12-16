import Gibbs.Direct.Uniform
import Gibbs.Direct.Orthogonality

/-! # From the quadratic estimate to a gap for the exact generator -/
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

lemma eigen_price (H : Sample d) (O : Op H.Space) (z : ℂ) (h : O ≠ 0)
    (m : H.target.mean O = 0) (v : H.sampler O = -z • O) :
    ∃ (Z : Op H.Space) (ω : State (Block H)),
      VectorState (Parent.idOp _) (Parent.idOp _) Z ω ∧ wt ω (reference H).mat = 0 ∧
      Rows.patch H.energy H.sites Z = z.re := by
  obtain ⟨A,n,x,k⟩ := normalize H.energy H.sampler O z h m v
  obtain ⟨ρ,p,q⟩ := centered H.energy A n k
  refine ⟨_,ρ,p,q,?_⟩
  rw [Rows.patch_full,Rows.eigen_energy H.energy (onsite H.sites)
    (onsite_hermitian H.sites) A x,k,one_pow,mul_one]

def rate (d R s : ℕ) (J : ℝ) :=
  (1/2)/(weight d R J (countAt d s)*vol d (7*s))

lemma rate_pos (d R s : ℕ) (J : ℝ) : 0 < rate d R s J :=
  div_pos (by norm_num) (mul_pos (exp_pos _) (vol_pos _ _))

theorem Frame.gap (f : Frame w U₀ (reference H) τ C c)
    (b₀ : Bounds F R J) (u : H ∈ F) (p : DoubleAt F 2 6 s δ)
    (l : 0 < D₀) (m : 0 < e) (loc : ∀ I, Parent.Localized H I D₀ e)
    (q : Ready d R s J δ C c D₀ e) :
    GapAt H.sampler H.target (rate d R s J) := by
  intro O z ho hx hv
  obtain ⟨Z,ρ,k,o,g⟩ := eigen_price H O z ho hx hv
  rw [rate,weight,div_le_iff₀ (mul_pos (exp_pos _) (vol_pos _ _)),mul_comm z.re,←g]
  exact f.estimate b₀ u p l m loc q k o

end Direct
end Gibbs
