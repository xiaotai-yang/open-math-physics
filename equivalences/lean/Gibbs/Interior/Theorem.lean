import Gibbs.Interior.Stability
import Gibbs.Interior.Envelope

/-! # Uniform indistinguishability for arbitrary doubled states of small local energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}
variable {H : Sample d} {F : Family d} {G : Layout d} {J C D₀ c₀ : ℝ}
  {w : Vacuum ((Layout.data d).pair G)} {U₀ : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {L : Op (Block H)}
  {K : Energy (Bits Λ)} {ξ : State (Patch.Rep Λ)}

open Filter

/-- One fixed positive energy threshold works simultaneously for all aspect ratios.
The minimum width of the collar can depend on the aspect ratio. -/
def Isolation (F : Family d) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℕ, ∀ᶠ m : ℕ in atTop, ∀ H ∈ F, Protected H α m δ

theorem _root_.Gibbs.Qualitative.interior (q : Qualitative F) (h : Regular F) :
    Isolation F := by
  obtain ⟨R,J,b₀⟩ := h
  have g : Regular F := ⟨R,J,b₀⟩
  obtain ⟨A,a,p,v,t⟩ := double_profile b₀ (q.stretched g)
  obtain ⟨C,c,u,w,k⟩ := q.exact_preparation g
  obtain ⟨D₀,e,y,j,l⟩ := Parent.localization d R b₀.nonneg
  obtain ⟨s,o,h₀,M,c₀,r₀,r₁,r₂⟩ := (t.and (explicit d R b₀.nonneg p v u w y j)).exists
  let b := Direct.weight d R J (countAt d s)
  have pos : 0 < b := exp_pos _
  have m₀ := mul_pos zero_lt_two (mul_pos pos (vol_pos d (7*s)))
  refine ⟨1/(8192*margin d s b), one_div_pos.mpr (mul_pos (by norm_num) m₀),?_⟩
  intro α
  filter_upwards [collar d α r₀,tested d α u w,eventually_ge_atTop M,
    eventually_ge_atTop (7*s),eventually_ge_atTop 1] with m v₁ v₂ v₃ v₄ v₅ H i
  obtain ⟨W,t,y₁⟩ := k H i
  obtain ⟨τ,c₁,c₂⟩ := t.prepares
  have f : Frame (Refinement.origin d) W (reference H) τ C c :=
    ⟨t.unit,c₂,c₁,y₁,u⟩
  refine protects f ?_ r₂ pos (by omega) (by omega) v₅ v₁ v₂
  intro z a₁ L a₂
  exact f.around a₂ a₁ (l H (b₀.range H i) (b₀.incident H i) _) y j pos.le
    (f.compare a₂ a₁ b₀ i o h₀) r₁

end Gibbs.Interior
