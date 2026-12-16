import Gibbs.Direct.Balance

/-! # Scalar conditions for a successful test radius -/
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

def budget (d s : ℕ) (δ C c : ℝ) :=
  exp (-((countAt d s):ℝ))+δ+2*profile d C c s

def Ready (d R s : ℕ) (J δ C c D₀ e : ℝ) :=
  Rows.minimum d R J 1 ≤ s ∧ ∃ (M : ℕ) (E : ℕ → ℝ),
    Smooth d s (weight d R J (countAt d s)) C c D₀ e M E ∧
    Admissible d M (budget d s δ C c) E

lemma Frame.compare (f : Frame w U₀ (reference H) τ C c)
    (t : Readout w U₀ τ z L) (j : z ∈ H.sites)
    (b₀ : Bounds F R J) (u : H ∈ F) (p : DoubleAt F 2 6 s δ)
    (h : Rows.minimum d R J 1 ≤ s) :
    Cap (penalty H (boxAt H.sites z s) L (weight d R J (countAt d s))) (budget d s δ C c) := by
  have g := (p H u _ hood_sub (each_nonempty j s) (each_small _ _ _) (6*s) le_rfl le_rfl).1
  exact quadratic g (profile_pos _ f.coeff _ _).le (f.test t j s) (b₀.range H u)
    (b₀.incident H u) b₀.nonneg (box_card _ _ _) (h.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))

end Direct
end Gibbs
