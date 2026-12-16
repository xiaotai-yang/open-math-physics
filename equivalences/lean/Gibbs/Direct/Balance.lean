import Gibbs.Direct.Charge

/-! # A prepared state orthogonal to the vacuum costs a fixed amount of energy -/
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

lemma price {u v a b ℓ : ℝ} (h : 1-0 ≤ ℓ) (p : ℓ-b*u ≤ 1/2*ℓ)
    (q : u ≤ a*v) (k : 0 ≤ b) : 1/2 ≤ b*a*v := by
  have z := mul_le_mul_of_nonneg_left q k
  rw [←mul_assoc] at z
  linarith

lemma Frame.balance (f : Frame w U₀ (reference H) τ C c)
    {D : H.sites → Op (Block H)} (t : ∀ x : H.sites, Readout w U₀ τ x.val (D x))
    (k : VectorState (Parent.idOp _) (Parent.idOp _) Z ω) (o : wt ω (reference H).mat = 0)
    (p : ∀ x : H.sites, Around w (Λ := H.sites)
      (charged (G := G) H U₀ (D x) x.val s b) x.val M a E)
    (v : Admissible d M a E) (j : 0 ≤ b) :
    1/2 ≤ b*vol d (7*s)*Rows.patch H.energy H.sites Z := by
  let σ := input U₀ f.unit ω τ
  have y := total w (Λ := H.sites) σ
  unfold σ at y
  have y' : 1-0 ≤ losses w (Λ := H.sites) σ :=
    le_trans (congrArg (fun x => 1-x) ((f.input_overlap ω).trans o).symm).le y
  have u := telescope p v σ
  exact price y' (le_trans (f.sum_identity t k s b).symm.le u) (sum_patch H Z s) j

end Direct
end Gibbs
