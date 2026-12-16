import Gibbs.Direct.Scale

/-! # Energy estimate for every vector orthogonal to the doubled Gibbs state -/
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

theorem Frame.estimate (f : Frame w U₀ (reference H) τ C c)
    (b₀ : Bounds F R J) (u : H ∈ F) (p : DoubleAt F 2 6 s δ)
    (l : 0 < D₀) (m : 0 < e) (loc : ∀ I, Parent.Localized H I D₀ e)
    (q : Ready d R s J δ C c D₀ e)
    (k : VectorState (Parent.idOp _) (Parent.idOp _) Z ω) (o : wt ω (reference H).mat = 0) :
    1/2 ≤ weight d R J (countAt d s)*vol d (7*s)*Rows.patch H.energy H.sites Z := by
  obtain ⟨h,M,E,a,g⟩ := q
  have test (x : H.sites) : ∃ L : Op (Block H), Readout w U₀ τ x.val L :=
    Patch.take_slice τ (act U₀ (miss w H.sites {x.val}))
  choose D t using test
  have j : 0 ≤ weight d R J (countAt d s) := (exp_pos _).le
  refine f.balance t k o (M := M) ?_ g j
  intro x
  exact f.around (t x) x.property (loc _) l m j (f.compare (t x) x.property b₀ u p h) a

end Direct
end Gibbs
