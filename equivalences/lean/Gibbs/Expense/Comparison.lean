import Gibbs.Expense.All

/-! # A volume-independent comparison for all amplitudes -/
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

def factor (d R s : ℕ) (J : ℝ) := 2 * (Direct.weight d R J (countAt d s) * vol d (7*s))

lemma factor_pos (d R s : ℕ) (J : ℝ) : 0 < factor d R s J :=
  mul_pos (by norm_num) (mul_pos (exp_pos _) (vol_pos _ _))

theorem compare (f : Direct.Frame w U₀ (reference H) τ C c)
    (b₀ : Bounds F R J) (u : H ∈ F) (p : DoubleAt F 2 6 s δ)
    (l : 0 < D₀) (m : 0 < e) (loc : ∀ I, Parent.Localized H I D₀ e)
    (q : Ready d R s J δ C c D₀ e) :
    ∃ D : H.sites → Op (Block H), (∀ x : H.sites, Readout w U₀ τ x.val (D x)) ∧
      ∀ Z : Op H.Space, count H D Z ≤ factor d R s J * Rows.patch H.energy H.sites Z := by
  obtain ⟨h,M,E,a,g⟩ := q
  have test (x : H.sites) : ∃ L : Op (Block H), Readout w U₀ τ x.val L :=
    Patch.take_slice τ (Rotation.act U₀ (miss w H.sites {x.val}))
  choose W t using test
  have j : 0 ≤ Direct.weight d R J (countAt d s) := (exp_pos _).le
  refine ⟨W,t,all f t (M := M) (s := s) ?_ g j⟩
  intro x
  exact f.around (t x) x.property (loc _) l m j (f.compare (t x) x.property b₀ u p h) a

end Gibbs.Expense
