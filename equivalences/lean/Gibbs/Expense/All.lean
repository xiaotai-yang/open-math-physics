import Gibbs.Expense.Failure
import Gibbs.Expense.Homogeneity
import Gibbs.Expense.Unit

/-! # Removing both normalization and orthogonality from the comparison -/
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

lemma count_smul (H : Sample d) (D : H.sites → Op (Block H)) (Z : Op H.Space) (a : ℝ) :
    count H D ((a:ℂ) • Z) = a^2 * count H D Z := by
  rw [count,count,Finset.mul_sum]
  have h : Alignment.vec ((a:ℂ) • Z) = (a:ℂ) • Alignment.vec Z := rfl
  refine sum_congr rfl fun x _ => ?_
  rw [h,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

lemma all (f : Direct.Frame w U₀ (reference H) τ C c)
    (t : ∀ x : H.sites, Readout w U₀ τ x.val (D x))
    (p : ∀ x : H.sites, Around w (Λ := H.sites)
      (charged (G := G) H U₀ (D x) x.val s b) x.val M a E)
    (v : Admissible d M a E) (j : 0 ≤ b) (Z : Op H.Space) :
    count H D Z ≤ 2*(b*vol d (7*s))*Rows.patch H.energy H.sites Z := by
  by_cases e : Z = 0
  · rw [e,count,show Alignment.vec (0 : Op H.Space) = 0 from rfl]
    simp only [Matrix.mul_zero,trace_zero,Complex.zero_re,Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg j (vol_pos _ _).le))
      (Rows.patch_nonneg _ _ _)
  obtain ⟨r,k,g⟩ := rescaled e
  have u := normalized f t (renders_state g) p v j
  rw [count_smul,patch_smul,mul_left_comm _ (r^2)] at u
  exact le_of_mul_le_mul_left u (sq_pos_of_pos k)

end Gibbs.Expense
