import Gibbs.Direct.Vacuum

/-! # An upper bound localized to a vacuum failure without loss of sign -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}

lemma remove_pass (h : A.IsHermitian) (p : Projection P)
    (b : ‖A*P‖ ≤ 2*δ) : ‖A-(1-P)*A*(1-P)‖ ≤ 4*δ := by
  have e : ‖P*A‖ ≤ 2*δ := by
    rw [←l2_opNorm_conjTranspose,conjTranspose_mul,h.eq,p.herm.eq]
    exact b
  rw [show A-(1-P)*A*(1-P) = P*A+(1-P)*(A*P) by noncomm_ring]
  apply (norm_add_le _ _).trans
  have k := (norm_mul_le (1-P) (A*P)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) p.other.bound).trans b)
  linarith

def cut (v : Vacuum D) {Λ : Region d} (Z : Op (D.V Λ)) (I : Region d) :=
  miss v Λ I * Z * miss v Λ I

lemma cut_hermitian (v : Vacuum D) (h : Z.IsHermitian) (I : Region d) :
    (cut v Z I).IsHermitian := by
  rw [Matrix.IsHermitian,cut,conjTranspose_mul,conjTranspose_mul,(miss_proj v Λ I).herm.eq,
    h.eq,Matrix.mul_assoc]

lemma cut_bound (h : Z.IsHermitian) (z : Z * (v.state Λ).mat = 0)
    (u : Local D i W) (e : ‖W-Z‖ ≤ δ) :
    ‖Z - cut v Z I‖ ≤ 4*δ :=
  remove_pass h (pass_proj _ _ _) (near_vanish z (pass_proj _ _ _)
    (local_pure v (u.adjoint.mul u)) e)

lemma cut_full (h : Z.IsHermitian) (z : Z * (v.state Λ).mat = 0) :
    cut v Z Λ = Z := by
  have t := congrArg Matrix.conjTranspose z
  rw [conjTranspose_mul,(v.state Λ).psd.isHermitian.eq,h.eq,conjTranspose_zero] at t
  rw [cut,miss,pass_whole,Matrix.sub_mul,one_mul,t,sub_zero,Matrix.mul_sub,mul_one,z,sub_zero]

lemma cut_inside (v : Vacuum D) (Z : Op (D.V Λ)) (j : I ⊆ T) :
    miss v Λ T * cut v Z I * miss v Λ T = cut v Z I := by
  rw [cut,←Matrix.mul_assoc,←Matrix.mul_assoc,(miss_commute _ _ T I).eq,miss_mul _ _ j,
    Matrix.mul_assoc _ (miss v Λ I),miss_mul _ _ j]

lemma cut_step (v : Vacuum D) (h : Z.IsHermitian) (ω : State (D.V Λ)) (j : I ⊆ T) :
    wt ω (cut v Z T-cut v Z I) ≤ ‖cut v Z T-cut v Z I‖ * wt ω (miss v Λ T) := by
  have k := (cap_norm ((cut_hermitian v h T).sub (cut_hermitian v h I))).corner
    (miss_proj v Λ T) ω
  rw [Matrix.mul_sub,Matrix.sub_mul,cut_inside v Z (Subset.refl T),cut_inside v Z j] at k
  exact k

end Direct
end Gibbs
