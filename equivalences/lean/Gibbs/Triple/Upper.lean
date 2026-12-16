import Gibbs.Triple.Prepared

/-! # A low open energy bounds the vacuum failure on the original data -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}
variable {W₀ U₀ X₀ : Op (D.V Λ × G.V Λ)} {A₀ B₀ : Op (D.V Λ)}
  {η : State (G.V Λ)} {ω : State (D.V Λ)}

lemma clip_norm (p : Projection P) (A : Op μ) : ‖P*A*P‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p.bound).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) p.bound)))

lemma comparison (p : Projection P) (h : A.PosSemidef)
    (e : Direct.Cap (A-(b:ℂ) • B) a) (i : 0 ≤ a) (j : 0 ≤ b)
    (t : ‖P*B*P‖ ≤ c) : ‖P*A*P‖ ≤ a+b*c := by
  have q := h.conjTranspose_mul_mul_same P
  rw [p.herm.eq] at q
  have y := (norm_nonneg _).trans t
  apply norm_of_hermitian_tests q.isHermitian (by positivity)
  intro ρ
  have z := Complex.nonneg_iff.mp (ρ.mean_nonneg q)
  have z' : ((ρ.mean (P*A*P)).re:ℂ) = ρ.mean (P*A*P) := Complex.ext rfl z.2
  rw [←z',Complex.norm_of_nonneg z.1]
  have r := e.corner p ρ
  have l := mul_le_of_le_one_right i ((Complex.re_le_norm (ρ.mean P)).trans
    ((ρ.mean_bound _).trans p.bound))
  have k := mul_le_mul_of_nonneg_left ((Complex.re_le_norm (ρ.mean (P*B*P))).trans
    ((ρ.mean_bound _).trans t)) j
  rw [wt,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    State.mean_diff,State.mean_smul,Complex.sub_re,Rows.real_part,wt] at r
  linarith

lemma compare_open (e : Op ι →⋆ₐ[ℂ] Op μ) {H L : Op ι} (k : Projection L)
    (p : ‖L*H*L‖ ≤ γ) (u : ‖e H - B‖ ≤ ε) :
    ‖e L * B * e L‖ ≤ γ+ε := by
  apply (norm_le_norm_sub_add _ (e L * e H * e L)).trans
  rw [←Matrix.sub_mul,←Matrix.mul_sub,add_comm]
  refine add_le_add ?_ ((clip_norm (k.embed e) _).trans ((norm_sub_rev _ _).le.trans u))
  rw [←map_mul,←map_mul]
  exact (embed_norm _ _).trans p

end Gibbs.Triple
