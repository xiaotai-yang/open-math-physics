import JointAreaLaws.Overlap

/-! Complex powers at the boundary of the strip, derivatives and the
Hilbert-Schmidt contraction obtained by tracing out one of the two sides. -/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

theorem cp_exp {ρ : State ι} (hρ : ρ.Faithful) (z : ℂ) :
    cp ρ z = NormedSpace.exp (z • ρ.eval log) := by
  let u : (Op ι)ˣ := ⟨ρ.U,ρ.Uᴴ,ρ.U_mul_star,ρ.star_mul_U⟩
  rw [State.eval,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  change cp ρ z = NormedSpace.exp ((↑u : Op ι) *
    diagonal (z • fun i => (log (ρ.p i):ℂ)) * (↑u⁻¹ : Op ι))
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
  unfold cp curve
  congr 3
  funext i
  simp [powerEntry,(hρ i).ne',Pi.coe_exp,Complex.exp_eq_exp_ℂ,mul_comm]

theorem cp_deriv {ρ : State ι} (hρ : ρ.Faithful) (z : ℂ) :
    HasDerivAt (cp ρ) (cp ρ z * ρ.eval log) z := by
  simp_rw [show cp ρ = fun t => NormedSpace.exp (t • ρ.eval log) from funext (cp_exp hρ)]
  exact hasDerivAt_exp_smul_const _ _

theorem cp_deriv' {ρ : State ι} (hρ : ρ.Faithful) (z : ℂ) :
    HasDerivAt (cp ρ) (ρ.eval log * cp ρ z) z := by
  simp_rw [show cp ρ = fun t => NormedSpace.exp (t • ρ.eval log) from funext (cp_exp hρ)]
  exact hasDerivAt_exp_smul_const' _ _

theorem cp_half_hs (ρ : State ι) {z : ℂ} (h : z.re = 1/2) : matHsNorm (cp ρ z) = 1 := by
  have e : star z + z = 1 := by
    apply Complex.ext <;> simp [h]; norm_num
  rw [matHsNorm,matHsNormSq,matInner,cp_star,cp_mul,e,cp_one,ρ.trace_mat,Complex.one_re,
    sqrt_one]

def invRoot (ρ : State ι) := cp ρ (-(1/2))

theorem invRoot_star (ρ : State ι) : (invRoot ρ)ᴴ = invRoot ρ := by simp [invRoot,cp_star]

theorem invRoot_cancel {ρ : State ι} (hρ : ρ.Faithful) :
    invRoot ρ * ρ.mat * invRoot ρ = 1 := by
  rw [invRoot,← cp_one ρ,cp_mul,cp_mul,show (-(1/2)+1+ -(1/2):ℂ) = 0 by ring,
    cp_full _ hρ]

theorem hs_weighted {ρ : State α} {τ : State ι} (ht : τ.Faithful) (e : ι × κ ≃ α)
    (hm : restrictTo e ρ.mat = τ.mat) (P : Op ι) :
    matHsNorm (cp ρ (1/2) * includeAt e (invRoot τ * P)) = matHsNorm P := by
  let X := invRoot τ * P
  have hcp : (cp ρ (1/2))ᴴ * cp ρ (1/2) = ρ.mat := by
    rw [cp_star,cp_mul,show star (1/2:ℂ)+1/2 = 1 by norm_num,cp_one]
  have hX : Xᴴ * τ.mat * X = Pᴴ * P := by
    unfold X
    rw [conjTranspose_mul,invRoot_star,Matrix.mul_assoc, ← Matrix.mul_assoc τ.mat,
      ← Matrix.mul_assoc, Matrix.mul_assoc Pᴴ, ← Matrix.mul_assoc (invRoot τ) τ.mat, invRoot_cancel ht, mul_one]
  have e1 : (cp ρ (1/2) * includeAt e X)ᴴ * (cp ρ (1/2) * includeAt e X) =
      includeAt e Xᴴ * ρ.mat * includeAt e X := by
    rw [conjTranspose_mul, ← embed_star, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (cp ρ _), hcp]
  change matHsNorm (cp ρ (1/2)*includeAt e X) = _
  rw [matHsNorm,matHsNorm,matHsNormSq,matHsNormSq,matInner,matInner,e1,
    trace_mul_comm (includeAt e Xᴴ * _),← Matrix.mul_assoc,← map_mul,trace_mul_comm,
    ← restrict_pair,hm,← Matrix.mul_assoc,trace_mul_cycle,hX]

theorem hs_partial {ρ : State α} {τ : State ι} (ht : τ.Faithful) (e : ι × κ ≃ α)
    (hm : restrictTo e ρ.mat = τ.mat) (L : Op α) (hl : ‖L‖ ≤ 1) (t : ℝ) :
    matHsNorm (invRoot τ * restrictTo e (cp ρ (1-t*Complex.I) * L)) ≤ 1 := by
  let P := invRoot τ * restrictTo e (cp ρ (1-t*Complex.I) * L)
  let X := cp ρ (1/2) * includeAt e (invRoot τ * P)
  let Y := cp ρ (1/2-t*Complex.I) * L
  have hy : matHsNorm Y ≤ 1 := by
    refine (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans ?_
    rw [cp_half_hs _ (by simp),one_mul]; exact hl
  have hx : matHsNorm X = matHsNorm P := hs_weighted ht e hm P
  have he : trace (Xᴴ * Y) = trace (Pᴴ * P) := by
    have hcp : (cp ρ (1/2))ᴴ * cp ρ (1/2-t*Complex.I) = cp ρ (1-t*Complex.I) := by
      rw [cp_star,cp_mul]
      simp only [star_div₀,star_one,star_ofNat]
      congr 1;ring
    unfold X Y
    rw [conjTranspose_mul,← embed_star,conjTranspose_mul,invRoot_star,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ _ (cp ρ _),hcp,Matrix.mul_assoc,trace_mul_comm,
      ← restrict_pair,trace_mul_comm,Matrix.mul_assoc]
  have h := norm_trace_mul_le_hsNorm Xᴴ Y
  rw [he,matHsNorm_conjTranspose,hx] at h
  have h1 : matHsNorm P ^2 ≤ matHsNorm P * 1 :=
    (matHsNorm_sq P).trans_le ((Complex.re_le_norm _).trans
      (h.trans (mul_le_mul_of_nonneg_left hy (matHsNorm_nonneg _))))
  change matHsNorm P ≤ 1
  nlinarith

theorem hs_partial_right {ρ : State α} {τ : State ι} (ht : τ.Faithful) (e : ι × κ ≃ α)
    (hm : restrictTo e ρ.mat = τ.mat) (L : Op α) (hl : ‖L‖ ≤ 1) (t : ℝ) :
    matHsNorm (restrictTo e (L * cp ρ (1-t*Complex.I)) * invRoot τ) ≤ 1 := by
  rw [← matHsNorm_conjTranspose,conjTranspose_mul,invRoot_star,← restrict_star,
    conjTranspose_mul,cp_star]
  have h := hs_partial ht e hm Lᴴ (by rwa [l2_opNorm_conjTranspose]) (-t)
  simpa [Complex.star_def] using h

end JointAreaLaws
