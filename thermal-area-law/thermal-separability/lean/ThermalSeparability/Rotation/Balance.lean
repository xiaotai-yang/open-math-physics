import ThermalSeparability.Typical.LocalImage
import ThermalSeparability.Analysis.Hilbert

/-! Nested relative modular rotations. A weighted amplitude on the
right edge has the same norm at every prefix containing its support.
This removes the intermediate Schatten exponents from the induction. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

def α (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) := liftPower (P.add A) ρ z

def β (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) := liftPower (P.skip A) ρ z

def balance (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) (X : Op (A × B)) :=
  β ρ P z * X * α ρ P (-z)

omit [Nonempty A] in
theorem state_norm (ρ : State A) (X : Op A) :
    matHsNorm (X * ρ.eval sqrt)^2 = (ρ.mean (Xᴴ*X)).re := by
  rw [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,root_star,←Matrix.mul_assoc,
    Matrix.mul_assoc _ Xᴴ X,trace_mul_cycle,root_sq]
  rfl

omit [Nonempty A] in
theorem half_cancel {D : Powers.Site A} {σ : State A} (h : σ.Faithful)
    (hz : z.re = 1/2) (M : Op D.L) :
    σ.mean ((liftPower D σ (-z))ᴴ * D.inc M * liftPower D σ (-z)) = trace M := by
  have he : -z + 1 + star (-z) = 0 := by apply Complex.ext <;> simp [hz];ring
  rw [liftPower,←embed_star,←map_mul,←map_mul,D.mean,State.mean,←cp_one (D.red σ),
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,cp_star,
    cp_mul,cp_mul,he,cp_full _ (D.faithful h),one_mul]

theorem β_one (ρ : State (A × B)) (P : Powers.Site B) :
    β ρ P 1 = (P.add A).inc (sndOp A P.L (P.red (right ρ)).mat) := by
  rw [β,liftPower,cp_one,P.skip_red,P.skip_inc,P.add_snd]

theorem beta_pair (hz : z.re = 1/2) (ρ : State (A × B)) (P : Powers.Site B) :
    (β ρ P z)ᴴ * β ρ P z = β ρ P 1 := by
  rw [β,lp_star,lp_mul,show star z + z = 1 by apply Complex.ext <;> simp [hz];norm_num]; rfl

theorem beta_norm (h : ρ.Faithful) (hz : z.re = 1/2)
    (m : (P.add A).Contains X) :
    matHsNorm (balance ρ P z X * ρ.eval sqrt)^2 =
      ((right ρ).mean (matPtrace1 (X*Xᴴ))).re := by
  obtain ⟨M,rfl⟩ := m
  change Op (A × P.L) at M
  let N := sndOp A P.L (P.red (right ρ)).mat
  have e : (balance ρ P z ((P.add A).inc M))ᴴ * balance ρ P z ((P.add A).inc M) =
      (α ρ P (-z))ᴴ * (P.add A).inc (Mᴴ*N*M) * α ρ P (-z) := by
    erw [balance,conjTranspose_mul,conjTranspose_mul,map_mul,map_mul,embed_star]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (β _ _ _)ᴴ (β _ _ _),beta_pair hz,β_one]
  rw [state_norm,e,α,half_cancel h hz,←embed_star,←map_mul]
  erw [Typical.ptr_local,P.mean,State.mean]
  unfold N
  erw [snd_eq,trace_mul_cycle,trace_mul_comm (P.red (right ρ)).mat]
  exact congrArg Complex.re (trace_mul_matKron_right _ _)

theorem switch (h : ρ.Faithful) (hz : z.re = 1/2)
    (m : (P.add A).Contains X) (k : P.Before Q) :
    matHsNorm (balance ρ Q z X * ρ.eval sqrt) =
    matHsNorm (balance ρ P z X * ρ.eval sqrt) := by
  have e := (beta_norm h hz (m.mono k.add)).trans (beta_norm h hz m).symm
  exact (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp e

end ThermalSeparability.Rotation
