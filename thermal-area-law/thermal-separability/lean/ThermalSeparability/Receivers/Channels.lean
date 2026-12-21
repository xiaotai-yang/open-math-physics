import ThermalSeparability.Receivers.Average

/-! Reference channels in Stinespring form. Applying an isometry
and then discarding a factor is sufficient for every channel. -/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W E X Y : Type} [Fintype R] [Fintype W] [Fintype E] [Fintype X] [Fintype Y]
  [DecidableEq R] [DecidableEq W] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  {n d : ℕ} {q h : ℝ}

variable {D : Matrix (X × E) R ℂ} {M : Op (X × Y)}

omit [Fintype R] [DecidableEq E] [DecidableEq X] in
theorem dilation (hD : Dᴴ*D = 1) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (D ⊗ₖ (1:Op Y))ᴴ * (D ⊗ₖ (1:Op Y)) = 1 :=
  two_iso hD (by rw [conjTranspose_one,one_mul])

def applyChannel (hD : Dᴴ*D = 1) (ρ : State (R × Y)) :=
  partL (via ρ (dilation hD Y)) (Equiv.refl (X × E))

def adjoint (D : Matrix (X × E) R ℂ) (M : Op (X × Y)) :=
  onReference D (upload Y (Equiv.refl (X × E)) M)

theorem adjoint_mean (hD : Dᴴ * D = 1) (ρ : State (R × Y)) (M : Op (X × Y)) :
    ρ.mean (adjoint D M) = (applyChannel hD ρ).mean M := by
  unfold applyChannel
  rw [State.mean,State.mean,partL_mat,readL_pairing,via_mat,adjoint,onReference]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (D ⊗ₖ _)]
  simp only [Matrix.mul_assoc]

theorem adjoint_admissible (hD : Dᴴ*D = 1) (h : Admissible M) :
    Admissible (adjoint D M) := by
  let F := upload Y (Equiv.refl (X × E)) M
  let W := D ⊗ₖ (1 : Op Y)
  have he : ‖W‖ ≤ 1 := rect_norm (unit_diagonal (dilation hD Y).le)
  have bound (N : Op ((X × E) × Y)) (hn : ‖N‖ ≤ 1) : ‖onReference D N‖ ≤ 1 :=
    (l2_opNorm_mul _ _).trans (mul_le_one₀ ((l2_opNorm_mul _ _).trans
      (mul_le_one₀ (by rw [l2_opNorm_conjTranspose];exact he) (norm_nonneg _) hn))
        (norm_nonneg _) he)
  have a : Admissible F := upload_admissible _ h
  change Admissible (onReference D F)
  refine ⟨?_,bound F a.2.1,?_⟩
  · rw [IsHermitian,onReference,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      a.1.eq,Matrix.mul_assoc]
  rw [←op_transpose,←pt_eq,ref_pt]
  exact bound _ (pt_preserves a).2.1

theorem adjoint_product (hD : Dᴴ*D = 1) (p : productBound M h) :
    productBound (adjoint D M) h := by
  intro α β
  have k : (via (α.prod β) (dilation hD Y)).mat = ((via α hD).prod β).mat := by
    rw [via_mat,State.prod_mat,State.prod_mat,via_mat,conjTranspose_kronecker,conjTranspose_one,
      ←mul_kronecker_mul,←mul_kronecker_mul,one_mul,mul_one]
  rw [adjoint_mean hD,State.mean,applyChannel,partL_mat,k,upload_product]
  exact p _ _

theorem indexed_channels (ρ : State (R × (Fin (n+1) → Y)))
    {V : Fin (n+1) → Matrix (X × E) R ℂ} (hv : ∀ i, (V i)ᴴ * V i = 1) :
    PPTApprox (average (fun i => applyChannel (hv i) (receiver ρ i)))
      (√(80 * mutualInfo ρ / (n+1))) := by
  apply average_ppt ρ
  exact fun M hm h hh i =>
    ⟨adjoint _ M, adjoint_admissible (hv i) hm, adjoint_product (hv i) hh,
      congrArg Complex.re (adjoint_mean (hv i) _ _)⟩

end ThermalSeparability.Receivers
