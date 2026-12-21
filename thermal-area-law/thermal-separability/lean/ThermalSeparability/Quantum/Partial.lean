import ThermalSeparability.Quantum.Legs

/-! Partial trace as a bimodule map. The last inequality is the
Schwarz inequality for an isometric column and an arbitrary column. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
theorem trace_mono_re {X Y : Op A} (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have g := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rwa [trace_sub,Complex.sub_re,sub_nonneg] at g

theorem mean_mono_re (ρ : State A) {X Y : Op A} (h : X ≤ Y) :
    (ρ.mean X).re ≤ (ρ.mean Y).re := by
  have g := (Complex.nonneg_iff.mp (ρ.mean_nonneg (Matrix.le_iff.mp h))).1
  rwa [State.mean_diff,Complex.sub_re,sub_nonneg] at g

theorem mean_le_trace (ρ : State A) {X : Op A} (h : X.PosSemidef) :
    (ρ.mean X).re ≤ X.trace.re := by
  by_cases hz : X.trace = 0
  · simp [h.trace_eq_zero_iff.mp hz]
  have her : (X.trace.re:ℂ) = X.trace := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp h.trace_nonneg).2
  have hi : 0 ≤ X.trace⁻¹ := by
    rw [← her,←Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1,rfl⟩
  let τ := State.ofMatrix _ (h.smul hi)
    (by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ hz])
  have he : τ.mat = X.trace⁻¹ • X := State.ofMatrix_mat _ _ _
  have hp : ρ.mat ≤ 1 := by
    have g : ρ.mat = ρ.U * diagonal (fun i => (ρ.p i : ℂ)) * ρ.Uᴴ := rfl
    rw [g,Matrix.le_iff]
    have e : (1 : Op A) - ρ.U * diagonal (fun i => (ρ.p i:ℂ)) * ρ.Uᴴ =
        ρ.U * diagonal (fun i => 1 - (ρ.p i:ℂ)) * ρ.Uᴴ := by
      rw [show diagonal (fun i => 1 - (ρ.p i : ℂ)) =
          (1:Op A) - diagonal (fun i => (ρ.p i:ℂ)) by
            ext i j : 1
            by_cases h : i = j <;> simp [h],
          Matrix.mul_sub,Matrix.sub_mul,mul_one,ρ.U_mul_star]
    rw [e]
    exact PosSemidef.mul_mul_conjTranspose_same
      (PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr
        ⟨by simpa using ρ.prob_le_one i, by simp⟩) _
  have hτ := mean_mono_re τ hp
  rw [State.mean_one,Complex.one_re] at hτ
  have e : ρ.mean X = X.trace * τ.mean ρ.mat := by
    rw [State.mean,State.mean,he,Matrix.smul_mul,trace_smul,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ hz,one_mul,trace_mul_comm]
  rw [e,← her,Complex.re_ofReal_mul,Complex.ofReal_re]
  exact mul_le_of_le_one_right (Complex.nonneg_iff.mp h.trace_nonneg).1 hτ

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
def ptr (A B : Type) [Fintype A] : Op (A × B) →ₗ[ℂ] Op B where
  toFun := matPtrace1
  map_add' := matPtrace1_add
  map_smul' := matPtrace1_smul

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem ptr_star (X : Op (A × B)) : matPtrace1 Xᴴ = (matPtrace1 X)ᴴ := by
  ext i j : 1
  simp [matPtrace1,conjTranspose_apply]

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem ptr_sub (X Y : Op (A × B)) :
    matPtrace1 (X-Y) = matPtrace1 X - matPtrace1 Y :=
  map_sub (ptr A B) _ _

theorem ptr_right (X : Op (A × B)) (M : Op B) :
    matPtrace1 (X * sndOp A B M) = matPtrace1 X * M := by
  have e : ∀ T : Op (A × B), matPtrace1 T = restrictTo (Equiv.prodComm B A) T := fun _ => rfl
  rw [e,e]
  exact restrict_mul _ _ _

theorem ptr_left (X : Op (A × B)) (M : Op B) :
    matPtrace1 (sndOp A B M * X) = M * matPtrace1 X := by
  have e : ∀ T : Op (A × B), matPtrace1 T = restrictTo (Equiv.prodComm B A) T := fun _ => rfl
  rw [e,e]
  exact restrict_mul' _ _ _

theorem column_schwarz (J K : Op (A × B)) (h : matPtrace1 (Jᴴ*J) = 1) :
    let R := matPtrace1 (Jᴴ*K)
    Rᴴ*R ≤ matPtrace1 (Kᴴ*K) := by
  intro R
  let L := J * sndOp A B R
  have a : matPtrace1 (Lᴴ*K) = Rᴴ * R := by
    unfold L
    rw [conjTranspose_mul,←embed_star, Matrix.mul_assoc,ptr_left]
  have b : matPtrace1 (Kᴴ*L) = Rᴴ * R := by
    rw [← show (Lᴴ*K)ᴴ = Kᴴ*L by simp,ptr_star,a,conjTranspose_mul,conjTranspose_conjTranspose]
  have c : matPtrace1 (Lᴴ*L) = Rᴴ * R := by
    unfold L
    rw [conjTranspose_mul,←embed_star,← Matrix.mul_assoc,Matrix.mul_assoc _ Jᴴ J,
      ptr_right,ptr_left,h,mul_one]
  have p := posSemidef_matPtrace1 (posSemidef_conjTranspose_mul_self (K-L))
  rw [conjTranspose_sub, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    ptr_sub,ptr_sub,ptr_sub,a,b,c,sub_self,sub_zero] at p
  exact Matrix.le_iff.mpr p

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem kron_sub_right (L : Op A) (X Y : Op B) :
    L ⊗ₖ (X-Y) = L ⊗ₖ X - L ⊗ₖ Y := by
  ext i j : 1
  simp only [kroneckerMap_apply,Matrix.sub_apply,mul_sub]

omit [DecidableEq B] in
theorem column_mono (V : Op (A × B)) {P : Op A} (hp : P.PosSemidef)
    {X Y : Op B} (h : X ≤ Y) :
    matPtrace1 (Vᴴ * (P ⊗ₖ X) * V) ≤ matPtrace1 (Vᴴ * (P ⊗ₖ Y) * V) := by
  have q := posSemidef_matPtrace1 ((hp.kronecker (Matrix.le_iff.mp h)).conjTranspose_mul_mul_same V)
  rwa [kron_sub_right, Matrix.mul_sub,Matrix.sub_mul,ptr_sub,← Matrix.le_iff] at q

end ThermalSeparability
