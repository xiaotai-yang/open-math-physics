import ThermalSeparability.Separable.Filter

/-! Conditioning on the local filter and preparing a fixed residual
state on failure gives a linear map preserving the separable cone.
Every normalization is proved at the level of matrices. -/
noncomputable section
namespace ThermalSeparability.Repair
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def hit (T : Op A) (X : Op (A × B)) := fstOp A B T * X * (fstOp A B T)ᴴ

def loss (T : Op A) (X : Op (A × B)) := matPtrace1 (X - hit T X)

def correct (T : Op A) (σ : State A) (B : Type) [Fintype B] [DecidableEq B] :
    Op (A × B) →ₗ[ℂ] Op (A × B) where
  toFun X := hit T X + σ.mat ⊗ₖ loss T X
  map_add' X Y := by
    simp only [hit,loss,Matrix.mul_add,Matrix.add_mul,ptr_sub,matPtrace1_add,
      add_sub_add_comm,kronecker_add]
    abel
  map_smul' z X := by
    simp only [hit,loss,RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,
      ← smul_sub,matPtrace1_smul,kronecker_smul,smul_add]

theorem hit_psd (T : Op A) {X : Op (A × B)} (h : X.PosSemidef) : (hit T X).PosSemidef :=
  h.mul_mul_conjTranspose_same _

theorem hit_left (T : Op A) (X : Op (A × B)) :
    matPtrace2 (hit T X) = T * matPtrace2 X * Tᴴ := by
  rw [hit,←embed_star,ptr2_right,ptr2_left]

theorem hit_mass (T : Op A) (X : Op (A × B)) :
    trace (hit T X) = trace (T * matPtrace2 X * Tᴴ) := by
  rw [← hit_left,trace_matPtrace2]

theorem trace_lower {T : Op A} (ht : Tᴴ*T ≤ 1) (σ : State A) :
    trace (T*σ.mat*Tᴴ) ≤ 1 := by
  have h := σ.mean_nonneg (Matrix.le_iff.mp ht)
  rw [State.mean_diff,State.mean_one,State.mean,sub_nonneg] at h
  rwa [trace_mul_cycle, trace_mul_comm]

theorem loss_psd {T : Op A} (ht : Tᴴ*T ≤ 1) {X : Op (A × B)} (h : X.PosSemidef) :
    (loss T X).PosSemidef := by
  apply Gibbs.psd_of_pairings
  intro P hp
  rw [loss,← trace_mul_matKron_right, Matrix.sub_mul,trace_sub,hit]
  have he : trace (fstOp A B T * X * (fstOp A B T)ᴴ * matKron 1 P) =
      trace (X * ((Tᴴ*T) ⊗ₖ P)) := by
    rw [show matKron (1:Op A) P = sndOp A B P from (snd_eq _).symm]
    rw [← embed_star, Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (fstOp A B T),
      Matrix.mul_assoc,Matrix.mul_assoc, snd_fst,← fst_snd T P,← Matrix.mul_assoc (fstOp A B Tᴴ),← map_mul,fst_snd]
  rw [he,←trace_sub,←Matrix.mul_sub]
  have e : matKron (1 : Op A) P - (Tᴴ*T) ⊗ₖ P = ((1:Op A) - Tᴴ*T) ⊗ₖ P := by
    ext i j : 1
    simp only [matKron,Matrix.sub_apply,kroneckerMap_apply,sub_mul]
  rw [e]
  obtain ⟨K,hK⟩ := psd_gram ((Matrix.le_iff.mp ht).kronecker hp)
  rw [←hK,←Matrix.mul_assoc,trace_mul_cycle]
  exact (h.mul_mul_conjTranspose_same _).trace_nonneg

theorem correct_right (T : Op A) (σ : State A) (X : Op (A × B)) :
    matPtrace1 (correct T σ B X) = matPtrace1 X := by
  change matPtrace1 (hit _ _ + matKron _ _) = _
  rw [matPtrace1_add,matPtrace1_matKron,State.trace_mat,one_smul,loss,ptr_sub]
  abel

theorem correct_left (T : Op A) (σ : State A) (ρ : State (A × B)) :
    matPtrace2 (correct T σ B ρ.mat) = T*(left ρ).mat*Tᴴ +
      (1 - trace (T*(left ρ).mat*Tᴴ)) • σ.mat := by
  change matPtrace2 (hit _ _ + matKron _ _) = _
  rw [matPtrace2_add,matPtrace2_matKron,loss,trace_matPtrace1,trace_sub,State.trace_mat,
    hit_mass,hit_left,left_mat]

theorem correct_prod {T : Op A} (ht : Tᴴ*T ≤ 1) (σ α : State A) (β : State B) :
    ∃ τ : State A, correct T σ B (α.prod β).mat = (τ.prod β).mat := by
  let P := T*α.mat*Tᴴ
  have hh : (P + (1-P.trace) • σ.mat).PosSemidef :=
    (α.psd.mul_mul_conjTranspose_same T).add (σ.psd.smul (sub_nonneg.mpr (trace_lower ht α)))
  have he : (P + (1-P.trace) • σ.mat).trace = 1 := by
    rw [trace_add,trace_smul,State.trace_mat,smul_eq_mul,mul_one]
    ring
  have h : hit T (α.prod β).mat = P ⊗ₖ β.mat := by
    rw [hit, State.prod_mat,←embed_star,fst_eq,fst_eq,← mul_kronecker_mul,←mul_kronecker_mul,
      one_mul,mul_one]
  have h' : loss T (α.prod β).mat = (1-P.trace) • β.mat := by
    rw [loss,h,State.prod_mat,ptr_sub]
    change matPtrace1 (matKron _ _) - matPtrace1 (matKron _ _) = _
    rw [matPtrace1_matKron,matPtrace1_matKron,State.trace_mat,sub_smul]
  refine ⟨State.ofMatrix _ hh he,?_⟩
  change hit T _ + _ ⊗ₖ loss T _ = _
  rw [h,h',State.prod_mat,State.ofMatrix_mat,add_kronecker,kronecker_smul,smul_kronecker]

theorem correct_sep {T : Op A} (ht : Tᴴ*T ≤ 1) (σ : State A)
    {X : Op (A × B)} (hs : Separable X) : Separable (correct T σ B X) := by
  let L := realPartMap (correct T σ B)
  have h : products A B ⊆ L ⁻¹' convexHull ℝ (products A B) := by
    rintro _ ⟨α,β,rfl⟩
    obtain ⟨τ,he⟩ := correct_prod ht σ α β
    change Separable (correct T σ B (α.prod β).mat)
    rw [he]
    exact product_separable _ _
  exact convexHull_min h ((convex_convexHull _ _).linear_preimage L) hs

end ThermalSeparability.Repair
