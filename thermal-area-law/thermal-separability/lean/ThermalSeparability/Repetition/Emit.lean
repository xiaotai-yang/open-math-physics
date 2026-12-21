import ThermalSeparability.Repetition.Pressure

/-!
# Inserting one output, with an arbitrary untouched spectator

We describe the update by a single square matrix P, with one column
label implicit in the new register U. Its normalization is
Tr_U(P†P) = I. The dual identity below holds for every joint test.
-/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Transfer
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {U A E : Type} [Fintype U] [Fintype A] [Fintype E]
  [DecidableEq U] [DecidableEq A] [DecidableEq E]

def emit (P : Op (U × E)) (X : Op (A × E)) :=
  rims U A E P * tailOp U A E X * (rims U A E P)ᴴ

theorem emit_psd (P : Op (U × E)) {X : Op (A × E)} (hp : X.PosSemidef) :
    (emit P X).PosSemidef :=
  (onFactor_psd _ hp).mul_mul_conjTranspose_same _

theorem test_factor (T : Op A) (G : Op U) (Z : Op E) :
    ((G ⊗ₖ T) ⊗ₖ Z) = rims U A E (G ⊗ₖ Z) * tailOp U A E (fstOp A E T) := by
  let e := outerEquiv U A E
  have h : tailOp U A E (fstOp A E T) = renameOp e (sndOp (U × E) A T) := by
    ext ⟨⟨u,i⟩,a⟩ ⟨⟨v,j⟩,b⟩ : 1
    rw [tail_eq]
    change ((1:Op U) ⊗ₖ fstOp A E T) (u,i,a) (v,j,b) =
      sndOp (U × E) A T ((u,a),i) ((v,b),j)
    simp [snd_eq, fst_eq,kroneckerMap_apply,one_apply,ite_mul,mul_ite]
    split_ifs <;> simp_all
  rw [h]
  change _ = renameOp e (fstOp (U × E) A (G ⊗ₖ Z)) * _
  rw [← map_mul, fst_snd]
  ext ⟨⟨u,i⟩,a⟩ ⟨⟨v,j⟩,b⟩ : 1
  change G u v * T i j * Z a b = G u v * Z a b * T i j
  ring

def tailLayout (U A E : Type) := (Equiv.prodComm (A × E) U).trans (Equiv.prodAssoc U A E).symm

theorem partial_rims (P : Op (U × E)) :
    restrictTo (tailLayout U A E) (rims U A E P) = sndOp A E (matPtrace1 P) := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  rw [snd_eq]
  change (∑ u, P (u,i) (u,j) * (1 : Op A) a b) = (1 : Op A) a b * ∑ u, P (u,i) (u,j)
  rw [←Finset.sum_mul,mul_comm]

theorem trace_emit (P : Op (U × E)) (X : Op (A × E)) (T : Op A) (G : Op U) (Z : Op E) :
    trace (emit P X * ((G ⊗ₖ T) ⊗ₖ Z)) =
      trace (X * (T ⊗ₖ matPtrace1 (Pᴴ * (G ⊗ₖ Z) * P))) := by
  have hcomm : tailOp U A E (fstOp A E T) * rims U A E P =
      rims U A E P * tailOp U A E (fstOp A E T) := by
    rw [tail_middle,rim_middle]
  rw [test_factor,emit,←embed_star]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (rims U A E P)]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hcomm,
    ← Matrix.mul_assoc (rims U A E (G ⊗ₖ Z)),← Matrix.mul_assoc (rims U A E Pᴴ),
    ← map_mul, ← map_mul]
  rw [trace_mul_comm (tailOp _ _ _ X)]
  change trace (rims U A E _ * includeAt (tailLayout U A E) _ *
    includeAt (tailLayout U A E) X) = _
  rw [← restrict_pair, restrict_mul,partial_rims,snd_fst,trace_mul_comm]

theorem trace_preserve {P : Op (U × E)} (hp : matPtrace1 (Pᴴ*P) = 1) (X : Op (A × E)) :
    (emit P X).trace = X.trace := by
  simpa only [one_kronecker_one,mul_one,hp] using
    trace_emit P X (1:Op A) (1:Op U) (1:Op E)

def outputState {P : Op (U × E)} (hp : matPtrace1 (Pᴴ*P) = 1)
    (α : State (A × E)) : State ((U × A) × E) :=
  State.ofMatrix _ (emit_psd P α.psd) ((trace_preserve hp α.mat).trans α.trace_mat)

theorem output_mat {P : Op (U × E)} (hp : matPtrace1 (Pᴴ*P) = 1) (α : State (A × E)) :
    (outputState hp α).mat = emit P α.mat := State.ofMatrix_mat _ _ _

end ThermalSeparability.Repetition
