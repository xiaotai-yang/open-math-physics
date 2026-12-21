import ThermalSeparability.Information.Predict

/-!
# The positive matrix defining the prediction channel

In our ordering the *full* transpose of T is the Choi matrix. The
result on the output leg is tested with a partial transpose.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {R B Y : Type} [Fintype R] [Fintype B] [Fintype Y]
  [DecidableEq R] [DecidableEq B] [DecidableEq Y]

omit [Fintype R] [Fintype Y] [DecidableEq R] [DecidableEq B] [DecidableEq Y] in
def send (T : Op (B × Y)) (X : Op (R × B)) : Op (R × Y) :=
  Matrix.of fun i j => ∑ b, ∑ d, X (i.1,b) (j.1,d) * T (d,j.2) (b,i.2)

def localChoi (τ : State (B × Y)) (μ : State B) (z : ℂ) : Op (B × Y) :=
  let P := fstOp B Y (cp μ (-z))
  Pᴴ * τ.mat * P

theorem localChoi_psd (τ : State (B × Y)) (μ : State B) (z : ℂ) :
    (localChoi τ μ z).PosSemidef :=
  τ.psd.conjTranspose_mul_mul_same _

theorem ptr2_left (X : Op (B × Y)) (M : Op B) :
    matPtrace2 (fstOp B Y M * X) = M * matPtrace2 X :=
  restrict_mul' (Equiv.refl _) _ _

theorem ptr2_right (X : Op (B × Y)) (M : Op B) :
    matPtrace2 (X * fstOp B Y M) = matPtrace2 X * M :=
  restrict_mul (Equiv.refl _) _ _

theorem localChoi_trace {τ : State (B × Y)} {μ : State B} (hm : (left τ).mat = μ.mat)
    (hp : μ.Faithful) {z : ℂ} (hz : z.re = 1/2) :
    matPtrace2 (localChoi τ μ z) = 1 := by
  have he : star (-z)+1 + -z = 0 := by apply Complex.ext <;> norm_num [hz]
  simp only [localChoi,←embed_star,ptr2_right,ptr2_left,←left_mat,hm,cp_star]
  rw [← cp_one μ,cp_mul,cp_mul,he,cp_full _ hp]

omit [DecidableEq R] [DecidableEq Y] in
theorem pt_trace (M X : Op (R × Y)) :
    trace (M * ptRight X) = trace (ptRight M * X) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    ptRight,of_apply]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem send_trace (M : Op (R × Y)) (T : Op (B × Y)) (X : Op (R × B)) :
    trace (rims R B Y M * fstOp (R × B) Y X * tailOp R B Y T) =
    trace (ptRight M * send T X) := by
  have he : restrictTo (outerEquiv R B Y).symm
      (fstOp (R × B) Y X * tailOp R B Y T) = ptRight (send T X) := by
    ext ⟨r,y⟩ ⟨s,v⟩ : 1
    simp [restrictTo,matPtrace2,outerEquiv,send,ptRight,Matrix.mul_apply,tail_eq,fst_eq,
      Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul]
  rw [← pt_trace,← he,trace_mul_comm M,restrict_pair,Matrix.mul_assoc,trace_mul_comm]
  rfl

theorem trace_cycle5 {α : Type} [Fintype α] (A B C D E : Op α) :
    trace (A*B*C*D*E) = trace (B*C*D*E*A) := by
  rw [trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

namespace Predict

variable (ρ : State ((R × B) × Y)) (M : Op (R × Y))

def choi (t : ℝ) := localChoi (right (ungroup ρ)) (right (left ρ)) (edge t)
def output (t : ℝ) := send (choi ρ t) (left ρ).mat

theorem predicted_eq (t : ℝ) :
    predicted ρ M t = trace (ptRight M * output ρ t) := by
  let z := edge t
  let K := right (ungroup ρ)
  let H := left ρ
  let A := fstOp (R × B) Y (sndOp R B (cp (right H) (-z)))
  let J := tailOp R B Y (cp K z)
  let L := fstOp (R × B) Y (cp H z)
  let P := rims R B Y M
  have ez : star z + z = 1 := by unfold z; apply Complex.ext <;> norm_num
  have he : Jᴴ * J = tailOp R B Y K.mat := by
    unfold J
    rw [←embed_star,←map_mul,cp_star,cp_mul,ez,cp_one]
  have hh : L * Lᴴ = fstOp (R × B) Y H.mat := by
    unfold L
    rw [←embed_star,←map_mul,cp_star,cp_mul,add_comm,ez,cp_one]
  have ha : tailOp R B Y (choi ρ t) = Aᴴ * tailOp R B Y K.mat * A := by
    simp only [choi,localChoi,map_mul,embed_star,tail_middle]
    rfl
  have hp : P*A = A*P := rim_middle _ _
  rw [predicted,split,column,front,map_mul,output,←send_trace,ha]
  change trace ((J*(A*L))ᴴ * (J*P*(A*L))) = trace (P * fstOp _ _ H.mat * _)
  rw [conjTranspose_mul,conjTranspose_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Jᴴ J,he, trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  rw [hh]
  rw [Matrix.mul_assoc _ P A,hp,← Matrix.mul_assoc _ A P,trace_mul_comm _ P]
  simp only [Matrix.mul_assoc]

theorem forecast_pair (hp : ρ.Faithful) {M : Op (R × Y)} (hm : Admissible M) (h : ℝ)
    (hc : 16 * conditional ρ ≤ squareGain ((rimState ρ).mean M).re h) :
    Signal (squareGain ((rimState ρ).mean M).re h / 4)
      (fun t => squareGain (trace (ptRight M * output ρ t)).re h) := by
  simp_rw [←predicted_eq,← tested_zero hp]
  apply forecast (conditional_profile hp) (prediction hp hm)
  rw [tested_zero hp]
  exact hc

end Predict
end ThermalSeparability
