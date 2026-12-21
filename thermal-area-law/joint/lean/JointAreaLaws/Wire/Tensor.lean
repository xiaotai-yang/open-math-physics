import JointAreaLaws.Wire.Attach

/-! The controlled two-ended mediator, including the exact output
isometry, the error estimates, and the location of every coupling. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Lower Matrix Real Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace Ends
variable {X : Type} [Fintype X] [DecidableEq X] (F : Ends X)
  {n : ℕ} (G : Line n) (w : ℝ)

def circuit (i : Index) := G.block w (sgn i.1) (sgn i.2)
def pathState (i : Index) := G.state w (sgn i.1) (sgn i.2)
def wire := ∑ i,F.P i ⊗ₖ circuit G w i
def J := F.attach (pathState G w)
def target := (w:ℂ) • (F.A.op * F.B.op)
def value (c w : ℝ) (i : Index) := c + w*sgn i.1*sgn i.2

theorem expand_value (c : ℝ) :
    (∑ i, ((value c w i:ℝ):ℂ) • F.P i) = (c:ℂ) • (1 : Op X) + F.target w := by
  have he (i) : ((value c w i:ℝ):ℂ) • F.P i =
      (c:ℂ) • F.P i + (w:ℂ) • ((F.A.op*F.B.op) * F.P i) := by
    rw [onAB,smul_smul,← add_smul,value,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_mul,sign_eq,sign_eq,mul_assoc (w:ℂ)]
  simp only [he,sum_add_distrib,← Finset.smul_sum,← Matrix.mul_sum,F.total,mul_one,target]

theorem wire_eq :
    F.wire G w = ((1 : Op X) ⊗ₖ G.D.H.mat) +
      ((Line.coupling n w : ℂ) • (F.A.op ⊗ₖ G.inlet) +
       (G.strength w:ℂ) • (F.B.op ⊗ₖ G.outlet)) := by
  have he (i : Index) :
      F.P i ⊗ₖ circuit G w i =
      F.P i ⊗ₖ G.D.H.mat + ((Line.coupling n w:ℂ) • ((F.A.op*F.P i) ⊗ₖ G.inlet) +
       (G.strength w:ℂ) • ((F.B.op * F.P i) ⊗ₖ G.outlet)) := by
    simp only [circuit,Line.block,Line.perturbation,Line.field,kronecker_add,kronecker_smul,
      F.onA,F.onB,smul_kronecker,smul_smul,Complex.ofReal_mul,sign_eq]
  simp only [wire,he,sum_add_distrib,← Finset.smul_sum,← sum_kron,← Matrix.mul_sum,F.total,mul_one]

theorem point (i : Index) : mass (pathState G w i) = 1 := G.state_normal _ _ _

theorem isometry : (F.J G w)ᴴ * F.J G w = 1 := F.attach_isometry _ (point G w)

theorem untouched {M : Op X} (ha : Commute M F.A.op) (hb : Commute M F.B.op) :
    (F.J G w)ᴴ * (M ⊗ₖ (1:Op (PathBits n))) * F.J G w = M :=
  F.commute_attach _ ha hb (point G w)

theorem circuit_h (i) : (circuit G w i).IsHermitian :=
  G.D.H.hermitian.add (G.response _ _).herm

theorem wire_h : (F.wire G w).IsHermitian := by
  rw [IsHermitian,wire,conjTranspose_sum]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_kronecker,F.adjP,(circuit_h _ _ _).eq]

variable {w} {ε : ℝ} (he : Line.error n w ≤ ε) (he' : ε ≤ 1/4)
include he

theorem change_bound (M : Op X) :
    ‖(F.J G w)ᴴ * (M ⊗ₖ (1:Op (PathBits n))) * F.J G w - M‖ ≤ 48*ε^2*‖M‖ := by
  have h (i j : Index) : ‖pair (pathState G w i) (pathState G w j) - 1‖ ≤ 3*ε^2 :=
    G.state_overlap (sgn_sq _) (sgn_sq _) (sgn_sq _) (sgn_sq _) he
  exact (F.disturbance _ M h).trans_eq (by ring)

include he'

theorem compression_bound :
    (F.J G w)ᴴ * F.wire G w * F.J G w ≤
      ((G.shift w + 8*ε*|w|:ℝ):ℂ) • (1 : Op X) + F.target w := by
  rw [← F.expand_value,wire,Matrix.mul_sum,Matrix.sum_mul,J]
  refine sum_le_sum fun i _ => ?_
  rw [compressed_block _ _ _ (circuit_h _ _ _)]
  apply scalar_mono (F.positive i)
  have ht := G.state_upper (sgn_sq i.1) (sgn_sq i.2) he he'
  unfold value pathState circuit
  linarith

theorem lower_bound :
    (ε:ℂ) • ((1:Op X) ⊗ₖ G.D.H.mat) +
    ((((G.shift w - 16*ε*|w|:ℝ):ℂ) • (1 : Op X) + F.target w) ⊗ₖ (1 : Op (PathBits n))) ≤
      F.wire G w := by
  have h (i : Index) :
      (ε:ℂ) • G.D.H.mat +
        ((value (G.shift w-16*ε*|w|) w i:ℝ):ℂ) • (1 : Op (PathBits n)) ≤ circuit G w i := by
    apply of_form _ (circuit_h _ _ _)
    · intro v
      rw [form_add,form_scale,form_scale,form_one]
      have ht := G.block_lower (sgn_sq i.1) (sgn_sq i.2) he he' v
      unfold value circuit
      linarith
    apply IsHermitian.add
    · exact G.D.H.hermitian.smul (by simp [IsSelfAdjoint])
    exact isHermitian_one.smul (by simp [IsSelfAdjoint])
  have ht := sum_le_sum (s := univ) (fun i _ => kron_mono (F.positive i) (h i))
  simp only [kronecker_add,kronecker_smul,sum_add_distrib,← Finset.smul_sum,
    ← sum_kron,F.total] at ht
  rw [← F.expand_value,sum_kron]
  simp only [smul_kronecker]
  exact ht

end Ends
end JointAreaLaws.Wire
