import Gibbs.Parent.Reflection

/-! # Identifying the doubled-space operator with the exact seed energy -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}

abbrev idOp (μ : Type) [Fintype μ] [DecidableEq μ] := StarAlgHom.id ℂ (Op μ)

def channel (D : Energy μ) (P : Op μ) (i : μ × μ) :=
  difference (D.piece i P) (half (D.freq i) • D.piece i P)

def seed (D : Energy μ) (P : Op μ) := matrix D.freq (channel D P)

lemma seed_psd (D : Energy μ) (P : Op μ) : (seed D P).PosSemidef := matrix_psd _ _

lemma assembled (D : Energy μ) (P : Op μ) (t u : ℝ) :
    vector D.freq (channel D P) t u = difference (evolved D P t u) (partner D P t u) := by
  simp only [evolved_eq,partner_modes,vector,difference,channel,map_sum,transpose_sum,
    transpose_smul,map_smul,smul_sub,sum_sub_distrib]

lemma action (D : Energy μ) (P Y : Op μ) (i : μ × μ) :
    Recovery.act (idOp μ) (idOp μ) (channel D P i) Y = modes D P Y i := by
  rw [channel,difference,left_test,right_test,Recovery.act_sub,Recovery.act_tensor,
    Recovery.act_tensor,transpose_one,transpose_transpose]
  simp only [show ∀ B : Op μ, idOp μ B = B from fun _ => rfl,one_mul,mul_one,Matrix.mul_smul,modes,Rows.residual]

lemma seed_mean {ρ : State (μ × μ)} (D : Energy μ) (P : Op μ)
    (v : Recovery.VectorState (idOp μ) (idOp μ) Y ρ) :
    (ρ.mean (seed D P)).re = energy D P Y := by
  rw [seed,matrix_eq,energy,cost_eval,State.mean]
  simp only [Finset.mul_sum,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←State.mean,State.mean_smul,kernelC,real_part,←v.product,action,action,pairing]

end Parent
end Gibbs
