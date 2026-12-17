import Magnets.Dress.Tangent
import Magnets.Dress.Result

/-! # Second-order simulation from a single excited energy

The excited Hamiltonian is a projection. Choose L = V in the
first-order rotation. The cubic coefficient can be bounded directly.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

namespace Second
open Dress

structure Data (P V B : Op μ) (m : ℝ) : Prop where
  proj : Projection P
  v : V.IsHermitian
  b : B.IsHermitian
  p_real : Lee.Plain P
  v_real : Lee.Plain V
  first : P*V*P = 0
  second : P*(-(V*V))*P = P*B*P
  vSize : ‖V‖ ≤ m
  bSize : ‖B‖ ≤ m

def angle (P V : Op μ) := V*P - (V*P)ᴴ

omit [DecidableEq μ] in
lemma skew (P V : Op μ) : (angle P V)ᴴ = -angle P V := by
  rw [angle,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]

def rot (P V : Op μ) (δ : ℝ) := pulse _ (skew P V) δ

def limit (m : ℝ) := 1 + m + m^3 + exp (m+m)

lemma limit_pos (h : 0 ≤ m) : 0 < limit m := by unfold limit; positivity

namespace Data
variable (p : Data P V B m)
include p

lemma nn : 0 ≤ m := (norm_nonneg _).trans p.vSize

lemma gap : Gap (1-P) P 1 :=
  ⟨p.proj.other.pos,p.proj,zero_lt_one,by simp;exact PosSemidef.zero⟩

lemma plain (δ : ℝ) : Lee.Plain (rot P V δ).val :=
  pulse_real _ ((p.v_real.mul p.p_real).sub (p.v_real.mul p.p_real).star) _

lemma algebra : Algebra (1-P) V 0 P V B (V*V*V) := by
  refine ⟨p.proj.other.herm,p.v,isHermitian_zero,p.v,p.b,?_,p.proj,?_,?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,p.v.eq,Matrix.mul_assoc]
  · rw [Matrix.sub_mul,Matrix.one_mul,p.proj.sq,sub_self]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,p.first,sub_zero]
  · rw [zero_sub,p.second]
  rw [Matrix.zero_mul,Matrix.mul_zero,sub_zero,sub_zero]

lemma vac : angle P V * P = V*P := by
  rw [angle,conjTranspose_mul,p.proj.herm.eq,p.v.eq,Matrix.sub_mul,p.first,
    Matrix.mul_assoc,p.proj.sq,sub_zero]

lemma tangent [Nonempty μ] (u : 0 ≤ δ) (v : δ ≤ 1) :
    Tangent (rot P V δ) (angle P V) δ (limit m) := by
  have h := (trim p.proj V).trans p.vSize
  have g := pulse_tangent (skew P V) (norm_minus h (norm_adj h)) u v
  have y := p.nn
  exact g.up u (by unfold limit;linarith [show 0 ≤ m^3 by positivity])

lemma size [Nonempty μ] (u : 0 ≤ δ) (v : δ ≤ 1) :
    Size (rot P V δ) (1-P) V 0 P V B (V*V*V) δ (limit m) := by
  have l := p.nn
  have h : 0 ≤ m^3 := by positivity
  have y := exp_pos (m+m)
  have a : 1 ≤ limit m := by unfold limit;linarith
  have b : m ≤ limit m := by unfold limit;linarith
  have t := p.tangent u v
  refine ⟨a,u,v,p.proj.other.bound.trans a,p.vSize.trans b,
    by rw [norm_zero];exact l.trans b,p.vSize.trans b,p.bSize.trans b,?_,
    t.near,t.vacuum (skew _ _) p.proj p.vac⟩
  exact (norm_chain (norm_chain p.vSize p.vSize) p.vSize).trans
    (by unfold limit;linarith)

end Data
end Second
end Chiral
end Magnets
