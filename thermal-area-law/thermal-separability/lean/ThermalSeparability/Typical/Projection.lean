import ThermalSeparability.Powers.Distribute
import ThermalSeparability.Signed.Polar

/-!
Projection onto the range of a rectangular matrix. We use trace as the
rank throughout. No rank or inverse assumptions enter this construction.
-/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

structure Projection (P : Op A) : Prop where
  herm : P.IsHermitian
  sq : P*P = P

namespace Projection
variable {P : Op A}

omit [DecidableEq A] in
theorem psd (h : Projection P) : P.PosSemidef := by
  have g := posSemidef_conjTranspose_mul_self P
  rwa [h.herm.eq,h.sq] at g

theorem contract (h : Projection P) : ‖P‖ ≤ 1 := by
  have e := l2_opNorm_conjTranspose_mul_self P
  rw [h.herm.eq,h.sq] at e
  nlinarith

theorem compl (h : Projection P) : Projection (1-P) := by
  refine ⟨isHermitian_one.sub h.herm,?_⟩
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,h.sq,sub_self,sub_zero]

theorem le_one (h : Projection P) : P ≤ 1 := Matrix.le_iff.mpr h.compl.psd

theorem lift (h : Projection P) (j : Op A →⋆ₐ[ℂ] Op B) : Projection (j P) := by
  exact ⟨embed_hermitian j h.herm,by rw [←map_mul,h.sq]⟩

theorem below (h : Projection P) (g : Projection X) (e : X*P = P) : P ≤ X := by
  have k := sandwich_mono h.le_one X
  have e' := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,g.herm.eq,h.herm.eq] at e'
  rwa [g.herm.eq,mul_one,g.sq,e,e'] at k

theorem test (h : Projection P) (ρ : State A) :
    matHsNorm (ρ.eval sqrt * P)^2 = (ρ.mean P).re := by
  rw [←gram_trace,gram,conjTranspose_mul,h.herm.eq,root_star,←Matrix.mul_assoc,
    Matrix.mul_assoc _ P P,h.sq,trace_mul_cycle,root_sq];rfl

omit [DecidableEq B] in
theorem support (W : Matrix B A ℂ) (h : Projection P) (e : W*P = W) :
    ∃ Q : Op B, Projection Q ∧ Q*W = W ∧ Q.trace.re ≤ P.trace.re := by
  let G := Wᴴ*W
  have hg : G.IsHermitian := (posSemidef_conjTranspose_mul_self _).1
  let H := hermFn hg (fun x => x⁻¹)
  have hh : Hᴴ = H := (hermFn_isHermitian _ _).eq
  have gi : G*H*G = G := by
    conv_lhs => lhs; lhs; rw [← hermFn_eq_spectral hg]
    unfold H
    rw [hermFn_mul]
    conv_lhs => rhs; rw [← hermFn_eq_spectral hg]
    rw [hermFn_mul]
    exact (spectral_eq hg (g:=id) (fun i => mul_inv_mul_cancel _)).trans (hermFn_eq_spectral hg)
  have wh : W*H*G = W := by
    apply sub_eq_zero.mp
    have hq : Wᴴ * (W*H*G-W) = 0 := by
      rw [Matrix.mul_sub,←Matrix.mul_assoc Wᴴ (W*H) G,←Matrix.mul_assoc Wᴴ W H]
      exact sub_eq_zero.mpr gi
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [show W*H*G-W = W*(H*G-1) by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]]
    rw [conjTranspose_mul,Matrix.mul_assoc,← show W*H*G-W = W*(H*G-1) by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc],hq,mul_zero]
  let Q := W*H*Wᴴ
  have v : Q*W = W := by unfold Q;rw [Matrix.mul_assoc];exact wh
  have q : Projection Q := by
    refine ⟨?_,?_⟩
    · unfold Q;rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
        hh,Matrix.mul_assoc]
    · change Q * (W*H*Wᴴ) = _
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,v]
  have hg' : G*P = G := by unfold G;rw [Matrix.mul_assoc,e]
  have proj : Projection (H*G) := by
    have e' : H*G = hermFn hg (fun a => a⁻¹*a) := by
      conv_lhs => rhs; rw [← hermFn_eq_spectral hg]
      exact hermFn_mul _ _ _
    refine ⟨by rw [e']; exact hermFn_isHermitian _ _,?_⟩
    rw [←Matrix.mul_assoc,Matrix.mul_assoc H G,Matrix.mul_assoc H (G*H),gi]
  have p : P * (H*G) = H*G := by
    have e' : H*G * P = H*G := by rw [Matrix.mul_assoc,hg']
    have u := congrArg Matrix.conjTranspose e'
    rwa [conjTranspose_mul,proj.herm.eq,h.herm.eq] at u
  refine ⟨Q,q,v,?_⟩
  have e' : Q.trace = (H*G).trace := by unfold Q G;rw [trace_mul_cycle,trace_mul_comm]
  rw [e']
  exact trace_mono_re (proj.below h p)

end Projection
end ThermalSeparability.Typical
