import Gibbs.Contraction.Equation

/-! # Positive tests of a commuting signal -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {Z : Op μ} {e : Op κ →⋆ₐ[ℂ] Op μ}
  {F : Op κ}

lemma mass_ne {σ : State κ} (s : σ.Faithful) {A : Op κ}
    (a : A.PosSemidef) (n : A ≠ 0) : σ.mean A ≠ 0 := by
  obtain ⟨Y,rfl⟩ := CKG.psd_factor a
  intro h
  exact n (by rw [mean_square_zero s h,mul_zero])

lemma pos_norm {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  exact (congrArg norm (show z = (↑z.re:ℂ) from Complex.ext rfl hi.symm)).trans
    (Complex.norm_of_nonneg hr)

lemma Signal.weight (p : Signal e Z) (ρ : State μ) {A : Op κ} (a : A.PosSemidef) :
    ‖ρ.mean (Z * e A)‖ ≤ ‖ρ.mean (e A)‖ := by
  letI : Nonempty μ := ρ.has_index
  obtain ⟨B,rfl⟩ := CKG.psd_factor a
  let Y := e B * ρ.mat * (e B)ᴴ
  have hy : Y.PosSemidef := ρ.psd.mul_mul_conjTranspose_same _
  have t : ρ.mean (e (Bᴴ * B)) = trace Y := by
    rw [State.mean,map_mul,embed_star,← Matrix.mul_assoc,trace_mul_cycle]
  have l : ρ.mean (Z * e (Bᴴ * B)) = trace (Z * Y) := by
    rw [State.mean,map_mul,embed_star,← Matrix.mul_assoc Z]
    rw [show Z * (e B)ᴴ = (e B)ᴴ * Z from by rw [← embed_star,(p.comm _).eq],
      Matrix.mul_assoc (e B)ᴴ,← Matrix.mul_assoc ρ.mat,trace_mul_comm]
    unfold Y
    simp only [Matrix.mul_assoc]
  rw [t,l,pos_norm hy.trace_nonneg,← CkgGap.trNorm_of_posSemidef hy]
  exact (CkgGap.norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_left (CkgGap.trNorm_nonneg _) p.bound)

lemma Equation.scalar (d : Equation ρ Z e F) (p : Signal e Z) (s : ρ.Faithful)
    {A : Op κ} (a : A.PosSemidef) (n : A ≠ 0) {z : ℂ} (l : F*A = z • A)
    (r : A*F = z • A) : ‖z‖ ≤ 1 := by
  have m : ρ.mean (e A) ≠ 0 := (ρ.onAlgebra_mean e A) ▸
    mass_ne (State.onAlgebra_faithful s e) a n
  have q := p.weight ρ a
  rw [d.symmetric A (show Commute A F from r.trans l.symm),← map_mul,l,map_smul,
    State.mean_smul,norm_mul] at q
  exact le_of_mul_le_mul_right (q.trans_eq (one_mul _).symm) (norm_pos_iff.mpr m)

end Contraction
end Gibbs
