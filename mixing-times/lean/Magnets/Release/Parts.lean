import Magnets.Release.Pairs

/-! # Passing to complex observables -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

lemma supp_mul (h : Supported T A) (z : ℂ) : Supported T (z • A) :=
  fun i e => ⟨((h i e).1.smul_left z),((h i e).2.smul_left z)⟩

lemma supp_add (h : Supported T A) (k : Supported T B) : Supported T (A+B) :=
  fun i e => ⟨(h i e).1.add_left (k i e).1,(h i e).2.add_left (k i e).2⟩

lemma supp_star (h : Supported T A) (m : T ⊆ Λ) : Supported T Aᴴ := by
  obtain ⟨M,e⟩ := Central.support h m
  rw [← e,← embed_star]
  exact Supported.of_local _ _

lemma split_complex (g : Supported T G) (u : T ⊆ Λ) (w : ‖G‖ ≤ 1) :
    ∃ R Q, Supported T R ∧ Supported T Q ∧ R.IsHermitian ∧ Q.IsHermitian ∧
      ‖R‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧ G = R + Complex.I • Q := by
  let R := (1/2:ℂ) • (G+Gᴴ)
  let Q := (-Complex.I/2) • (G-Gᴴ)
  refine ⟨R,Q,supp_mul (supp_add g (supp_star g u)) _,supp_mul (g.sub (supp_star g u)) _,
    ?_,?_,?_,?_,?_⟩
  · simp only [R,IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,
      Complex.star_def,map_div₀,map_one,map_ofNat,add_comm]
  · simp only [Q,IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,map_div₀,map_neg,Complex.conj_I,map_ofNat]
    module
  · have h := norm_add_le G Gᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h
    unfold R
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    linarith
  · have h := norm_sub_le G Gᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h
    unfold Q
    rw [norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    linarith
  simp only [R,Q]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  ring

lemma normalized {P : Op (Bits Λ)} (a : Supported S P) (v : 0 < ‖P‖) :
    ∃ A, Supported S A ∧ ‖A‖ ≤ 1 ∧ P = (‖P‖:ℂ) • A := by
  have h := v.ne'
  refine ⟨_,supp_mul a (‖P‖:ℂ)⁻¹,?_,(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h) P).symm⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v,inv_mul_cancel₀ h]

end Magnets.Lee
