import Gibbs.Moment.Linear

/-! # Product and adjoint estimates at a common center -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Moment
open Register Purity Alignment Double Remote Direct Sandwich

variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {A B U V : Op (D.V Λ)} {a b c C ε δ : ℝ}


lemma star (h : Tiny D x p a A) : Tiny D x p a Aᴴ := by
  refine ⟨by rw [l2_opNorm_conjTranspose]; exact h.1,fun r i => ?_⟩
  obtain ⟨Z,z,t⟩ := h.2 r i
  exact ⟨Zᴴ,z.adjoint,by rwa [←conjTranspose_sub,l2_opNorm_conjTranspose]⟩

lemma approximate (h : Tiny D x p a A) (i : 1 ≤ r) :
    ∃ Z, Local D (hood_sub : each Λ (2*r) x ⊆ Λ) Z ∧ ‖Z‖ ≤ 2*a ∧
      ‖Z-A‖*(r:ℝ)^p ≤ a := by
  obtain ⟨Z,z,t⟩ := h.2 r i
  have l := (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
    (Nat.one_le_cast.mpr i))).trans t
  refine ⟨Z,z,?_,t⟩
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add l h.1)

lemma product (h : Tiny D x p a A) (g : Tiny D x p b B) :
    Tiny D x p (3*a*b) (A*B) := by
  have h₀ := nonneg h
  have g₀ := nonneg g
  have l : a ≤ 3*a := by linarith
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul (h.1.trans l) g.1 (norm_nonneg _)
    (h₀.trans l)),fun r i => ?_⟩
  obtain ⟨Z,z,y,t⟩ := approximate h i
  obtain ⟨W,w,q⟩ := g.2 r i
  refine ⟨Z*W,z.mul w,?_⟩
  rw [show Z*W-A*B = Z*(W-B)+(Z-A)*B by noncomm_ring]
  have j := (norm_add_le _ _).trans ((add_le_add (norm_mul_le Z (W-B))
    (norm_mul_le (Z-A) B)).trans (add_le_add
      (mul_le_mul_of_nonneg_right y (norm_nonneg _))
      (mul_le_mul_of_nonneg_left g.1 (norm_nonneg _))))
  apply (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ (r:ℝ)^p)).trans
  rw [add_mul,mul_assoc (2*a),mul_right_comm _ b]
  exact (add_le_add (mul_le_mul_of_nonneg_left q (by positivity))
    (mul_le_mul_of_nonneg_right t g₀)).trans_eq (by ring)

end Gibbs.Moment
