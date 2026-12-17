import Magnets.Dress.Compress

/-! # Uniform operator norm estimates before the energy rescaling -/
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

namespace Dress
variable (p : Algebra H V W P L B C) (g : Size v H V W P L B C δ m)

namespace Size
include g

lemma nn : 0 ≤ m := zero_le_one.trans g.one
lemma square : δ^2 ≤ δ := pow_le_of_le_one g.pos g.small (by decide)
lemma cube : δ^3 ≤ δ^2 := pow_le_pow_of_le_one g.pos g.small (by decide)
lemma big : m ≤ m^2 := le_self_pow₀ g.one (by decide)
lemma big' : m^2 ≤ m^3 := pow_le_pow_right₀ g.one (by decide)

lemma offset : ‖target B C δ‖ ≤ 2*m*δ^2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_power g.pos,norm_power g.pos]
  exact (add_le_add (mul_le_mul_of_nonneg_left g.b (sq_nonneg _))
    (mul_le_mul g.cube g.c (norm_nonneg _) (sq_nonneg _))).trans_eq (by ring)

lemma diff : ‖series H V W δ-H‖ ≤ 2*m*δ := by
  rw [series,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_scale g.pos,norm_power g.pos]
  exact (add_le_add (mul_le_mul_of_nonneg_left g.first g.pos)
    (mul_le_mul g.square g.second (norm_nonneg _) g.pos)).trans_eq (by ring)

lemma total : ‖series H V W δ‖ ≤ 3*m := by
  have h := (norm_le_norm_sub_add _ _).trans (add_le_add g.diff g.h)
  have j := g.nn
  exact h.trans (by nlinarith [g.small])

lemma high : ‖residual v H V W B C δ‖ ≤ 10*m^3*δ := by
  unfold residual
  rw [←sub_add_sub_cancel (turn v (series H V W δ)) (turn v H) H,←map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    (show ‖turn v (series H V W δ - H)‖ ≤ 2*m*δ by rw [turn_norm];exact g.diff)
    ((norm_turn_sub v H).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left g.near zero_le_two) g.h (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg g.nn g.pos))))))
      g.offset).trans ?_)
  have e := mul_le_mul_of_nonneg_left g.square g.nn
  have f := mul_le_mul_of_nonneg_right (g.big.trans g.big') g.pos
  have l := mul_le_mul_of_nonneg_right g.big' g.pos
  nlinarith only [e,f,l,mul_nonneg g.nn g.pos]

include p

lemma act : ‖series H V W δ * guess P L δ‖ ≤ 3*m^2*δ^2 := by
  rw [p.act]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_power g.pos,norm_power g.pos]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((trim p.proj _).trans
    ((norm_sub_le _ _).trans (add_le_add (g.second.trans g.big) (norm_chain g.first g.l))))
    (sq_nonneg _)) (mul_le_mul g.cube ((trim p.proj _).trans (norm_chain g.second g.l))
      (norm_nonneg _) (sq_nonneg _))).trans_eq (by ring)

lemma low : ‖residual v H V W B C δ * P‖ ≤ 10*m^3*δ^2 := by
  have i : v.valᴴ * P = guess P L δ + Dress.miss v P L δ := by rw [Dress.miss,add_sub_cancel]
  rw [residual,Matrix.sub_mul,Matrix.sub_mul,p.zero,sub_zero,turn_eq,
    Matrix.mul_assoc,Matrix.mul_assoc,i,Matrix.mul_add]
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ v.property]
  refine (add_le_add ((norm_add_le (series H V W δ * guess P L δ) (series H V W δ * Dress.miss v P L δ)).trans (add_le_add (g.act p) (norm_chain g.total g.miss)))
    ((trim p.proj _).trans g.offset)).trans ?_
  have e := mul_le_mul_of_nonneg_right g.big' (sq_nonneg δ)
  have f := mul_le_mul_of_nonneg_right (g.big.trans g.big') (sq_nonneg δ)
  nlinarith only [e,f,mul_nonneg g.nn (sq_nonneg δ)]

end Size
end Dress
end Chiral
end Magnets
