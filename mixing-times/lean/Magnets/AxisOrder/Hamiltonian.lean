import Magnets.AxisOrder.Instances
import Magnets.Spin.Induced

/-! # Expansion of the dimensionless Hamiltonian into positive bond and field terms -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

lemma at_point {Q : Region d} (v : Q ⊆ Λ) (i : Q) (a : Axis) :
    localOp v (onsite Q (i,a)) = onsite Λ (pt Λ i.val,a) := by
  rw [pt_mem (v i.property)]
  simp only [onsite,atSite,StarAlgHom.comp_apply,localOp_trans]

lemma pair_term (b : ends e ⊆ Λ) (K g : ℝ) :
    (((K-g:ℝ):ℂ) • pin Λ e + (g:ℂ) • cross Λ e) +
      total Λ (Assembly.single (ends e) (pairTerm (anisotropic K g) e)) =
    (K:ℂ) • (1 : Op (Bits Λ)) := by
  rw [Assembly.inside b (ends_nonempty _)]
  have z : (0 : Axis) ≠ 2 := by decide
  have y : (1 : Axis) ≠ 2 := by decide
  simp only [pairTerm,Axis,Fin.sum_univ_three,anisotropic,if_neg z,if_neg y,if_true,
    Complex.ofReal_neg,two,map_add,map_neg,map_smul,map_mul,at_point,lsite,rsite,
    pin,cross,perm,bond,X,Y,Z,Complex.ofReal_sub,sub_smul,neg_smul,smul_add]
  abel

lemma point_term (b : x ∈ Λ) (h : ℝ) :
    (h:ℂ) • reset (pt Λ x) + total Λ (Assembly.single {x} (transverse x (-h))) =
      (h:ℂ) • (1 : Op (Bits Λ)) := by
  rw [Assembly.inside (singleton_subset_iff.mpr b) (singleton_nonempty _) _,
    transverse,Complex.ofReal_neg,neg_smul,map_neg,map_smul,reset,smul_add,X,pt_mem b]
  exact add_neg_cancel_right _ _

lemma edges (b : Internal Λ E) (K g : ℝ) :
    (((K-g:ℝ):ℂ) • (∑ e ∈ E, pin Λ e) + (g:ℂ) • (∑ e ∈ E, cross Λ e)) +
      total Λ (exchange E (anisotropic K g)) =
    (↑(K * E.card):ℂ) • (1 : Op (Bits Λ)) := by
  rw [exchange_sum,Finset.smul_sum,Finset.smul_sum,←sum_add_distrib,←sum_add_distrib]
  refine (sum_congr rfl (fun e m => pair_term (b e m) K g)).trans ?_
  rw [sum_const,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_comm]

lemma fields (Λ : Region d) [Nonempty Λ] (h : ℝ) :
    (h:ℂ) • (∑ x ∈ Λ, reset (pt Λ x)) + total Λ (field Λ (-h)) =
    (↑(h * Λ.card):ℂ) • (1 : Op (Bits Λ)) := by
  rw [field_sum,Finset.smul_sum,←sum_add_distrib]
  refine (sum_congr rfl (fun x m => point_term m h)).trans ?_
  rw [sum_const,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_comm]

end AxisOrder
end Magnets
