import Magnets.Time.Mode
import Gibbs.Deflection.Budget

/-!
# An observable with a small weighted commutator budget obstructs mixing

The test vector in the Hermitian representation is B √ρ. In this
representation there is no need to replace tr(ρ B†B) by a KMS variance.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {x y : Site d}

open CkgGap Gibbs.Deflection
namespace Barrier
variable {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] {D : Energy μ} {A B P : Op μ}
  {b c v w ε T a C : ℝ} {F : Family d} {Q : Region d} {U : Op S.Space}

def size (D : Energy μ) (A : Op μ) := matHsNorm (A * D.gibbs.eval sqrt)

lemma size_nn (D : Energy μ) (B : Op μ) : 0 ≤ size D B := matHsNorm_nonneg _

lemma size_le (D : Energy μ) (B : Op μ) : size D B ≤ ‖B‖ :=
  Ordered.hs_op (A:=B) (Ordered.lhs_root D.gibbs)

lemma size_sq (D : Energy μ) (B : Op μ) :
    size D B ^ 2 = (D.gibbs.mean (Bᴴ*B)).re := by
  rw [size,matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,←expectation]
  simp only [Matrix.mul_assoc]

omit [Nonempty μ] in
lemma distance {ρ : State μ} (e : ρ.mean B = 0) (z : ℂ) :
    matHsNorm (B*ρ.eval sqrt)^2 ≤ matHsNorm (B*ρ.eval sqrt - z • ρ.eval sqrt)^2 := by
  let Y := B*ρ.eval sqrt
  let Z := z • ρ.eval sqrt
  have h : trace (Zᴴ * Y) = 0 := by
    rw [show Z = z • ρ.eval sqrt from rfl,conjTranspose_smul,Matrix.smul_mul,
      trace_smul,expectation ρ B,e,smul_zero]
  have k : trace (Yᴴ * Z) = 0 := by
    rw [←conjTranspose_conjTranspose Z,←conjTranspose_mul,trace_conjTranspose,h,star_zero]
  change matHsNorm Y ^ 2 ≤ matHsNorm (Y-Z) ^ 2
  have x := sq_nonneg (matHsNorm Z)
  simp only [matHsNorm_sq,matHsNormSq,matInner] at x ⊢
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,
    trace_sub,trace_sub,h,k,zero_sub,sub_zero,sub_neg_eq_add,Complex.add_re]
  exact le_add_of_nonneg_right x

lemma cost (q : Budget S S.target U C) :
    Rows.patch S.energy S.sites (U * S.target.eval sqrt) ≤ 6 * factor * C := by
  obtain ⟨f,g,k⟩ := q
  rw [Rows.patch_full,Fintype.sum_prod_type]
  have h (i : S.sites) :
      (∑ j, Rows.energy S.energy (onsite S.sites (i,j)) (U * S.target.eval sqrt)) ≤
        6 * factor * f i.val ^ 2 := by
    apply (sum_le_sum (s:=univ) fun j _ => filter_cost (g i j)).trans_eq
    simp only [Sample.target,Direct.seed_vanish,mul_zero,add_zero,sum_const,
      card_univ,show Fintype.card Axis = 3 by rfl,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [←Finset.mul_sum,sum_coe_sort S.sites (fun i => f i ^2)]
  exact mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num) factor_nn)

theorem lower (e : S.target.mean U = 0) (b : 1/2 ≤ (S.target.mean (Uᴴ*U)).re)
    (q : Budget S S.target U C) (p : 0 ≤ t) (k : t * (6 * factor * C) < log 2 / 2) :
    Lower S t := by
  intro u v
  by_contra! l
  have z : 0 < t := v.1.trans_lt l
  have g := (v.later l.le).gap z
  obtain ⟨w,h⟩ := poincare g (U * S.target.eval sqrt)
  have y := (cost q)
  have n : 1/2 ≤ matHsNorm (U * S.target.eval sqrt - w • S.target.eval sqrt)^2 :=
    b.trans ((size_sq S.energy U).symm.le.trans (distance (B:=U) (ρ:=S.target) e w))
  have d := (mul_le_mul_of_nonneg_left n (div_nonneg
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) p)).trans (h.trans y)
  rw [div_mul_eq_mul_div,div_le_iff₀ z] at d
  linarith

end Barrier
end Magnets
