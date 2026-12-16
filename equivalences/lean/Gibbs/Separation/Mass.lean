import Gibbs.Separation.Flag

/-! # The old state assigns little mass to the regularized score -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}
variable {ω : State κ} {M : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {G P : Op ι}

lemma Pair.mass (h : Pair ω M f ν ρ) (e : Equation ω M (f.comp g) G)
    (c : Commute P G) (w : P - G*P = (δ:ℂ) • (1-P)) (Y : Op ι) (b : Commute Y G) :
    ρ.mean (g (P*Y)) = (δ:ℂ)*(ω.mean (f (g Y)) - ω.mean (f (g (P*Y)))) := by
  have t := e.symmetric (P*Y) (c.mul_left b)
  rw [← map_mul,StarAlgHom.comp_apply,StarAlgHom.comp_apply,h.2] at t
  have l : P*Y - G*(P*Y) = (δ:ℂ) • (Y-P*Y) := by
    rw [← Matrix.mul_assoc,← Matrix.sub_mul,w,Matrix.smul_mul,Matrix.sub_mul,one_mul]
  rw [← State.mean_diff,← map_sub,← map_sub,← State.mean_smul,← map_smul,
    ← map_smul,← l,map_sub,map_sub,State.mean_diff]
  linear_combination -t

lemma small_mass (h : Pair ω M f ν ρ) (e : Equation ω M (f.comp g) G)
    (c : Commute P G) (w : P - G*P = (δ:ℂ) • (1-P)) (p : 0 < δ)
    (l : Effect P) :
    (ρ.mean (g P)).re ≤ δ ∧ (ρ.mean (g P * (g P)ᴴ)).re ≤ δ := by
  have a := h.mass e c w 1 (Commute.one_left _)
  rw [mul_one,map_one,map_one,State.mean_one] at a
  have b := h.mass e c w P c
  let z := f (g P)
  have u : z.PosSemidef :=
    Channel.embed_positive _ (Channel.embed_positive _ l.1)
  have j := (Complex.nonneg_iff.mp (ω.mean_nonneg u)).1
  have k : (ω.mean z).re ≤ 1 := (Complex.re_le_norm _).trans
    ((ω.mean_bound _).trans ((embed_norm _ _).trans ((embed_norm g _).trans l.2)))
  constructor
  · rw [a,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
    exact mul_le_of_le_one_right p.le (sub_le_self _ j)
  rw [(embed_hermitian g l.1.isHermitian).eq,← map_mul,b,Complex.re_ofReal_mul,Complex.sub_re]
  have m : (f (g (P*P))).PosSemidef := by
    rw [map_mul,map_mul]
    simpa only [u.isHermitian.eq] using posSemidef_conjTranspose_mul_self z
  exact mul_le_of_le_one_right p.le ((sub_le_self _ (Complex.nonneg_iff.mp
    (ω.mean_nonneg m)).1).trans k)

end Gibbs.Separation
