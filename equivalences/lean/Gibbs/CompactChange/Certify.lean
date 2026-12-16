import Gibbs.CompactChange.TwoSides

/-! # Local control of a failure probability suffices for a joint estimate -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
open Purity
abbrev Block (H : Sample d) := H.Space × H.Space
abbrev Two (H : Sample d) := Block H × Block H
variable {ω : State (Two H)}

def Side (H : Sample d) (ω : State (Two H)) (u : Op (Block H) →⋆ₐ[ℂ] Op (Two H))
    (t : T ⊆ H.sites) (δ : ℝ) :=
  Within ((ω.onAlgebra u).onAlgebra (sites t)) ((reference H).onAlgebra (sites t)) δ

def Joint (H : Sample d) (ω : State (Two H)) (t : T ⊆ H.sites) (δ : ℝ) :=
  let ρ := (reference H).onAlgebra (sites t)
  Within (ω.onAlgebra (tensorOp (sites t) (sites t))) (ρ.prod ρ) δ

lemma sites_trans (i : I ⊆ T) (t : T ⊆ Λ) :
    (sites t).comp (sites i) = sites (i.trans t) := by
  rw [sites,sites,sites,← both_comp,local_comp]

lemma Side.subset {f : Op (Block H) →⋆ₐ[ℂ] Op (Two H)} {t : T ⊆ H.sites}
    (k : Side H ω f t δ) (a : A ⊆ T) : Side H ω f (a.trans t) δ := by
  unfold Side
  rw [← sites_trans a t]
  exact nested _ _ k

lemma Side.failure {f : Op (Block H) →⋆ₐ[ℂ] Op (Two H)} {t : T ⊆ H.sites}
    (k : Side H ω f t δ) {X : Op (Bits T × Bits T)} (x : ‖X‖ ≤ 1)
    (q : ((reference H).mean (sites t X)).re ≤ ε) :
    (ω.mean (f (sites t X))).re ≤ δ+ε := by
  have m := (Complex.re_le_norm _).trans ((Within.tests k X).trans
    (mul_le_of_le_one_right (Within.nonneg k) x))
  rw [Complex.sub_re,State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean] at m
  linarith

lemma joint_certificate {i : I ⊆ H.sites} {t : T ⊆ H.sites}
    (a : Certificate H i t ε) (h : I ⊆ T)
    (l : Side H ω (leftOp _ _) t δ) (r : Side H ω (rightOp _ _) t δ) :
    Joint H ω i (4 * sqrt (δ+ε) + δ) := by
  obtain ⟨X,x,_,q,w⟩ := a
  have b := l.failure x q
  refine decouple_pair _ _ ((w ω).1.relax ?_) (r.subset h)
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (by norm_num)

end CompactChange
end Gibbs
