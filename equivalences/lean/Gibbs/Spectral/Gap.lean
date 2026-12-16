import Gibbs.Spectral.Core
import Gibbs.Spectral.Form
import Gibbs.Tables.Dynamics

/-!
# The centered KMS estimates for the exact sampler

The gap is defined by the real parts of eigenvalues on centered observables.
We derive the variational and time-dependent consequences used below.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {L : Generator ι} {γ t : ℝ} {D : Energy ι}

namespace Energy
variable (D)

def centered : Submodule ℂ (Op ι) := LinearMap.ker D.gibbs.meanMap.toLinearMap

lemma mem_centered {A : Op ι} : A ∈ D.centered ↔ D.gibbs.mean A = 0 := Iff.rfl

@[implicit_reducible] def innerCore : InnerProductSpace.Core ℂ D.centered where
  inner A B := D.form A.val B.val
  conj_inner_symm A B := D.form_star A.val B.val
  re_inner_nonneg A := D.form_nonneg A.val
  add_left A B C := D.form_add_left A.val B.val C.val
  smul_left A B r := D.form_smul_left A.val B.val r
  definite A h := Subtype.ext (D.form_definite A.val h)

def negateOn (h : Stationary L D.gibbs) : D.centered →ₗ[ℂ] D.centered :=
  (-L.toLinearMap).restrict fun x _ => (D.mem_centered).mpr (by
    change D.gibbs.mean (-L x) = 0
    rw [← State.meanMap_apply,map_neg,State.meanMap_apply,h,neg_zero])

def evolveOn (h : Stationary L D.gibbs) (t : ℝ) : D.centered →ₗ[ℂ] D.centered :=
  (flow L t).toLinearMap.restrict fun x hx =>
    (D.mem_centered).mpr ((flow_stationary L h t x).trans ((D.mem_centered).mp hx))

end Energy

theorem GapAt.estimates (g : GapAt L D.gibbs γ) (s : Stationary L D.gibbs)
    (r : ∀ A B, D.form A (L B) = D.form (L A) B) (ht : 0 ≤ t) :
    (∀ A, D.gibbs.mean A = 0 → γ * (D.form A A).re ≤ (D.form A (-L A)).re) ∧
    (∀ A B, D.gibbs.mean A = 0 → D.gibbs.mean B = 0 →
      ‖D.form A (flow L t B)‖ ≤ exp (-γ*t) * (‖A‖ * ‖B‖)) := by
  have h (x y : D.centered) :
      D.form (-L x.val) y.val = D.form x.val (-L y.val) := by
    rw [← neg_one_smul ℂ (L x.val),← neg_one_smul ℂ (L y.val),
      D.form_smul_left,D.form_smul,r,map_neg,map_one]
  have p (x : D.centered) (z : ℝ) (u : D.negateOn s x = (z:ℂ) • x) :
      L x.val = -(z:ℂ) • x.val := by
    have e : -L x.val = (z:ℂ) • x.val := congrArg Subtype.val u
    rw [neg_smul,← e]
    exact (neg_neg (L x.val)).symm
  have m (x : D.centered) (z : ℝ) (n : x ≠ 0) (u : D.negateOn s x = (z:ℂ) • x) :
      γ ≤ z := g x.val z (fun e => n (Subtype.ext e)) x.property (p x z u)
  have q (x : D.centered) (z : ℝ) (u : D.negateOn s x = (z:ℂ) • x) :
      D.evolveOn s t x = (exp (-z*t):ℂ) • x := by
    apply Subtype.ext
    change flow L t x.val = (exp (-z*t):ℂ) • x.val
    rw [flow_mode L (p x z u),Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      neg_mul,neg_mul,mul_comm]
  obtain ⟨a,b⟩ := Spectral.estimates D.innerCore (D.negateOn s) (D.evolveOn s t) h m ht q
  refine ⟨fun A hA => a ⟨A,hA⟩,fun A B hA hB => ?_⟩
  exact (b ⟨A,hA⟩ ⟨B,hB⟩).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (D.form_self_bound A) (D.form_self_bound B) (sqrt_nonneg _) (norm_nonneg _))
      (exp_nonneg _))

variable {d : ℕ} {S : Sample d}

lemma Sample.reversible (S : Sample d) (A B : Op S.Space) :
    S.energy.form A (S.sampler B) = S.energy.form (S.sampler A) B := by
  rw [Energy.form,Energy.form,S.detailed_balance]

theorem GapAt.poincare (g : GapAt S.sampler S.target γ)
    (A : Op S.Space) (h : S.target.mean A = 0) :
    γ * (S.energy.form A A).re ≤ (S.energy.form A (-S.sampler A)).re :=
  (GapAt.estimates (D := S.energy) g S.stationary S.reversible (le_refl 0)).1 A h

theorem GapAt.kms_decay (g : GapAt S.sampler S.target γ) (ht : 0 ≤ t)
    (A B : Op S.Space) (h : S.target.mean A = 0) (k : S.target.mean B = 0) :
    ‖S.energy.form A (flow S.sampler t B)‖ ≤ exp (-γ*t) * (‖A‖ * ‖B‖) :=
  (GapAt.estimates (D := S.energy) g S.stationary S.reversible ht).2 A B h k

end Gibbs
