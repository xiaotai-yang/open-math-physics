import Magnets.Release.Cost

/-!
# Transfer a successful test back across one measurement

The bound retains the outcome probability on both sides. We never pay
a uniform inverse of a conditional probability.
-/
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

def Tests (s : ι → ℝ) (Λ S T : Finset ι) (c d : ℝ) : Prop :=
  ∀ i : Λ, i.val ∈ S → ∀ ρ : State (Bits Λ), Branch s ρ →
    ∀ G, Supported T G → ‖G‖ ≤ 1 → ‖covariance ρ (σZ i) G‖ ≤ fee s ρ i T c d

lemma Tests.restrict (h : Tests s Λ S T c d) (e : U ⊆ S) : Tests s Λ U T c d :=
  fun i u => h i (e u)

lemma Outcome.failure (h : Outcome s ρ p i σ) (u : i.val ∉ T) (k : Supported T P) :
    prob ρ (p.test i) * (1-prob ρ P) ≤
      prob ρ (p.test i) * (1-prob σ P) + ‖covariance ρ (p.test i) P‖ := by
  have e : (covariance ρ (p.test i) P).re =
      prob ρ (p.test i)*prob σ P - prob ρ (p.test i)*prob ρ P := by
    rw [covariance,← h.mean _ (p.commutes k u),← prob_cast ρ (p.proj i).herm]
    simp only [prob,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  linarith only [e,Complex.re_le_norm (covariance ρ (p.test i) P)]

def Vertical (p : Compass) := p = Compass.vertical ∨ p = Compass.vertical.flip

lemma Vertical.half (h : Vertical p) (i : Λ) (ρ : State (Bits Λ)) (G : Op (Bits Λ)) :
    ‖covariance ρ (p.test i) G‖ = ‖covariance ρ (σZ i) G‖ / 2 := by
  rcases h with rfl | rfl
  · exact vertical_cov _ _ _
  rw [flipped_cov,norm_neg,vertical_cov]

lemma Outcome.transfer (h : Outcome s ρ p i σ) (v : Vertical p) (a : Branch s ρ)
    (k : Tests s Λ S T c d) (e : i.val ∈ S) (u : i.val ∉ T)
    (l : 0 < prob ρ (p.test i))
    (f : prob ρ (p.test i)*r + fee s ρ i T c d / 2 ≤ prob ρ (p.test i)*t)
    (b : Success σ T r) : Success ρ T t := by
  obtain ⟨P,q,j⟩ := b
  refine ⟨P,q,le_of_mul_le_mul_left ?_ l⟩
  apply (h.failure u q.support).trans
  rw [v.half]
  exact (add_le_add (mul_le_mul_of_nonneg_left j l.le)
    (div_le_div_of_nonneg_right (k i e ρ a P q.support q.bound) (by norm_num))).trans f

lemma Outcome.freeze (h : Outcome s ρ p i σ) (l : 0 < prob ρ (p.test i))
    (e : Frozen ρ S) (u : T ⊆ Insert.insert i.val S) : Frozen σ T := by
  intro j y
  rcases mem_insert.mp (u y) with a | a
  · rw [show j = i from Subtype.ext a];exact h.lock l
  by_cases w : j = i
  · rw [w];exact h.lock l
  exact h.keep j w (e _ a)

end Magnets.Lee
