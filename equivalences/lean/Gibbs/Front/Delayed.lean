import Gibbs.Front.Dilation

/-! # Averaging only doubles the spatial error at each step -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {p q : Index d} {V : Finset (Index d)} {Y : Index d → Op μ}
open scoped Classical

lemma Series.delayed (g : Series Y a V) (j : 0 < a) (t : 0 ≤ T) (c : 0 ≤ C)
    (z : 0 < D) (e : ∀ x, ∑ q ∈ V, cost a x q ≤ D) (l : LocalStart Y V h A)
    (gK : K.IsHermitian) (E : K = total Y C V) (n : ℕ) (p : Index d) (ip : p ∈ V) :
    ‖test Y p (run gK T A n)‖ ≤ 2^n * (16*weight (reduce a (2*(T*C)*D)) h p) := by
  refine Slow.applied gK ?_ n
  subst K
  intro u y
  refine speed_cut j (by positivity) h p y (g.speed j t c z e l y p ip) ?_
  apply (g.norm ip _).trans
  apply (mul_le_mul_of_nonneg_left ((contract gK T u A).trans l.1) (by positivity)).trans
  exact le_of_eq (by ring)

lemma sum_tail (d : ℕ) (k : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ ∀ {I : Region d} (h : I.Nonempty) (Λ : Region d)
      (N r : ℕ), (∀ x ∈ Λ, r ≤ radius h x) →
      ∑ p ∈ items Λ N, weight b h p ≤ L * I.card * exp (-(b/2)*r) := by
  obtain ⟨C,y,s⟩ := geometric d (show 0 < 3*b by positivity)
  obtain ⟨D,z,l⟩ := decay_tail d k
  refine ⟨C*D,mul_pos y z,fun {I} h Λ N r e => ?_⟩
  rw [items,sum_product,mul_assoc C D,mul_assoc C]
  apply le_trans _ (mul_le_mul_of_nonneg_left (l h Λ r e) y.le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [weight,←sum_mul]
  exact mul_le_mul_of_nonneg_right (s _) (decay_pos _ _ _).le

end Gibbs.Front
