import Gibbs.Front.Delayed

/-! # An exponentially small tail for the generator after any number of averages -/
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

lemma aggregate (_g : Series Y a (items Λ N)) (t : 0 ≤ T) (c : 0 ≤ C)
    (h : I.Nonempty) (s : S ⊆ Λ) (A : Op μ)
    (test_bound : ∀ p ∈ items Λ N, ‖test Y p A‖ ≤ 2^n * (16*weight b h p))
    (l : ∑ p ∈ items S N, weight b h p ≤ L * I.card * exp (-(b/2)*r)) :
    ‖ham T (total Y C (items S N)) A‖ ≤ 2^n*(16*(T*C)*L * I.card * exp (-(b/2)*r)) := by
  apply (variation_bound Y t c _ _).trans
  have k (p) (hp : p ∈ items S N) := test_bound p
    (mem_product.mpr ⟨s (mem_product.mp hp).1,(mem_product.mp hp).2⟩)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum k) (mul_nonneg t c)).trans
  rw [←mul_sum,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 16))
      (by positivity : (0:ℝ) ≤ 2^n)) (mul_nonneg t c)).trans
  exact le_of_eq (by ring)

def Tail (d : ℕ) (a C T L b : ℝ) : Prop :=
  ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {Λ I S : Region d} {N : ℕ}
    {Y : Index d → Op μ} {A K : Op μ},
    Series Y a (items Λ N) → (gK : K.IsHermitian) → K = total Y C (items Λ N) →
    ∀ (h : I.Nonempty), LocalStart Y (items Λ N) h A → S ⊆ Λ →
    ∀ (r : ℕ), (∀ x ∈ S, r ≤ radius h x) → ∀ (n : ℕ),
    ‖ham T (total Y C (items S N)) (run gK T A n)‖ ≤ 2^n*(L * I.card * exp (-b*r))

theorem outside (d : ℕ) (j : 0 < a) (t : 0 < T) (c : 0 < C) :
    ∃ L b : ℝ, 0 < L ∧ 0 < b ∧ Tail d a C T L b := by
  obtain ⟨D,z,e⟩ := expenses d j
  let b := reduce a (2*(T*C)*D)
  have y : 0 < b := (reduced j (by positivity : 0 ≤ 2*(T*C)*D)).1
  obtain ⟨L,w,f⟩ := sum_tail d y
  refine ⟨16*(T*C)*L,b/2,by positivity,by positivity,?_⟩
  intro μ _ _ Λ I S N Y A K g gK E h l s r u n
  exact aggregate g t.le c.le h s _ (g.delayed j t.le c.le z (e Λ N) l gK E n)
    (f h S N r u)

end Gibbs.Front
