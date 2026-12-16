import Gibbs.Double.Cost

/-!
# Two uniform consequences on the doubled lattice

A weak spatial estimate on the physical state controls the canonical
purification under exterior changes. It also gives a product estimate
with the whole doubled exterior, with both actual factors retained.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery Remote Double

variable {d R : ℕ} {J : ℝ} {F : Family d}

def DoubleAt (F : Family d) (a k s : ℕ) (δ : ℝ) : Prop :=
  ∀ H ∈ F, ∀ I (i : I ⊆ H.sites), I.Nonempty → Small I (a*s) →
    ∀ r : ℕ, 6*s ≤ r → r ≤ k*s →
      insensitive H i r δ ∧ product H i r δ

lemma DoubleAt.relax {a k s : ℕ} {δ ε : ℝ} (z : DoubleAt F a k s δ) (p : δ ≤ ε) :
    DoubleAt F a k s ε := by
  intro H v I i x y r u w
  obtain ⟨h,k⟩ := z H v I i x y r u w
  exact ⟨insensitive_relax i h p,product_relax i k p⟩

theorem Bounds.double (b : Bounds F R J) (a k : ℕ) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → BoundaryAt G (a+12) s δ →
      DoubleAt G a k s (18*sqrt δ + D*exp (-c*s)) := by
  obtain ⟨K,m,pk,pm,key⟩ := both_cuts b a k
  obtain ⟨L,n,pl,pn,far⟩ := b.remote (a+2)
  let c := min m (n/2)
  refine ⟨3*K+6*sqrt L,c,by positivity,lt_min pm (by positivity),?_⟩
  intro G sub s g δ p h H v I i x y r u w
  have a₁ : Small (hood H.sites I s) ((a+2)*s) := by
    have q := small_hood y H.sites s
    rw [show (a+2)*s = s + a*s + s by ring]
    exact q
  have x₁ := x.mono (sub_hood (r := s) i)
  have d₁ := far G sub s g δ p h H v hood_sub x₁ a₁ hood_sub (Subset.refl _)
    (Exterior.none _ _ 0)
  have d₂ := h H v _ hood_sub x₁ (fun _ a _ b =>
    (a₁ _ a _ b).mono (Nat.mul_le_mul_right s (by omega)))
  obtain ⟨c₁,c₂⟩ := key H (sub v) s r w i x y
  have e := exp_weaken (min_le_left m (n/2)) (Nat.cast_nonneg s)
  have f := exp_weaken (min_le_right m (n/2)) (Nat.cast_nonneg s)
  have t := mul_le_mul_of_nonneg_left e pk.le
  have o := mul_le_mul_of_nonneg_left f (sqrt_nonneg L)
  have z : 0 ≤ sqrt L * exp (-c*s) := by positivity
  have z' : 0 ≤ K * exp (-c*s) := by positivity
  constructor
  · apply insensitive_relax i (local_copy b (sub v) i x (by omega) d₂)
    linarith [sqrt_nonneg δ]
  · apply product_relax i (to_product b (sub v) i x u (by positivity) d₁)
    linarith [sqrt_error p pl.le s (c := n)]

end Gibbs
