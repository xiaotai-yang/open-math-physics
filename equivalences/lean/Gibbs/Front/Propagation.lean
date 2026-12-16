import Gibbs.Front.Separation

/-! # A uniform weighted bound on the comparison defect -/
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

lemma variation_bound (Y : Index d → Op μ) (t : 0 ≤ T) (c : 0 ≤ C)
    (V : Finset (Index d)) (A : Op μ) :
    ‖ham T (total Y C V) A‖ ≤ T*C * ∑ p ∈ V, ‖test Y p A‖ := by
  rw [variation,mul_sum]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun p _ => by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t c)]

lemma Series.defect_bound (g : Series Y a V) (j : 0 < a) (t : 0 ≤ T) (c : 0 ≤ C)
    (h : I.Nonempty) (e : ∀ x, ∑ q ∈ V, cost a x q ≤ D)
    (A : Op μ) (u : ℝ) (b : 0 ≤ u)
    (l : ∀ q ∈ V, ‖test Y q A‖ ≤ u * weight a h q) (p : Index d) (ip : p ∈ V) :
    ‖defect (ham T (total Y C V)) (ham T (outer Y C V p)) (test Y p) A‖ ≤
      2*(T*C)*D*u*weight a h p := by
  let Z := V.filter (touches p)
  have s : ∑ q ∈ Z, cost a p.1 q ≤ D :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => expense a p.1 q)).trans (e p.1)
  rw [g.cancel ip]
  apply (g.norm ip _).trans
  apply (mul_le_mul_of_nonneg_left (variation_bound Y t c Z A) (by positivity)).trans
  have w := pos a h p
  rw [show 2*(T*C)*D*u*weight a h p = 2*(T*C)*u*weight a h p*D by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left s (by positivity))
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨iq,r⟩ := mem_filter.mp hq
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l q iq)
    (mul_nonneg t c)) (by positivity)).trans
  calc
    _ = 2*(T*C)*u * (exp (-(5*a)*p.2)*weight a h q) := by ring
    _ ≤ _ := by rw [mul_assoc (2*(T*C)*u)]; exact mul_le_mul_of_nonneg_left
                   (spread j h r) (by positivity)

end Gibbs.Front
