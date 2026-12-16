import Gibbs.PatchTest.Budget
import Gibbs.Sweep.Budget

/-! # Fix the patch radius before choosing the sample or the exterior -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.PatchTest
open Sweep CkgGap Contraction Recovery Separation Response
variable {R r s ℓ a : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ : ℝ} {x y z : Site 2} {ρ σ : State (Bits Λ)}

open Transport Potential

lemma cheap (u : Gibbs.Bounds F R J) (k : Clusters F) (a : ℕ) (v : 0 < ε) :
    ∃ (ℓ : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ H ∈ F, ∀ I : Region 2, I.Nonempty → Small I (a*r) →
      ∀ E : Exterior H.sites (hood H.sites I (buffer R*r)),
      ∑ x ∈ level H.sites I R r r, discrepancy ℓ (changed H E) H.target x ≤ θ*r^2 →
      Paid H I r ε E := by
  have m := area_pos a R
  obtain ⟨τ,p,l,j⟩ := accuracy R u.nonneg m v
  obtain ⟨η,δ,z,o,y⟩ := Screen.criterion u k p
  obtain ⟨q,θ,g⟩ := allow R m p z o
  obtain ⟨w,f,-,c⟩ := blocks R a u.nonneg g.small
  obtain ⟨b,N,-,-,d⟩ := y (factor R w)
  obtain ⟨L,t⟩ := packing R w b N g.frac
  obtain ⟨M,u₁⟩ := exists_nat_gt (2/(ε/2))
  let ℓ := Screen.radius (factor R w) b L
  refine ⟨ℓ,θ,g.small,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,eventually_ge_atTop w,
    eventually_ge_atTop L,eventually_ge_atTop ℓ] with r s r₁ w₁ l₁ e₁ H v' I n b' E h
  obtain ⟨U,V,D,i,v,y,h,d'⟩ :=
    cut t g c f z o l (u.range H v') (u.incident H v') r₁ w₁ l₁ e₁ n b' E h
  obtain ⟨σ,q,c⟩ := d v' v hood_sub y
  refine ⟨σ,q.smaller (annulus_sub.trans i),?_⟩
  have x := (c.trans (price_bound u.nonneg p.le h d')).trans
    (mul_le_mul_of_nonneg_right j (Nat.cast_nonneg r))
  have j' := (div_le_iff₀' (by positivity : 0 < ε/2)).mp (u₁.le.trans (Nat.cast_le.mpr s))
  linarith only [x,j']

theorem single (u : Gibbs.Bounds F R J) (k : Clusters F) (a : ℕ) (v : 0 < ε) :
    ∃ (ℓ : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ H ∈ F, ∀ (I : Region 2) (i : I ⊆ H.sites), I.Nonempty → Small I (a*r) →
      ∀ E : Exterior H.sites (hood H.sites I (buffer R*r)),
      ∑ x ∈ level H.sites I R r r, discrepancy ℓ (changed H E) H.target x ≤ θ*r^2 →
      trNorm ((reduce i (changed H E)).mat - (reduce i H.target).mat) ≤ ε := by
  obtain ⟨β,p,f⟩ := pointwise u k a v
  obtain ⟨ℓ,θ,q,g⟩ := cheap u k a p
  refine ⟨ℓ,θ,q,?_⟩
  filter_upwards [f,g] with r f' g' H m I i n s E e
  exact f' H m I i n s _ (Nat.mul_le_mul_right r (buffer_ge R)) E (g' H m I n s E e)

end Gibbs.PatchTest
