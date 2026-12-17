import Magnets.Replica.Range
import Magnets.Spin.Model

/-!
# Uniform clustering for inhomogeneous unfrustrated Heisenberg boxes

The bound includes arbitrary missing edges, site labels and noncommuting
observables. Both strengths and temperature enter through the common bound
on dimensionless exchange coefficients.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee

open Ward
variable {R : ℕ} {J β : ℝ} {H : Sample 2}

lemma field_off {d : ℕ} (Λ : Region d) : field Λ 0 = 0 := by
  simp [field,Assembly.make,transverse,Assembly.single]

theorem aligned (p : 0 ≤ β) (k : 0 ≤ J) (h : H ∈ unfrustrated 2 R β J) :
    ∃ (E : Finset (Edge 2)) (j : Edge 2 → ℝ) (s : Site 2 → ℝ),
      Aligned H.energy R (β*J/4) E j s := by
  obtain ⟨Λ,q,E,s,a,u,b,c,d,rfl⟩ := h
  let j := fun e => β*signed s a e/4
  have z (e : Edge 2) (t : e ∈ E) : |j e| = β*a e/4 := by
    rw [show j e = _ from rfl,abs_div,abs_mul,signed_abs s (d e t).1,abs_of_nonneg p,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine ⟨E,j,Magnets.sign s,⟨by positivity,u,b,?_,?_⟩,?_,?_,?_⟩
  · intro e t
    rw [z e t]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (d e t).2 p) (by norm_num)
  · rw [Sample.energy_mat]
    change total Λ (exchange E (uniformBond j) + field Λ 0) = _
    rw [field_off,add_zero]
    rfl
  · intro i
    unfold UnitSign Magnets.sign
    split <;> norm_num
  · intro e t m
    exact c e t (by rw [show e.swap = e from Prod.ext m.symm m];exact t)
  · intro e t
    rw [z e t]
    unfold j signed
    ring

theorem clusters (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) :
    Clusters (unfrustrated 2 R β J) := by
  obtain ⟨α,h,w⟩ := exponential R (show 0 ≤ β*J/4 by positivity)
  refine ⟨296,α/4,by norm_num,by positivity,?_⟩
  intro H u S T l m i q n f A B
  obtain ⟨E,j,s,a⟩ := aligned p k u
  exact a.clusters h (w a) l m i q f A B

end Magnets.Lee
