import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A scalar proof of the Pinsker constant

The factor `x+2` makes the second derivative a single elementary log inequality.
-/
noncomputable section
open Set Real
namespace Gibbs

lemma mono_of_deriv {f g : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ x ∈ s, HasDerivAt f (g x) x) (h' : ∀ x ∈ s, 0 ≤ g x) : MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) hs
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h' x (interior_subset hx))

lemma tangent_min {f g : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ x ∈ s, HasDerivAt f (g x) x) (hg : MonotoneOn g s)
    {x a : ℝ} (ha : a ∈ s) (hz : g a = 0) (hx : x ∈ s) : f a ≤ f x := by
  rcases le_total a x with e|e
  · have k : MonotoneOn f (s ∩ Ici a) := by
      apply mono_of_deriv (g := g) (hs.inter (convex_Ici _)) (fun y hy => h y hy.1)
      intro y hy
      exact hz.symm.le.trans (hg ha hy.1 hy.2)
    exact k ⟨ha, mem_Ici.mpr (le_refl a)⟩ ⟨hx, e⟩ e
  · have k : AntitoneOn f (s ∩ Iic a) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (hs.inter (convex_Iic _))
      · exact fun y hy => (h y hy.1).continuousAt.continuousWithinAt
      · exact fun y hy => (h y (interior_subset hy).1).hasDerivWithinAt
      · intro y hy
        exact (hg (interior_subset hy).1 ha (interior_subset hy).2).trans_eq hz
    exact k ⟨hx, e⟩ ⟨ha, mem_Iic.mpr (le_refl a)⟩ e

lemma entropy_scalar_one {t : ℝ} (ht : 0 < t) :
    3 * (t - 1)^2 ≤ 2 * (t + 2) * (t * log t - t + 1) := by
  let f := fun x : ℝ => 2 * (x+2) * (x * log x - x + 1) - 3 * (x-1)^2
  let g := fun x : ℝ => 4 * (x+1) * log x - 8 * (x-1)
  have hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (g x) x := by
    intro x hx
    have ne : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have d := hasDerivAt_id' x
    have l := hasDerivAt_log ne
    have k := (((d.add_const 2).const_mul 2).mul (((d.mul l).sub d).add_const 1)).sub
      (((d.sub_const 1).pow 2).const_mul 3)
    convert k using 1
    simp only [g, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hg : MonotoneOn g (Ioi 0) := by
    apply mono_of_deriv (g := fun x => 4 * (log x + x⁻¹ - 1)) (convex_Ioi (0:ℝ))
    · intro x hx
      have ne := (mem_Ioi.mp hx).ne'
      have d := hasDerivAt_id' x
      have l := hasDerivAt_log ne
      convert (((d.add_const 1).const_mul 4).mul l).sub
        ((d.sub_const 1).const_mul 8) using 1
      field_simp
      ring
    · intro x hx
      linarith [one_sub_inv_le_log_of_pos (mem_Ioi.mp hx)]
  have h := tangent_min (convex_Ioi _) hf hg (show (1:ℝ) ∈ Ioi 0 by simp)
    (by simp [g]) (mem_Ioi.mpr ht)
  simpa [f, sub_nonneg] using h

theorem entropy_scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (p - q)^2 ≤ (p * (log p - log q) - p + q) * (2/3 * (p + 2*q)) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    nlinarith [sq_nonneg q]
  have a := entropy_scalar_one (div_pos h hq)
  rw [log_div h.ne' hq.ne'] at a
  field_simp at a
  linarith

end Gibbs
