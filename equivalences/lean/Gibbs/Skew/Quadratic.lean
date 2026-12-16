import Gibbs.Skew.Terms

/-! # The first-order estimate implies a quadratic skew estimate -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Rotation Nearest Detector
variable {d n p q k s r : ℕ} {Λ I : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L R W : Op (D.V Λ)}
  {a b c C δ ε u m : ℝ} {G : Layout d}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ]
  {P Q : Matrix μ κ ℂ} {M : Op μ} {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {i : Λ}

theorem quadratic (g : Bound D f R M P Q i.val p q b)
    (j : M.IsHermitian) (t : W ∈ unitary _) (e : act W (v.state Λ).mat = R)
    (n : Aᴴ = -A) (m : A*R = 0)
    (h : Tiny D i.val (p+(q+step d)) a (back W A))
    (s : ∀ {y : Site d} {b : ℝ} {Z : Op (D.V Λ)},
      Tiny D y p b Z → Tiny D y p (b*c) (act W Z)) :
    2*|pair (f A*P) Q| ≤ fee d p q a c * b^2 * budget d := by
  obtain ⟨L,B,k,r⟩ := carry t n (v:=v) (by rw [e,m]) h s
  rw [e] at r
  have h₁ : (f A)ᴴ = -f A := by rw [←embed_star,n,map_neg]
  have h₂ : f A = ∑ y, (f (L y))ᴴ * f (B y) := by simp only [k,map_sum,map_mul,embed_star]
  apply (cancellation j h₁ (fun y => f (L y)) (fun y => f (B y)) h₂ P Q).trans
  have l := mul_nonneg (fee_nn d p q (Moment.nonneg h) c) (sq_nonneg b)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Weight.row Λ i.val) l)
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨v,o,l,z⟩ := r y
  exact term g y v o l z

end Gibbs.Skew
