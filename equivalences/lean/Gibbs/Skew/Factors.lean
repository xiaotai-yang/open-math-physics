import Gibbs.Skew.Cancellation

/-! # The one-site failures and the coefficients kill the vacuum -/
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

lemma single (v : Vacuum D) (p : ℕ) (i : Λ) :
    Tiny D i.val p 1 (miss v Λ {i.val}) ∧
      miss v Λ {i.val} * (v.state Λ).mat = 0 := by
  have h : {i.val} ⊆ Λ := singleton_subset_iff.mpr i.property
  refine ⟨⟨(miss_proj _ _ _).bound,?_⟩,?_⟩
  · intro n _
    have b : {i.val} ⊆ Direct.each Λ (2*n) i.val :=
      singleton_subset_iff.mpr (Direct.in_each.mpr ⟨i.property,near_self _ _⟩)
    exact ⟨_,(miss_local v h).up b hood_sub,by rw [sub_self,norm_zero,zero_mul];exact zero_le_one⟩
  rw [←pass_whole]
  exact pass_miss v Λ h

def factorCost (p q : ℕ) (a : ℝ) := Nearest.factor (p+q)*a

lemma factors (h : Tiny D x (p+q) a A)
    (z : A * (v.state Λ).mat = 0) (t : Aᴴ * (v.state Λ).mat = 0) :
    ∃ M N : Λ → Op (D.V Λ),
      A = ∑ y, (M y)ᴴ*N y ∧
      ∀ y, Tiny D x p (factorCost p q a * w q x y.val) (M y) ∧
        M y * (v.state Λ).mat = 0 ∧
        Tiny D y.val p 1 (N y) ∧ N y * (v.state Λ).mat = 0 := by
  obtain ⟨M,r,e⟩ := Smear.twice h z t
  refine ⟨fun y => (M y)ᴴ,fun y => miss v Λ {y.val},?_,
    fun y => ⟨Moment.star (r y).1,(r y).2,single v p y⟩⟩
  simpa only [conjTranspose_conjTranspose] using e

end Gibbs.Skew
