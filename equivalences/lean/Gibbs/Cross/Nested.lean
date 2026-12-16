import Gibbs.Cross.Difference

/-! # Uniform comparison on two nested open regions of a given sample -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}

lemma nested (m : Movement d R J K) (h : RangeOn M.sites M.D R)
    (g : Incident M.sites M.D J) (l : T ⊆ S) (i : S ⊆ M.sites)
    (x : T) (σ : Axis) (k : hood M.sites {x.val} (s+R+R) ⊆ T) :
    Parent.Orbit (localOp l) (M.piece (l.trans i)) (onsite T (x,σ)) (M.piece i)
      (onsite S (⟨x.val,l x.property⟩,σ)) (K*exp (-radiusRate d R J*s)) := by
  rw [←push_letter l x σ]
  apply m x σ s (M.herm.restrict (l.trans i)) (h.restrict (l.trans i))
    (g.restrict (l.trans i)) (M.piece_mat _)
  have u : hood S {x.val} (s+R+R) ⊆ T := by
    intro y p
    have v := mem_hood.mp p
    exact k (mem_hood.mpr ⟨i v.1,v.2⟩)
  have w : hood T {x.val} (s+R) ⊆ hood S {x.val} (s+R) := by
    intro y p
    have v := mem_hood.mp p
    exact mem_hood.mpr ⟨l v.1,v.2⟩
  rw [M.piece_mat]
  intro A
  have a := (agrees_cut (s := s+R) (h.restrict i) l u).restrict w A
  simp only [id_embed] at a
  rw [localOp_trans,←neg_sub]
  exact a.neg_left

def leak (d R : ℕ) (J K : ℝ) (s : ℕ) :=
  Parent.multiplier * (K * exp (-radiusRate d R J*s))

lemma leak_nonneg (d R : ℕ) (J : ℝ) (k : 0 < K) (s : ℕ) : 0 ≤ leak d R J K s :=
  mul_nonneg Parent.multiplier_pos.le (by positivity)

end Gibbs.Cross
