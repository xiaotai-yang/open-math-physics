import Magnets.Replica.Sites

/-! # Transfer the pure-state bound to a mixed physical Gibbs state -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Replica
open scoped Kronecker
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

lemma in_copy (h : S ⊆ Λ) : copy S ⊆ twice Λ := by
  intro u e
  obtain ⟨x,w,rfl⟩ := mem_image.mp e
  exact inl_mem_disjSum.mpr (h w)

lemma copy_cases {x : twice Λ} (h : x.val ∈ copy S) :
    ∃ i : Λ, i.val ∈ S ∧ x = first i := by
  obtain ⟨u,m,z⟩ := mem_image.mp h
  have n := x.property
  rw [← z] at n
  exact ⟨⟨u,inl_mem_disjSum.mp n⟩,m,Subtype.ext z.symm⟩

lemma size (S : Finset ι) : (copy S).card = S.card :=
  card_image_of_injective _ Sum.inl_injective

lemma bond_first (ρ : State (Bits Λ)) (s : ι → ℝ) (x y : Λ) :
    bond (polar s) (double ρ) (first x) (first y) = bond s ρ x y := by
  have e (i : Λ) : J (first i) = onFactor (split Λ) (J i) := by
    rw [J,J,map_mul,σZ,σX,σX,σZ,onsite,onsite,physical,physical]
    rfl
  rw [bond,bond,e,e,← map_mul,double_mean]
  rfl

lemma cov_first (ρ : State (Bits Λ)) (A B : Op (Bits Λ)) :
    covariance (double ρ) (onFactor (split Λ) A) (onFactor (split Λ) B) =
      covariance ρ A B := by
  rw [covariance,← map_mul,double_mean,double_mean,double_mean,covariance]

theorem transfer (p : Network s (ρ.eval sqrt))
    (q : Disjoint S T) (l : S ⊆ Λ) (m : T ⊆ Λ) (i : S.Nonempty) (j : T.Nonempty)
    (a : Supported S A) (g : Supported T G) (w : 0 < t)
    (v : ∀ x y : Λ, x.val ∈ S → y.val ∈ T → bond s ρ x y ≤ 4*t^4) :
    ‖covariance ρ A G‖ ≤ 296*S.card*T.card*t*‖A‖*‖G‖ := by
  have z : Disjoint (copy S) (copy T) := (disjoint_image Sum.inl_injective).mpr q
  have h := regions (branch p) z (in_copy l) (in_copy m) (i.image _) (j.image _)
    (support a) (support g) w (by
      intro x y u f
      obtain ⟨x,b,rfl⟩ := copy_cases u
      obtain ⟨y,c,rfl⟩ := copy_cases f
      rw [bond_first]
      exact v x y b c)
  rw [cov_first,size,size] at h
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (embed_norm _ _) (by positivity))
    (embed_norm _ _) (norm_nonneg _) (by positivity))

end Magnets.Lee.Replica
