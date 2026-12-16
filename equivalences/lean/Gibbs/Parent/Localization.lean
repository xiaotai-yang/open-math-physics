import Gibbs.Parent.Padding

/-! # Exponential locality of the exact patch energy in the doubled system -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

lemma Movement.locate (l : Movement d R J K) (y : 0 < K) (j : 0 ≤ J)
    (h : RangeOn M.sites M.D R) (g : Incident M.sites M.D J)
    (x : M.sites) (v : x.val ∈ I) (n : ℕ) :
    ∃ A : Op (Bits M.sites × Bits M.sites), Local (Layout.data d) (hood_sub : hood M.sites I n ⊆ M.sites) A ∧
      ‖A-termAt M.energy x‖ ≤ pad d R J K * exp (-radiusRate d R J*n) := by
  rcases le_total n (2*R) with p|p
  · refine ⟨0,⟨0,map_zero _⟩,?_⟩
    rw [zero_sub,norm_neg]
    exact (termAt_norm M.energy_mat h g j x).trans (pad_small d J y p)
  obtain ⟨m,e⟩ : ∃ m, n = m+R+R := ⟨n-2*R,by omega⟩
  subst n
  let S := hood M.sites I (m+R+R)
  have i : S ⊆ M.sites := hood_sub
  have p₁ : x.val ∈ S := mem_hood.mpr ⟨x.property,x.val,v,near_self _ _⟩
  let z : S := ⟨x.val,p₁⟩
  exact ⟨sites i (termAt (M.piece i) z),⟨_,rfl⟩,
    (l.site y j h g i z (seed_cover x v _)).trans (pad_large d R J K m)⟩

def Localized (M : Sample d) (I : Region d) (C c : ℝ) : Prop :=
  ‖region M.energy I‖ ≤ I.card * C ∧ ∀ n : ℕ,
    ∃ A : Op (Bits M.sites × Bits M.sites), Local (Layout.data d) (hood_sub : hood M.sites I n ⊆ M.sites) A ∧
      ‖A-region M.energy I‖ ≤ I.card * (C * exp (-c*n))

theorem localization (d R : ℕ) (j : 0 ≤ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ M : Sample d,
      RangeOn M.sites M.D R → Incident M.sites M.D J →
        ∀ I : Region d, Localized M I C c := by
  obtain ⟨K,y,l⟩ := movement d R j
  have p := pad_nonneg d R J y
  have z := bound_nonneg d R J
  let C := bound d R J + pad d R J K + 1
  have b : 0 < C := by unfold C;positivity
  refine ⟨C,radiusRate d R J,b,radiusRate_pos _ _ _,?_⟩
  intro M h g I
  constructor
  · exact (region_norm M.energy_mat h g j I).trans
      (mul_le_mul_of_nonneg_left (by unfold C;linarith) (Nat.cast_nonneg _))
  intro n
  obtain ⟨A,r,k⟩ := approximate_sum (Layout.data d)
    (hood_sub : hood M.sites I n ⊆ M.sites) (terms M.sites I)
    (termAt M.energy) (mul_nonneg p (exp_nonneg _))
      (fun x hx => l.locate y j h g x (mem_filter.mp hx).2 n)
  refine ⟨A,r,?_⟩
  rw [region_eq]
  exact k.trans (mul_le_mul (Nat.cast_le.mpr (terms_card _ _))
    (mul_le_mul_of_nonneg_right (by unfold C;linarith) (exp_nonneg _))
    (by positivity) (Nat.cast_nonneg _))

end Parent
end Gibbs
