import Gibbs.Direct.Applications

/-! # Tests with an unrestricted spectator register -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}

lemma full (D : Layout d) (X : Op (D.V Λ)) : Local D (Subset.refl Λ) X :=
  ⟨X,incl_self D X⟩

lemma identity (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (i : I ⊆ Λ) : Placed D f i 1 := by
  rw [←map_one f]
  exact placed f ⟨1,map_one _⟩

lemma times (p : Placed D f i A) (q : Placed D f i B) : Placed D f i (A*B) := by
  induction p with
  | term a b =>
    induction q with
    | term c e =>
      rename_i X Y Z W
      rw [Matrix.mul_assoc,←Matrix.mul_assoc Y,(b _).eq,
        Matrix.mul_assoc,←Matrix.mul_assoc,←map_mul]
      exact .term (a.mul c) (b.mul e)
    | add _ _ h k => rw [Matrix.mul_add]; exact .add h k
  | add _ _ h k => rw [Matrix.add_mul]; exact .add h k

lemma join (p : Placed D f i A) (q : Placed D f j B) :
    Placed D f (union_subset i j) (A*B) :=
  times (p.up subset_union_left _) (q.up subset_union_right _)

lemma idle (p : Placed D f (empty_subset Λ) A) : Fixed f A :=
  fun X => (p.idle (full D X) (by simp)).symm

end Gibbs.LocalTest
