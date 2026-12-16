import Gibbs.Double.Exterior

/-! # A large exterior is cheap because its complement is small -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {M : Region d}

lemma exterior_disjoint (i : I ⊆ Λ) (r : ℕ) : Disjoint I (Λ \ hood Λ I r) :=
  Disjoint.mono_left (sub_hood i) sdiff_disjoint.symm

def product (H : Sample d) (i : I ⊆ H.sites) (r : ℕ) (δ : ℝ) : Prop :=
  let t : H.sites \ hood H.sites I r ⊆ H.sites := sdiff_subset
  Within (paired H.target (separated i t (exterior_disjoint i r)))
    ((doubled H.target (localOp i)).prod (doubled H.target (localOp t))) δ

lemma separated_window {a : ℕ} (k : a+s ≤ r) :
    hood Λ (I ∪ (Λ \ hood Λ I r)) s ⊆ hood Λ I s ∪ (Λ \ hood Λ I a) := by
  intro x h
  obtain ⟨u,y,p,w⟩ := mem_hood.mp h
  rcases mem_union.mp p with l | l
  · exact mem_union_left _ (mem_hood.mpr ⟨u,y,l,w⟩)
  apply mem_union_right
  refine mem_sdiff.mpr ⟨u,fun e => (mem_sdiff.mp l).2 ?_⟩
  obtain ⟨_,z,t,g⟩ := mem_hood.mp e
  exact mem_hood.mpr ⟨(mem_sdiff.mp l).1,z,t,(g.trans w.symm).mono k⟩

lemma shell_apart : Disjoint (hood Λ (hood Λ I s) (4*s)) (Λ \ hood Λ I (5*s)) :=
  Disjoint.mono_left (double_hood (by omega)) sdiff_disjoint.symm

lemma outside_in (w : 6*s ≤ r) : Λ \ hood Λ I r ⊆ Λ \ hood Λ I (5*s) := by
  intro x h
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2
    (hood_mono (by omega : 5*s ≤ r) k)⟩

lemma to_product (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ H.sites) (x : I.Nonempty)
    (w : 6*s ≤ r) (p : 0 ≤ δ)
    (k : DistantProduct H (Exterior.none _ H.sites 0)
      (hood_sub : hood H.sites I s ⊆ H.sites) (hood H.sites (hood H.sites I s) (4*s)) δ) :
    product H i r (3*(cost H (I ∪ (H.sites \ hood H.sites I r)) R J s + 2*sqrt δ)) := by
  have x₁ : hood H.sites I s ⊆ hood H.sites (hood H.sites I s) (4*s) := sub_hood hood_sub
  have d := actual k p sdiff_subset x₁ shell_apart
  exact joint_decoupling b v (sub_hood i) (outside_in w) hood_sub sdiff_subset
    (shell_apart.mono_left x₁) x (separated_window (by omega)) d

lemma complement_size (_i : I ⊆ Λ) (r : ℕ) :
    Λ \ (I ∪ (Λ \ hood Λ I r)) ⊆ hood Λ I r := by
  intro x h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  exact not_not.mp fun t => v (mem_union_right _ (mem_sdiff.mpr ⟨u,t⟩))

end Double
end Gibbs
