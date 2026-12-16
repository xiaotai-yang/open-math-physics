import Gibbs.CompactChange.Physical

/-! # The same exterior in the canonical purification -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma empty_equal {ρ σ : State (Bits A × Bits A)} (h : A = ∅) : Within ρ σ 0 := by
  subst A
  apply tensor_states
  intro X Y
  obtain ⟨u,rfl⟩ := (Supported.full X).scalar
  obtain ⟨v,rfl⟩ := (Supported.full Y).scalar
  rw [smul_kronecker,kronecker_smul,one_kronecker_one]
  simp

lemma double_far (b : Bounds F R J) (v : H ∈ F) (a : A ⊆ Q) (q : Q ⊆ S)
    (z : S ⊆ H.sites) (g : hood H.sites A s ⊆ Q) (E : Exterior H.sites S)
    (h : Within (physical H E (q.trans z)) (H.target.onAlgebra (localOp (q.trans z))) δ) :
    let i := a.trans (q.trans z)
    Within (doubled (E.energy H.energy).gibbs (view E.m i)) (doubled H.target (localOp i))
      (2 * cost H A R J s + 2 * sqrt δ) := by
  intro i
  rcases A.eq_empty_or_nonempty with p|p
  · have c := windowConstant_pos d R b.nonneg
    exact (empty_equal p).relax (by unfold cost cutMass;positivity)
  have k : windowGap (E.energy H.energy).gibbs (localOp a) (view E.m (q.trans z)) ≤
      cost H A R J s := b.bath_window v a _ p g (E.shrink q z)
  have x := Double.compare k (plain_window b v a (q.trans z) p g) h
  rw [view_trans,local_comp] at x
  exact x.relax (by linarith)

def change (H : Sample d) (I : Region d) (s : ℕ) (δ : ℝ) :=
  ∀ E : Exterior H.sites (H.sites \ I),
    let i : H.sites \ hood H.sites I (3*s) ⊆ H.sites := sdiff_subset
    Within (doubled (E.energy H.energy).gibbs (view E.m i)) (doubled H.target (localOp i)) δ

lemma outer_double (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ H.sites) (x : I.Nonempty)
    (y : Small I (a*s)) (p : 0 ≤ δ) (w : BoundaryAt F (a+4) s δ) :
    change H I s (2 * cost H (hood H.sites I (3*s)) R J s +
      2 * sqrt (2*(δ+predict_cost H I R J s))) := by
  intro E
  have u : hood H.sites I (2*s) ⊆ hood H.sites I (3*s) := hood_mono (by omega)
  have m := double_far b v (complement u) (complement (sub_hood i)) sdiff_subset
    (far_buffer (by omega : 2*s+s ≤ 3*s)) E (outer_physical b v i x y p w E)
  simp only [cost,outer_cut hood_sub] at m
  exact m

end CompactChange
end Gibbs
