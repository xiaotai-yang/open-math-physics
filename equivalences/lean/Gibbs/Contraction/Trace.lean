import Gibbs.Contraction.Theorem
import Gibbs.Interfaces.Trace

/-! # Switching between half diameters, full trace norm, and ordinary boundary tests -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {B C : Exterior H.sites S}
  {i : I ⊆ H.sites} {t : T ⊆ H.sites} {δ : ℝ}

lemma CloseOn.iff_trace :
    CloseOn H B C i δ ↔ CkgGap.trNorm
      ((B.reduced H.energy i).mat - (C.reduced H.energy i).mat) ≤ 2 * δ := by
  constructor
  · intro v
    apply distance_tests
    intro X u k
    rw [Exterior.reduced_mean,Exterior.reduced_mean, mul_comm]
    have g := v X u k
    rwa [Difference,norm_div,Complex.norm_ofNat,div_le_iff₀ zero_lt_two] at g
  · intro v X u k
    have a := (State.tests_iff _ _).mpr v X
    rw [Exterior.reduced_mean,Exterior.reduced_mean] at a
    rw [Difference,norm_div,Complex.norm_ofNat,div_le_iff₀ zero_lt_two,mul_comm δ]
    exact a.trans (mul_le_of_le_one_right (CkgGap.trNorm_nonneg _ |>.trans v) k)

lemma CloseOn.subset (h : CloseOn H B C i δ) (j : T ⊆ I) : CloseOn H B C t δ := by
  intro X a k
  have v := h (localOp j X) (embed_hermitian (localOp j) a) ((localOp_norm j X).trans k)
  rwa [localOp_trans] at v

lemma Diameter.trivial (H : Sample d) (i : I ⊆ H.sites) (S : Region d) :
    Diameter H i S 1 := by
  intro B C X _ k
  have x := (localOp_norm i X).trans k
  rw [Difference,norm_div,Complex.norm_ofNat,div_le_iff₀ zero_lt_two]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((B.value_norm _ _).trans x) ((C.value_norm _ _).trans x)).trans
    (by norm_num)

lemma Diameter.of_boundary (k : InsensitiveAt H I i r δ) (e : 0 ≤ δ) :
    Diameter H i (hood H.sites I r) δ := by
  intro B C X _ h
  have v := mul_le_of_le_one_right e h
  rw [Difference,norm_div,Complex.norm_ofNat,div_le_iff₀ zero_lt_two,mul_two]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (H.target.mean (localOp i X)) _).trans
    (by rw [norm_sub_rev (H.target.mean _)]; exact add_le_add ((k B X).trans v) ((k C X).trans v))

lemma Diameter.boundary (h : Diameter H i (hood H.sites I r) δ) :
    InsensitiveAt H I i r (2 * δ) := by
  intro E X
  have k := (State.tests_iff _ _).mpr
    ((CloseOn.iff_trace.mp (h E (Exterior.none _ _ 0)))) X
  rw [Exterior.reduced_mean,Exterior.reduced_mean,Exterior.none_value] at k
  exact k

lemma Diameter.use (h : Diameter H i U δ) (q : U ⊆ S) (u : S ⊆ H.sites)
    (B C : Exterior H.sites S) : CloseOn H B C i δ :=
  h (B.shrink q u) (C.shrink q u)

end Contraction
end Gibbs
