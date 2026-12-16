import Gibbs.Nonvanishing.Parameters

/-! # Open restrictions of the original interactions and their complex perturbations -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Refinement
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
variable {M : Sample d} {V₀ : Interaction d} {α : ℝ}

lemma Parameters.window (b₀ : Bounds F R J) (i : M ∈ F)
    (p : Parameters d R m n J L α C c) (h : 0 < L) (w : Parent.Movement d R J L)
    (r : RangeOn M.sites V₀ R) (v : Incident M.sites V₀ (Insertion.radius J n)) (z : Site d) :
    Cross.Window M V₀ (hood M.sites {z} (2*n^4)) (hood M.sites {z} (3*n^4))
      (hood M.sites {z} (4*n^4)) R n (n^4) J L (Insertion.radius J n) := by
  have y := p.sizes
  exact ⟨w,h,b₀.range M i,b₀.incident M i,b₀.nonneg,r,v,
    (Insertion.radius_pos b₀.nonneg n).le,hood_sub,hood_mono (by omega),hood_sub,
    double_hood (by omega),double_hood (by omega),
    p.insertions _ _ _ M.herm (b₀.range M i) (b₀.incident M i) r v⟩

lemma core (h : 7*m+R+R ≤ n^4) (Λ : Region d) (z : Site d) :
    hood Λ (boxAt Λ z m) (n^4+R+R) ⊆ hood Λ {z} (2*n^4) :=
  grow_hood (box_sub Λ z m) (by omega)

lemma toll_card (Λ : Region d) (z : Site d) (n : ℕ) :
    toll d n * (hood Λ {z} (4*n^4)).card ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left (each_vol Λ (4*n^4) z) (toll_pos d n).le).trans (toll_vol _ _)

end Gibbs.Nonvanishing
