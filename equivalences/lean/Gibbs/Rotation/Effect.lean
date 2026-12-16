import Gibbs.Rotation.Positivity

/-! # An arbitrary positive local test after the correction -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

open Contraction
variable {past : Site d → Region d}

lemma cross_test (v : Vacuum D) (j : Local D i A) :
    Off v Λ I (pass v Λ I*A*miss v Λ I) := by
  have p := pass_proj v Λ I
  refine ⟨i,((pass_local v i).mul j).mul (miss_local v i),?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p.sq]
  · rw [Matrix.mul_assoc,pass_miss v Λ (Subset.refl I),mul_zero]

lemma local_pure (v : Vacuum D) (j : Local D i A) :
    pass v Λ I*A*pass v Λ I = (v.state Λ).mean A • pass v Λ I := by
  obtain ⟨X,rfl⟩ := j
  rw [pass_at v i]
  exact pure_value (v.pure _) (v.read i) X

lemma corrected_loss (a : Run D Λ z b (2*δ) P U) (i : I ⊆ Λ) (x : 0 < z)
    (s : 0 ≤ δ) (k : Small I (M*z))
    (l : v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ δ^2) :
    wt (adjusted a.unit ρ) (miss v Λ I) ≤ δ^2 + 4 * count d M * δ := by
  have g := a.changes (miss_local v i) x k (by positivity)
  have p := (Complex.re_le_norm _).trans ((ρ.mean_bound _).trans g)
  rw [State.mean_diff,Complex.sub_re] at p
  have f := (wt_mono v ρ (sub_hood (r := 6*z) i)).trans ((wt_loss _ _ hood_sub).le.trans l)
  have j := mul_le_of_le_one_right (show 0 ≤ (count d M:ℝ)*(2*(2*δ)) by positivity)
    (miss_proj v Λ I).bound
  unfold wt at f ⊢
  rw [after]
  linarith

lemma corrected_test (t : Assigned v Λ z past)
    (a : Run D Λ z (field v ρ z past) (2*δ) (Λ.image (index z)) U)
    (x : 0 < z) (s : 0 ≤ δ) (j : Local D i A) (k : Small I (M*z))
    (l : v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ δ^2)
    (e : pairError v ρ z I (η^2)) (r : 0 ≤ η)
    (y : δ^2 + 4 * count d M * δ ≤ 1/2)
    (f : Effect A) (q : wt (adjusted a.unit ρ) A ≤ ε) :
    wt (v.state Λ) A ≤ 4*ε + 16*(colCost d M * (δ^2+η))^2 :=
  effect_bound (pass_proj _ _ _) f (local_pure v j)
    ((corrected_loss a i x s k l).trans y) q
    (cancelled t a x s (cross_test v j) k l e r)
    (mul_nonneg (col_pos _ _).le (add_nonneg (sq_nonneg _) r))

end Rotation
end Gibbs
