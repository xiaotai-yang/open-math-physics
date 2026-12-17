import Magnets.Cut.Spatial

/-! # One spatial contraction by interpolation through the cut -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}
variable {n N c : ℕ} {a : Aligned D R J E j s}

def loss (J δ : ℝ) (L : ℕ) := (2*(L:ℝ)+1)^4 * (J*(22*δ))

lemma Aligned.control (p : Aligned D R J E j s)
    (g : 0 < δ) (k : δ ≤ 1) (l : 0 < b)
    (base : distanceBound R J N (δ^2)) (old : distanceBound R J n b)
    (dist : ¬ Near (n+(N+R+R)) x.val y.val) (q : r ∈ Set.Icc (0:ℝ) 1) :
    Controlled (path Λ E j (ball x.val (N+R)) r) s x y (p.drift (ball x.val (N+R)))
      (loss J δ (N+R+R)*b) := by
  have a := p.along (ball x.val (N+R)) q
  have m := p.nonneg
  intro u v t hu hv ht e
  rw [Aligned.drift,response_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ crossing E (ball x.val (N+R)), J * (22*δ*b) := by
      refine sum_le_sum fun f hf => ?_
      rw [response_scale,abs_mul,abs_neg]
      have c := ring_edge (mem_crossing.mp hf) (p.short _ f.property)
      exact mul_le_mul (p.bound f f.property)
        (a.response g k l (old a x y (fun o => dist (o.mono (by omega))))
          (base a x (p.left f) c.1) (base a x (p.right f) c.2.1)
          (old a y (p.left f) (remaining dist c.2.2.1))
          (old a y (p.right f) (remaining dist c.2.2.2)) hu hv ht e)
        (abs_nonneg _) m
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,loss,mul_assoc _ (J*_ : ℝ),mul_assoc J]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast crossing_count p.short x.val N

theorem step_bound (g : 0 < δ) (k : δ ≤ 1) (l : 0 < b)
    (base : distanceBound R J N (δ^2)) (old : distanceBound R J n b)
    (v : loss J δ (N+R+R) ≤ 1/2) : distanceBound R J (n+(N+R+R)) (b*(1/2)) := by
  intro Λ D E j s p x y dist t ht
  let S := ball x.val (N+R)
  have i : x.val ∈ S := mem_ball.mpr (near_self _ _)
  have m : y.val ∉ S := fun q => dist ((mem_ball.mp q).mono (by omega))
  have h := comparison (path Λ E j S) (fun _ q => p.affine S q)
    (fun _ q => fixed_mat (p.along S q).toIsotropic)
    (fun _ q => p.control g k l base old dist q) t ht
  rw [corr_same (p.end_mat S),p.start i m ht,sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_right v l.le).trans_eq (mul_comm _ _))

end Magnets.Lee
