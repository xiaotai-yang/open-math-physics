import Magnets.Filter.Change
import Magnets.Barrier.Penalty

/-! # Size of the error made by filtering -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Normal
variable (g : Normal D c h R V₀ K ε r M)


def loss (b : ℝ) (M : ℕ) := exp (b*(M:ℝ)^2)
lemma loss_one (p : 0 ≤ b) (M : ℕ) : 1 ≤ loss b M := one_le_exp (by positivity)

include g

lemma local_change (v : W ⊆ axial Q) (p : 0 ≤ b) (ω : State (Bits Λ)) (i : x ∈ Q) :
    excess ω (c.gate W b) (c.gate W (-b)) (R x) ≤
    4*ε*loss b M ^ 2*(1+avg ω (onsiteSum h (patch Q r x))) := by
  let E := crossEdges W (patch Q r x)
  have y : E ⊆ axial Q := (filter_subset _ _).trans v
  have f : (E.card:ℝ) ≤ (M:ℝ)^2 := by
    exact_mod_cast (g.space.edges (show Short 1 W from fun e t => axial_short Q e (v t)) (patch Q r x)).trans
      ((Nat.mul_le_mul_right _ (g.space.at_site Q x)).trans_eq (sq M).symm)
  have u := loss_one p M
  have a := g.local_pos (patch_sub (r:=r) (x:=x))
  have k := (g.relative x i).moved g.small a (c.herm E b) (c.herm E (-b))
    (g.aux_commute y patch_sub _) (g.aux_commute y patch_sub _) (zero_lt_one.trans_le u)
    ((c.contract _ p).trans u) (c.reverse_bound p f) ω
  have l := (abs_le.mp (g.bill ω i)).2
  have z := one_le_pow₀ u (n:=2)
  have t := mul_le_mul_of_nonneg_right z (mul_nonneg (mul_nonneg zero_le_two g.small)
    (add_nonneg zero_le_one (avg_pos ω a)))
  change avg ω _ - avg ω _ ≤ _
  rw [Cells.localize (g.residual x i) patch_sub v b]
  unfold E at k
  linarith only [l,t,(abs_le.mp k).1]

theorem error_upper (v : W ⊆ axial Q) (p : 0 ≤ b) (ω : State (Bits Λ)) :
    excess ω (c.gate W b) (c.gate W (-b)) D.mat ≤
      rate ε M * loss b M ^ 2 * load h ω (hood Q (zone Q W r) r) := by
  rw [g.touch v]
  have z := g.small
  refine (sum_le_sum (fun x i => g.local_change v p ω (hood_sub i))).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (g.total_bill ω (hood_sub (Λ:=Q) (r:=r)
    (X:=W.biUnion ends))) (by positivity)).trans_eq (by unfold rate zone;ring)

end Normal
end Chiral
end Magnets
