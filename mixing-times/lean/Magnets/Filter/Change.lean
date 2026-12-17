import Magnets.Filter.Localization

/-! # Isolating the residual terms in the entropy estimate -/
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


omit [Nonempty Λ] in
lemma excess_add (ω : State (Bits Λ)) (F G A B : Op (Bits Λ)) :
    excess ω F G (A+B) = excess ω F G A + excess ω F G B := by
  simp only [excess,Matrix.mul_add,Matrix.add_mul,State.mean_add,Complex.add_re];ring

omit [Nonempty Λ] in
lemma excess_sum (ω : State (Bits Λ)) (F G : Op (Bits Λ))
    (R : Site d → Op (Bits Λ)) (Q : Region d) :
    excess ω F G (onsiteSum R Q) = ∑ x ∈ Q, excess ω F G (R x) := by
  change avg ω _ - avg ω _ = _
  rw [onsiteSum,Finset.mul_sum,Finset.sum_mul,avg_sum,avg_sum,←sum_sub_distrib]
  rfl

lemma excess_zero (w : Commute A (c.gate W b)) (ω : State (Bits Λ)) :
    excess ω (c.gate W b) (c.gate W (-b)) A = 0 := by
  rw [excess,←w.eq,Matrix.mul_assoc,c.gate_inv,Matrix.mul_one,sub_self]

lemma pair_commute (c : Cells Λ Q) (e : Edge d) (W : Finset (Edge d)) (b : ℝ) :
    Commute (c.pair e) (c.gate W b) := by
  show _ * _ = _ * _
  rw [c.pair_diag,Cells.gate,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1;funext;exact mul_comm _ _

lemma reference_commute (c : Cells Λ Q) (K : ℝ) (W : Finset (Edge d)) (b : ℝ) :
    Commute (reference c K) (c.gate W b) :=
  (Commute.sum_left _ _ _ (fun _ _ => pair_commute _ _ _ _)).smul_left _

namespace Normal
variable (g : Normal D c h R V₀ K ε r M)
include g

lemma aux_commute (v : W ⊆ axial Q) (i : I ⊆ Q) (b : ℝ) :
    Commute (onsiteSum h I) (c.gate W b) :=
  Commute.sum_left _ _ _ (fun _ t => Cells.commutes (g.aux _ (i t)) v
    (fun _ k _ u m => (mem_sdiff.mp m).2
      (mem_image_of_mem c.key (axial_internal Q _ (v k) u))) b)

lemma exterior_commute (v : W ⊆ axial Q) (b : ℝ) : Commute V₀ (c.gate W b) :=
  Cells.commutes g.out v (fun _ k _ u m => (mem_sdiff.mp m).2
    (c.pins_sub (mem_image_of_mem c.key (axial_internal Q _ (v k) u)))) b

lemma touch (v : W ⊆ axial Q) (b : ℝ) (ω : State (Bits Λ)) :
    excess ω (c.gate W b) (c.gate W (-b)) D.mat =
    ∑ x ∈ zone Q W r, excess ω (c.gate W b) (c.gate W (-b)) (R x) := by
  rw [g.eq,excess_add,excess_add,excess_add,excess_zero (g.exterior_commute v b),
    excess_zero (g.aux_commute v (Subset.refl Q) b),excess_zero (reference_commute c K W b),
    zero_add,zero_add,zero_add,excess_sum]
  symm
  refine sum_subset hood_sub fun x t u => excess_zero ?_ _
  exact Cells.gate_away (g.residual x t) patch_sub v (fun _ k => misses_zone u t k) b

end Normal
end Chiral
end Magnets
