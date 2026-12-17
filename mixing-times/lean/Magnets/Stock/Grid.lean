import Magnets.Stock.Group
import Magnets.Replica.Clusters

/-! # Exchange on a subset of the physical grid -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open AxisOrder
variable [Nonempty Λ] {w₀ w₁ : Edge d → ℝ} {z₀ : ℂ}

def Adjacent (i j : Λ) :=
  (∃ a, j.val = step i.val a) ∨ ∃ a, i.val = step j.val a

omit [Nonempty Λ] in
lemma Adjacent.flip (h : Adjacent i j) : Adjacent j i := Or.symm h

def coupling (Λ : Region d) [Nonempty Λ] (e : Edge d) : Op (Bits Λ) :=
  Lee.dot (pt Λ e.1) (pt Λ e.2)

def net (Λ : Region d) [Nonempty Λ] (E : Finset (Edge d)) (w : Edge d → ℝ) :=
  ∑ e ∈ E, (w e:ℂ) • coupling Λ e

lemma net_plain (Λ : Region d) [Nonempty Λ] (E : Finset (Edge d)) (w : Edge d → ℝ) :
    Lee.Plain (net Λ E w) :=
  Lee.Plain.sum _ fun _ _ => (Lee.plain_dot _ _).scale _

lemma net_local (q : I ⊆ Λ) (t : Internal I E) : Supported I (net Λ E w₀) := by
  refine local_sum fun e i => Supported.scale (dot_local ?_ ?_) _
  · rw [pt_val (q (t _ i (left_in _)))]
    exact t _ i (left_in _)
  rw [pt_val (q (t _ i (right_in _)))]
  exact t _ i (right_in _)

lemma net_bound (v : ∀ e ∈ E, |w₀ e| ≤ b) :
    ‖net Λ E w₀‖ ≤ E.card * (b*3) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e m => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (v _ m) (dot_bound _ _) (norm_nonneg _) ((abs_nonneg _).trans (v _ m))

lemma net_plus (Λ : Region d) [Nonempty Λ] (E : Finset (Edge d)) (f g : Edge d → ℝ) :
    net Λ E (f+g) = net Λ E f + net Λ E g := by
  simp only [net, Pi.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib]

lemma net_scale (Λ : Region d) [Nonempty Λ] (E : Finset (Edge d))
    (x : ℝ) (f : Edge d → ℝ) :
    net Λ E (x • f) = (x:ℂ) • net Λ E f := by
  simp only [net, Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,smul_smul,Finset.smul_sum]

lemma raw {Λ : Region 2} [Nonempty Λ] {E : Finset (Edge 2)}
    (q : IsCube Λ) (i : Internal Λ E) (β : ℝ) (j : Edge 2 → ℝ) :
    (heisenberg q E β j).energy.mat = net Λ E (fun e => β*j e/4) := by
  rw [Sample.energy_mat]
  change total Λ (exchange E (isotropic β j) + field Λ 0) = _
  rw [Lee.field_off,add_zero,exchange_sum]
  refine sum_congr rfl fun e t => ?_
  rw [Assembly.inside (i _ t) (ends_nonempty _)]
  simp only [pairTerm,two,isotropic,map_sum,map_smul,map_mul,Ward.raise_site,coupling,Lee.dot,
    pt_mem (i e t (left_in _)),pt_mem (i e t (right_in _)),Finset.smul_sum]
  rfl

end Chiral
end Magnets
