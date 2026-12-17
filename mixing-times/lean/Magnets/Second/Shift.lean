import Magnets.Load.Collect
import Magnets.Second.Choose

/-! # Turning a small-gate layer changes a sum of exchange bonds by a small amount

At most two gates matter for one exchange, regardless of the size of
the layer. Scalar shifts in the exchange synthesis contribute nothing.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}

variable {loc : ι → Site d} {W₀ : ι → Op (Bits Λ)}

variable {G : Λ → Λ → Prop} {m δ : ℝ}

namespace Layer
variable (p : Layer S D₀ v₀)
include p

lemma site_change (s : ∀ i ∈ S, ‖(v₀ i).val-1‖ ≤ m) (o : 0 ≤ m) (k : Λ) (α : Axis) :
    ‖turn p.gate (onsite Λ (k,α)) - onsite Λ (k,α)‖ ≤ 2*m := by
  by_cases g : k.val ∈ S.biUnion D₀
  · obtain ⟨j,t,u⟩ := mem_biUnion.mp g
    rw [p.single j t (Supported.onsite _ u _)]
    exact (Dress.norm_turn_sub _ _).trans (by rw [onsite_norm,mul_one];gcongr;exact s _ t)
  rw [p.outside (Supported.onsite k (mem_singleton_self _) α)
    (fun _ h => disjoint_singleton_right.mpr fun a => g (mem_biUnion.mpr ⟨_,h,a⟩)),
    sub_self,norm_zero]
  positivity

lemma product_change (u : ‖A‖ = 1) (v : ‖B‖ = 1)
    (s : ‖turn p.gate A - A‖ ≤ 2*m) (t : ‖turn p.gate B - B‖ ≤ 2*m) :
    ‖turn p.gate (A*B) - A*B‖ ≤ 4*m := by
  rw [map_mul,show turn p.gate A * turn p.gate B - A*B =
    (turn p.gate A-A)*turn p.gate B + A*(turn p.gate B-B) by
      rw [Matrix.sub_mul,Matrix.mul_sub];abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [turn_norm,u,v,mul_one,one_mul]
  linarith

lemma dot_change (s : ∀ i ∈ S, ‖(v₀ i).val-1‖ ≤ m) (o : 0 ≤ m) (k l : Λ) :
    ‖turn p.gate (Lee.dot k l) - Lee.dot k l‖ ≤ 12*m := by
  rw [Lee.dot,map_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ =>
    p.product_change (onsite_norm ..) (onsite_norm ..) (p.site_change s o k x)
      (p.site_change s o l x))).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Axis = 3 by rfl]
  push_cast;linarith

lemma bonds_change (s : ∀ i ∈ S, ‖(v₀ i).val-1‖ ≤ m) (o : 0 ≤ m)
    (k : Bonds G I b A) : ‖turn p.gate A-A‖ ≤ (12*m)*b := by
  induction k with
  | constant z => simp
  | contact i j _ _ _ => rw [mul_one];exact p.dot_change s o _ _
  | add _ _ h l =>
    rw [map_add,add_sub_add_comm,mul_add]
    exact Dress.norm_plus h l
  | scale w _ h =>
    rw [map_smul,←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm (12*m)]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  | loosen _ v h => exact h.trans (mul_le_mul_of_nonneg_left v (by positivity))

end Layer
end Chiral
end Magnets
