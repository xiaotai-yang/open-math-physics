import Magnets.Array.Layers

/-! # Constructing the first-order rotation on each bond -/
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
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

open Dress
variable {u₀ : Edge d → Gate (Bits Λ)}


def derivative (P : Site d → Op (Bits Λ)) (V : Edge d → Op (Bits Λ)) (e : Edge d) :=
  (1/2:ℂ) • (V e * pair P e - (V e * pair P e)ᴴ)

lemma skew (P : Site d → Op (Bits Λ)) (V : Edge d → Op (Bits Λ)) (e : Edge d) :
    (derivative P V e)ᴴ = -derivative P V e := by
  rw [derivative,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
    ←smul_neg,neg_sub]
  simp

def rotation (P : Site d → Op (Bits Λ)) (V : Edge d → Op (Bits Λ)) (δ : ℝ) (e : Edge d) :=
  pulse _ (skew P V e) δ

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)
include sys

lemma derivative_local (i : e ∈ axial Q) :
    Supported (region c X e) (derivative P V₁ e) := by
  have h := (sys.first.supp _ i).mul (sys.pair_local i)
  exact (h.sub (supported_star h)).scale _

lemma derivative_real (i : e ∈ axial Q) : Lee.Plain (derivative P V₁ e) := by
  obtain ⟨a,b⟩ := (mem_axial.mp i).1
  have p := (sys.first.real _ i).mul ((sys.plain _ a).mul (sys.plain _ b))
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    (p.sub p.star).scale (1/2)

lemma derivative_norm (i : e ∈ axial Q) : ‖derivative P V₁ e‖ ≤ m := by
  have h := (trim (sys.pair_proj i) (V₁ e)).trans (sys.first.bound _ i)
  rw [derivative,norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_minus h (norm_adj h)) (norm_nonneg _)).trans_eq
    (by norm_num;ring)

theorem sweep (o : 0 ≤ δ) (l : δ ≤ 1) :
    ∃ u, Sweep c X (derivative P V₁) (axial Q) δ (exp m) (depth d) u :=
  assemble (u₀:=rotation P V₁ δ) sys.sub
    (fun _ i => pulse_support (sys.derivative_local i) _ _)
    (fun _ i => pulse_real _ (sys.derivative_real i) _)
    (fun _ i => pulse_tangent _ (sys.derivative_norm i) o l) o

lemma derivative_vac (q : Window Q x E I P A) (i : e ∈ E) :
    derivative P V₁ e * A = (1/2:ℂ) • (V₁ e * A) := by
  have k := q.valid i
  have y := (sys.pair_proj k).herm
  have h : P e.1 * pair P e = pair P e := by
    rw [pair,←Matrix.mul_assoc,(sys.proj (mem_axial.mp k).1.1).sq]
  have j := double_zero h y (sys.proj (mem_axial.mp k).1.1).herm
    (sys.first.kills e k _ (left_in e))
  have t : pair P e * V₁ e * A = 0 := by
    rw [←q.under i,←Matrix.mul_assoc,j,Matrix.zero_mul]
  rw [derivative,Matrix.smul_mul,Matrix.sub_mul,conjTranspose_mul,y.eq,(sys.first.herm _ k).eq,
    t,sub_zero,Matrix.mul_assoc,q.under i]

lemma approximate (q : Window Q x E I P A) (g : Projection A)
    (y : Tangent v (∑ e ∈ E, derivative P V₁ e) δ b) :
    ‖miss v A (halfSum E V₁) δ‖ ≤ b*δ^2 := by
  apply y.vacuum _ g
  · rw [Matrix.sum_mul,halfSum,Matrix.smul_mul,Matrix.sum_mul,Finset.smul_sum]
    exact sum_congr rfl fun _ p => sys.derivative_vac q p
  rw [conjTranspose_sum,←sum_neg_distrib]
  exact sum_congr rfl fun _ _ => skew _ _ _

end System
end ArrayModel
end Chiral
end Magnets
