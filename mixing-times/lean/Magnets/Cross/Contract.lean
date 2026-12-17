import Magnets.Cross.Pair

/-! # Contracting two spokes through the same ancillary singlet -/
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

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

open Tiny.PairVac
namespace Cross
variable {aux : Bool → Λ} {o : Two → Λ} {α β : Axis} {t₁ t₂ : Bool}

lemma reorder (l : Commute P A) (m : Commute P B) (h : Commute F B) :
    P * (A*F * (B*H)) * P = A*B * (P*(F*H)*P) := by
  rw [Matrix.mul_assoc A F,←Matrix.mul_assoc F,h.eq,Matrix.mul_assoc B,
    ←Matrix.mul_assoc A B,←Matrix.mul_assoc P,(l.mul_right m).eq]
  simp only [Matrix.mul_assoc]

namespace Pair
variable (p : Pair aux P)
include p

lemma vanishing (u : far aux i) (t : Bool) : P * Lee.dot i (aux t) * P = 0 := by
  rw [Lee.dot,Finset.mul_sum,Finset.sum_mul]
  refine sum_eq_zero fun a _ => ?_
  rw [←Matrix.mul_assoc,(u.comm p.supp a).eq,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc P,p.first,
    Matrix.mul_zero]

lemma exact (u : far aux i) (v : far aux j) (t s : Bool) :
    P * (Lee.dot i (aux t) * Lee.dot j (aux s)) * P =
      (parity t s:ℂ) • (P * Lee.dot i j * P) := by
  simp only [Lee.dot,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro a _
  have l := u.comm p.supp a
  have g (b : Axis) := v.comm (Supported.onsite (aux t) (in_pair _ t) a) b
  have k (b : Axis) := v.comm p.supp b
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · rw [reorder l (k a) (g a),p.second,if_pos rfl,Matrix.mul_smul,
      (l.mul_right (k a)).eq,Matrix.mul_assoc _ P P,p.proj.sq]
  intro b _ h
  rw [reorder (u.comm p.supp b) (k a) (v.comm (Supported.onsite (aux t) (in_pair _ t) b) a),
    p.second,if_neg h,zero_smul,Matrix.mul_zero]

end Pair
end Cross
end Chiral
end Magnets
