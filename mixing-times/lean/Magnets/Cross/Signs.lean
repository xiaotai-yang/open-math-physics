import Magnets.Cross.Contract

/-! # Four terminals ordered west, south, east, north

The induced exchanges across opposite terminals have positive sign.
The other four exchanges lie along the sides of the terminal cycle.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {τ₀ : Site d → Bool}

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

def spokes (o : Two → Λ) (aux : Bool → Λ) :=
  (Lee.dot (o a₀) (aux false) + Lee.dot (o a₁) (aux false)) +
  (Lee.dot (o a₂) (aux true) + Lee.dot (o a₃) (aux true))

def sides (o : Two → Λ) :=
  (Lee.dot (o a₀) (o a₁) + Lee.dot (o a₂) (o a₃)) -
  (Lee.dot (o a₀) (o a₃) + Lee.dot (o a₁) (o a₂))

def through (o : Two → Λ) := Lee.dot (o a₀) (o a₂) + Lee.dot (o a₁) (o a₃)

def effect (o : Two → Λ) : Op (Bits Λ) :=
  (-12:ℂ) • 1 + (2:ℂ) • (through o - sides o)

namespace Pair
variable (p : Pair aux P)
include p

lemma first_all (h : ∀ i, far aux (o i)) :
    P*spokes o aux*P=0 := by
  simp only [spokes,Matrix.mul_add,Matrix.add_mul,p.vanishing (h _),add_zero]

set_option maxHeartbeats 500000 in
lemma second_all (h : ∀ i, far aux (o i)) :
    P*(-(spokes o aux * spokes o aux))*P = P * effect o * P := by
  simp only [spokes,Matrix.mul_neg,Matrix.neg_mul,Matrix.add_mul,Matrix.mul_add,
    p.exact (h _) (h _),dot_self]
  rw [dot_symm (o a₁) (o a₀),dot_symm (o a₂) (o a₀),dot_symm (o a₃) (o a₀),
    dot_symm (o a₂) (o a₁),dot_symm (o a₃) (o a₁),dot_symm (o a₃) (o a₂)]
  simp only [effect,sides,through,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,parity]
  norm_num
  module

end Pair

def force (o : Two → Λ) (aux : Bool → Λ) (h : ℝ) := (h:ℂ) • spokes o aux
def induced (o : Two → Λ) (h : ℝ) := (↑(h^2):ℂ) • effect o

lemma interaction (p : Pair aux P) (l : ∀ i, far aux (o i)) (h : ℝ) :
    P*(-(force o aux h * force o aux h))*P = P * induced o h * P := by
  rw [force,induced,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←sq,←Complex.ofReal_pow,
    ←smul_neg,Matrix.mul_smul,Matrix.smul_mul,p.second_all l,Matrix.mul_smul,Matrix.smul_mul]

end Cross
end Chiral
end Magnets
