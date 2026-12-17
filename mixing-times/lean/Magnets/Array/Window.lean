import Magnets.Array.Leaf

/-! # Local sums of edges visible from a single cell -/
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

variable {T₁ T₂ T₃ : Edge d → Op (Bits Λ)}


def halfSum (E : Finset (Edge d)) (T : Edge d → Op (Bits Λ)) :=
  (1/2:ℂ) • (∑ e ∈ E, T e)

def share (Q : Region d) (T : Edge d → Op (Bits Λ)) (x : Site d) := halfSum (touch Q x) T

def price (_ : Edge d) : Op (Bits Λ) := (-3/2:ℂ) • (1:Op (Bits Λ))

structure Window (Q : Region d) (x : Site d) (E : Finset (Edge d)) (I : Region d)
    (P : Site d → Op (Bits Λ)) (A : Op (Bits Λ)) : Prop where
  centre : x ∈ I
  subset : I ⊆ Q
  inc : touch Q x ⊆ E
  valid : E ⊆ axial Q
  span : Internal I E
  vac : ∀ y ∈ I, P y * A = A
  self : A.IsHermitian

namespace Window
variable (q : Window Q x E I P A)
include q

lemma here : x ∈ Q := q.subset q.centre

lemma under (k : e ∈ E) : pair P e * A = A := by
  rw [pair,Matrix.mul_assoc,q.vac _ (q.span _ k (right_in _)),
    q.vac _ (q.span _ k (left_in _))]

lemma home (k : e ∈ touch Q x) : ends e ⊆ I := q.span _ (q.inc k)

end Window

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)
variable (q : Window Q x E I P A)
include sys q

lemma fixed : D₁ x * A = 0 := by
  have h := congrArg (fun Z => D₁ x * Z) (q.vac x q.centre)
  dsimp only at h
  rw [←Matrix.mul_assoc,sys.vacuum _ q.here,Matrix.zero_mul] at h
  exact h.symm

lemma act (p : e ∈ E) :
    D₁ x * (V₁ e * A) = if x ∈ ends e then V₁ e * A else 0 := by
  split
  · rename_i y
    rw [←q.under p,←Matrix.mul_assoc (V₁ e),←Matrix.mul_assoc,
      ←Matrix.mul_assoc,sys.excite _ (q.valid p) _ y]
  rename_i y
  have k := other_cell (sys.localD q.here) (sys.first.supp _ (q.valid p)) (q.valid p) q.here y
  rw [←Matrix.mul_assoc,k.eq,Matrix.mul_assoc,sys.fixed q,Matrix.mul_zero]

lemma cancel : D₁ x * halfSum E V₁ * A = share Q V₁ x * A := by
  have e : touch Q x = E.filter fun e => x ∈ ends e :=
    Finset.ext fun e => ⟨fun h => mem_filter.mpr ⟨q.inc h,(touch_iff.mp h).2⟩,
      fun h => touch_iff.mpr ⟨q.valid (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
  rw [share,e,halfSum,halfSum,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul,sum_filter]
  exact congrArg _ (sum_congr rfl fun _ t => sys.act q t)

lemma first_zero (p : Insertion c X P T₁ m) :
    A * share Q T₁ x * A = 0 := by
  rw [share,halfSum,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    sum_eq_zero (fun _ h => sys.single p q.vac q.self (touch_iff.mp h).1 (q.home h)),smul_zero]

end System
end ArrayModel
end Chiral
end Magnets
