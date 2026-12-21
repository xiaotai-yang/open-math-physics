import JointAreaLaws.Cells.Realize

/-! Replace a collection of weak two-site interactions by independent
Ising paths. The path lengths and all geometric data are chosen before
the control decomposition. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

abbrev Links (I : Type) (d : ℕ) := I × Piece d

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {D d k : ℕ} {Λ : Box D d} {e : X ≃ Λ.Config}
  {K : Energy X} {leftEnd rightEnd : I → Λ.Point} {f : Λ.Point → ℝ} {w : I → ℝ}

structure Board (e : X ≃ Λ.Config) (K : Energy X)
    (leftEnd rightEnd : I → Λ.Point) (f : Λ.Point → ℝ) (w : I → ℝ) where
  base : Op X
  direct : Supply e base f
  term : I → Op X
  total : K.mat = base + ∑ i,term i
  distinct : ∀ i,leftEnd i ≠ rightEnd i
  adjoint : ∀ i,(term i).IsHermitian
  support : ∀ i,Acts e {leftEnd i,rightEnd i} (term i)
  bound : ∀ i,‖term i‖ ≤ w i

namespace Board
variable (C : Board e K leftEnd rightEnd f w) (n : Links I d → ℕ) (t : ℝ)

def parts (i : I) := Classical.choice (exists_pieces e (C.distinct i) (C.adjoint i) (C.support i))

def network : Network (Links I d) X where
  n := n
  F j := (C.parts j.1).F j.2
  w j := (C.parts j.1).w j.2/t
  base := C.base

omit [DecidableEq I] in
theorem virtual_eq (ht : 0 < t) : K.mat = (C.network n t).virtual t := by
  rw [Network.virtual,Fintype.sum_prod_type,C.total]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← (C.parts i).total]
  refine sum_congr rfl fun j _ => ?_
  simp only [network,Ends.target,Complex.ofReal_div,smul_smul]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]

omit [DecidableEq I] in
theorem weight_bound (ht : 0 < t) (j : Links I d) :
    t*|(C.network n t).w j| ≤ w j.1 := by
  rw [network,abs_div,abs_of_pos ht,mul_div_cancel₀ _ ht.ne']
  exact ((C.parts _).bound _).trans (C.bound _)

variable {n t} (P : Paths Λ n k) {ε a g u B : ℝ} {p : I → ℝ}

def connects (P : Paths Λ n k) (A B : I → Λ.Point) :=
  (∀ j,P.head j = A j.1) ∧ (∀ j,P.tail j = B j.1)

omit [DecidableEq I] in
theorem aligned (h : connects P leftEnd rightEnd) :
    Paths.aligned e (C.network n t) P := by
  intro j
  change EndsAt e (P.head j) (P.tail j) _
  rw [h.1,h.2]
  exact (C.parts _).loc _

def admissible (t ε g u : ℝ) (l : ℕ) (w p : ℝ) :=
  (∀ v : ℝ,t*|v| ≤ w → Line.error l v ≤ ε ∧
    t*(|v|+2*Line.coupling l v) ≤ g*p) ∧ pathTax l ε t ≤ u*p

omit [DecidableEq I] in
theorem repeated (p : I → ℝ) (d : ℕ) :
    (∑ j : Links I d,p j.1) = (width d:ℝ) * ∑ i,p i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  simp [Piece]

variable [Nonempty X]

include C in
theorem install (ht : 0 < t) (hε : 0 ≤ ε) (he : ε ≤ 1/4)
    (h : connects P leftEnd rightEnd)
    (h₀ : ∀ z,f z+6*k*t ≤ B)
    (h₁ : ∀ i,f (leftEnd i)+f (rightEnd i) ≤ a*p i)
    (h₂ : ∀ i,w i ≤ a*p i)
    (h₃ : ∀ j,admissible t ε g u (n j) (w j.1) (p j.1)) :
    ∃ (ρ : State (X × Bundle n)) (H : P.site.Local 1 B),
      H.σ = ρ.relabel (P.pack e).symm ∧ ρ.Faithful ∧
        (left ρ).entropy K.gibbs + S (right ρ) ≤
          Paths.fee k ε a g u * (width d * ∑ i,p i) := by
  rw [← repeated]
  have hp (j) := (h₃ j).1 _ (C.weight_bound n t ht j)
  exact Paths.realize e (C.network n t) P K (C.virtual_eq n t ht) ht.le hε he
    (fun j => (hp j).1) (C.aligned P h) C.direct h₀
    (p := fun j => p j.1) (fun j => by
      change f (P.head j) + f (P.tail j) ≤ a * p j.1
      rw [h.1,h.2];exact h₁ _)
    (fun j => (C.weight_bound _ _ ht _).trans (h₂ _)) (fun j => (hp j).2)
    (fun j => (h₃ j).2)

end Board
end JointAreaLaws.Cells
