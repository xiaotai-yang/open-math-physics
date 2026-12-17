import Magnets.PairVac.Correlation
import Magnets.Stock.Placement

/-! # A singlet on two specified sites of the lattice -/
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

def ends (aux : Bool → Λ) : Region d := {(aux false).val,(aux true).val}
def far (aux : Bool → Λ) (i : Λ) := i.val ∉ ends aux
def ground (aux : Bool → Λ) : Op (Bits Λ) :=
  (1/4:ℂ) • (1 - Lee.dot (aux false) (aux true))

structure Pair (aux : Bool → Λ) (P : Op (Bits Λ)) : Prop where
  supp : Supported (ends aux) P
  proj : Projection P
  real : Lee.Plain P
  ne : P ≠ 0
  first : ∀ t a, P * onsite Λ (aux t,a) * P = 0
  second : ∀ t s a b, P * (onsite Λ (aux t,a) * onsite Λ (aux s,b)) * P =
    (if a=b then (parity t s:ℂ) else 0) • P

lemma singlet (t : Function.Injective aux) : Pair aux (ground aux) := by
  obtain ⟨f,q,r⟩ := double_port aux t
  have e : f PairVac.singlet = ground aux := by
    rw [singlet_eq,map_smul,map_sub,map_one]
    simp only [couple,map_sum,map_mul,r]
    rfl
  rw [←e]
  refine ⟨q.localize _,proj.embed _,q.real real,embed_ne _ nonzero,?_,?_⟩
  · intro i a
    have h := congrArg f (no_signal i a)
    rw [map_mul,map_mul,r,map_zero] at h
    exact h
  intro i k a b
  have h := congrArg f (signal i k a b)
  rw [map_mul,map_mul,map_mul,r,r,map_smul] at h
  exact h

lemma in_pair (aux : Bool → Λ) (t : Bool) : (aux t).val ∈ ends aux := by
  cases t <;> simp [ends]

lemma far.comm (h : far aux i) (q : Supported (ends aux) A) (a : Axis) :
    Commute A (onsite Λ (i,a)) :=
  local_commute q (Supported.onsite _ (mem_singleton_self _) _) (disjoint_singleton_right.mpr h)

lemma dot_self (i : Λ) : Lee.dot i i = (3:ℂ) • 1 := by
  have k (a : Axis) : onsite Λ (i,a) * onsite Λ (i,a) = 1 := by
    unfold onsite
    rw [←map_mul,pauli_square,map_one]
  simp only [Lee.dot,k,sum_const,card_univ,Axis,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℂ]
  norm_num

end Cross
end Chiral
end Magnets
