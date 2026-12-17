import Magnets.Load.Link

/-! # Rerouting an arbitrary sum of bonds on a fixed patch -/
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

variable {U₀ U₁ : Λ → Finset Λ} {L₁ H₁ P₁ : Λ → Op (Bits Λ)}
  {v₁ : Λ → Gate (Bits Λ)} {i₁ j₁ : Λ}

def Reaches (U : Λ → Finset Λ) (G G' : Λ → Λ → Prop) :=
  ∀ i j, G i j → ∃ y ∈ U i, ∃ z ∈ U j, G' y z

structure Replacement (I : Region d) (G : Λ → Λ → Prop) (v : Gate (Bits Λ))
    (P : Op (Bits Λ)) (b : ℝ) (A B : Op (Bits Λ)) : Prop where
  cost : Bonds G I (9*b) B
  size : ‖turn v B - A‖ ≤ 30*b
  matchOn : P * turn v B * P = P * A * P

namespace Replacement
variable {B₁ : Op (Bits Λ)}

lemma constant (z : ℂ) : Replacement I G v P 0 (z • 1) (z • 1) := by
  refine ⟨by rw [mul_zero];exact Bonds.constant _,?_,?_⟩ <;> simp

lemma add (p : Replacement I G v P a A B) (q : Replacement I G v P b F B₁) :
    Replacement I G v P (a+b) (A+F) (B+B₁) := by
  refine ⟨by rw [mul_add];exact p.cost.add q.cost,?_,?_⟩
  · rw [map_add,add_sub_add_comm,mul_add]
    exact (norm_add_le _ _).trans (add_le_add p.size q.size)
  simp only [map_add,Matrix.mul_add,Matrix.add_mul,p.matchOn,q.matchOn]

lemma scale (p : Replacement I G v P b A B) (w : ℝ) :
    Replacement I G v P (|w| * b) ((w:ℂ) • A) ((w:ℂ) • B) := by
  refine ⟨by rw [mul_left_comm];exact p.cost.scale _,?_,?_⟩
  · rw [map_smul,←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      mul_left_comm (30:ℝ)]
    exact mul_le_mul_of_nonneg_left p.size (abs_nonneg _)
  simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,p.matchOn]

lemma up (p : Replacement I G v P a A B) (t : a ≤ b) : Replacement I G v P b A B :=
  ⟨p.cost.loosen (by linarith),p.size.trans (by linarith),p.matchOn⟩

lemma single (e : G i₁ j₁) (g : i₁.val ∈ I) (h : j₁.val ∈ I) (l : |w| ≤ 9)
    (s : P * turn v ((w:ℂ) • Lee.dot i₁ j₁) * P = P * Lee.dot i j * P) :
    Replacement I G v P 1 (Lee.dot i j) ((w:ℂ) • Lee.dot i₁ j₁) := by
  refine ⟨((Bonds.contact _ _ e g h).scale w).loosen (by simpa),?_,s⟩
  refine (norm_sub_le _ _).trans ?_
  rw [turn_norm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul l (dot_bound i₁ j₁) (norm_nonneg _) (by norm_num))
    (dot_bound i j)).trans (by norm_num)

end Replacement
end Chiral
end Magnets
