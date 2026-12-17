import Magnets.Array.Error

/-! # Recombining the dressed terms without a volume factor in the error -/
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


def source (Q : Region d) (D : Site d → Op (Bits Λ)) (V W : Edge d → Op (Bits Λ))
    (δ a : ℝ) := (↑(a^2):ℂ) • series (onsiteSum D Q) (∑ e ∈ axial Q, V e) (∑ e ∈ axial Q, W e) δ

def result (Q : Region d) (C : Edge d → Op (Bits Λ)) (δ a : ℝ) :=
  ((↑(a^2):ℂ)*(δ:ℂ)^3) • ∑ e ∈ axial Q, C e

def shift (Q : Region d) (δ a : ℝ) :=
  (↑(a^2):ℂ)*(δ:ℂ)^2 * ((axial Q).card*(-3/2:ℂ))

lemma exact_sum (D : Site d → Op (Bits Λ)) (V W C : Edge d → Op (Bits Λ))
    (δ a : ℝ) (u : Gate (Bits Λ)) (Q : Region d) :
    turn u (source Q D V W δ a) = shift Q δ a • (1:Op (Bits Λ)) +
      onsiteSum (magnify a D) Q + result Q C δ a +
      onsiteSum (magnify a (difference Q D V W C δ u)) Q := by
  have r : ∑ e ∈ axial Q, price (Λ:=Λ) e =
      ((axial Q).card*(-3/2:ℂ)) • (1:Op (Bits Λ)) := by
    rw [show (fun e : Edge d => price (Λ:=Λ) e) = fun _ => (-3/2:ℂ) • (1:Op (Bits Λ)) from rfl]
    rw [sum_const,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  rw [magnify_sum,magnify_sum,onsiteSum]
  have g : onsiteSum (difference Q D V W C δ u) Q =
      turn u (series (onsiteSum D Q) (∑ e ∈ axial Q, V e) (∑ e ∈ axial Q, W e) δ)
      - onsiteSum D Q - target (∑ e ∈ axial Q, price (Λ:=Λ) e) (∑ e ∈ axial Q, C e) δ := by
    simp only [onsiteSum,difference,Dress.residual,series,target,sum_sub_distrib,
      sum_add_distrib,←Finset.smul_sum,←map_sum]
    have s := sum_shares (Λ:=Λ) Q
    simp only [onsiteSum] at s
    simp only [s]
  rw [g,r,source,map_smul,shift,result,target,smul_sub,smul_sub,smul_add,smul_smul,
    smul_smul,smul_smul]
  simp only [←mul_assoc,onsiteSum]
  abel

end ArrayModel
end Chiral
end Magnets
