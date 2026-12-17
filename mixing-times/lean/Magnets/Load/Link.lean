import Magnets.Load.Bank
import Magnets.Load.Product

/-! # A replacement bond between two available ports -/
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

namespace Bank
variable (p : Bank c S U₀ L₁ v₁ H₁ P₁)
include p

lemma local_read (t : i ∈ S) (g : i₁ ∈ U₀ i) (a : Axis) :
    Supported (names (U₀ i)) (turn p.layer.gate (onsite Λ (i₁,a))) := by
  have h := Supported.onsite i₁ (named g) a
  exact (congrArg (Supported (names (U₀ i))) (p.layer.single i t h)).mpr
    (turn_support (u:=v₁ i) (p.decoded _ t).support h)

lemma link (t : i ∈ S) (s : j ∈ S) (k : i ≠ j)
    (g : i₁ ∈ U₀ i) (h : j₁ ∈ U₀ j) (r : P.IsHermitian) (e : P₁ i * P = P)
    (f : P₁ j * P = P) :
    ∃ w : ℝ, |w| ≤ 9 ∧ P * turn p.layer.gate ((w:ℂ) • Lee.dot i₁ j₁) * P =
      P * Lee.dot i j * P := by
  obtain ⟨a,u,d⟩ := p.lift_site t g
  obtain ⟨b,v,l⟩ := p.lift_site s h
  refine ⟨a*b,by rw [abs_mul];nlinarith [abs_nonneg b],?_⟩
  simp only [Lee.dot,map_smul,map_sum,map_mul,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have z := p.apart i t j s k
  have α := p.decoded _ t
  have β := p.decoded _ s
  have y := read_product α.gap.proj β.gap.proj (local_commute α.loc β.loc z) e f r
    (local_commute α.loc ((p.local_read s h x).scale (b:ℂ)) z)
    (local_commute α.loc (Supported.onsite j (named (p.root _ s)) x) z)
    (local_commute β.loc ((p.local_read t g x).scale (a:ℂ)) z.symm)
    (local_commute β.loc (Supported.onsite i (named (p.root _ t)) x) z.symm) (d x) (l x)
  simpa only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul,mul_comm (b:ℂ) (a:ℂ)] using y

end Bank
end Chiral
end Magnets
