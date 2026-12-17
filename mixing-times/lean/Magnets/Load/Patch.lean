import Magnets.Load.Reroute

/-! # An error estimate in terms of the local penalty -/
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

lemma replace (q : I ⊆ Q) (g : Respects S G) (t : Reaches U₀ G G₁)
    (h : P.IsHermitian) (u : ∀ i ∈ S, home c i ∈ I → P₁ i * P = P)
    (l : Bonds G (c.blocks I) b A) :
    ∃ B, Replacement (c.blocks I) G₁ p.layer.gate P b A B := by
  induction l with
  | constant z => exact ⟨_,Replacement.constant _⟩
  | contact i j e m n =>
    obtain ⟨y,x,v⟩ := g _ _ e
    obtain ⟨i',k,j',z,j₀⟩ := t _ _ e
    have a := home_in q m
    have b := home_in q n
    obtain ⟨w,r,d⟩ := p.link y x v k z h (u i y a) (u j x b)
    exact ⟨_,Replacement.single j₀ (p.inside y a (named k)) (p.inside x b (named z)) r d⟩
  | add _ _ a b =>
    obtain ⟨_,s⟩ := a
    obtain ⟨_,j⟩ := b
    exact ⟨_,s.add j⟩
  | scale w _ y =>
    obtain ⟨_,s⟩ := y
    exact ⟨_,s.scale w⟩
  | loosen _ y j =>
    obtain ⟨_,s⟩ := j
    exact ⟨_,s.up y⟩

def fuel (S : Finset Λ) (c : Cells Λ Q) (H : Λ → Op (Bits Λ)) (a : ℝ) :=
  groupAt S (home c) (fun i => (↑(a^2):ℂ) • H i)

lemma patch (g : Respects S G) (t : Reaches U₀ G G₁) (q : I ⊆ Q)
    (a₀ : 0 < a) (o : 0 ≤ ε) (w : 60*b ≤ ε*a)
    (l : Bonds G (c.blocks I) b A) :
    ∃ B, Bonds G₁ (c.blocks I) (9*b) B ∧
      Relative (onsiteSum (fuel S c H₁ a) I) (turn p.layer.gate B-A) ε := by
  obtain ⟨Y,h,u⟩ := p.penalties.window a₀ I
  obtain ⟨B,v⟩ := p.replace q g t h.proj.herm u l
  refine ⟨B,v.cost,h.low ?_ o ?_⟩
  · rw [Matrix.mul_sub,Matrix.sub_mul,v.matchOn,sub_self]
  linarith only [v.size,w]

end Bank
end Chiral
end Magnets
