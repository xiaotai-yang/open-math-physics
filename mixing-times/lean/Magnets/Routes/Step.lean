import Magnets.Routes.Penalty

/-! # One stage of the routing induction -/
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

variable {R₀ Y₀ : Λ → Finset Λ}

namespace Refinement
variable (p : Refinement c S U₀ G n U₁ R₀)
include p

lemma reduce (h : ∀ x ∈ Q, (c.part x).card ≤ M) (g : Respects S G₀) (t : Reaches U₀ G₀ G)
    (k : 0 < a) (e : 0 ≤ ε) (v : 60*b ≤ ε*a) (y : Stock c G₀ r b A) :
    ∃ B, Step c (live c S) (live c (expand S U₁)) A B r ε ∧
      Stock c (middle (expand S U₁) (children S R₀) G) r (9*b + a^2*(M*2)) B := by
  obtain ⟨L₀,s,q⟩ := p.penalty h r
  obtain ⟨B,w,u⟩ := sprout_step p.top s g (p.reaches g t) k e v y
  refine ⟨_,u,?_⟩
  exact (w.add (q.scale (a^2))).up le_rfl (by rw [abs_of_nonneg (sq_nonneg a)])

end Refinement

lemma Stock.graph (p : Stock c G₀ r b A) (s : ∀ i j, G₀ i j → G₁ i j) : Stock c G₁ r b A := by
  obtain ⟨f,rfl,h⟩ := p
  exact ⟨f,rfl,fun x t => (h x t).weaken s (Subset.refl _)⟩

lemma Bundles.trivial (p : Bundles c S U₀) (l : ∀ i ∈ S, (U₀ i).card ≤ 1)
    (g : Respects S G₀) (t : Reaches U₀ G₀ G) (y : Stock c G₀ r b A) :
    expand S U₀ = S ∧ Stock c G r b A := by
  refine ⟨Subset.antisymm ?_ p.sub,y.graph ?_⟩
  · intro j h
    obtain ⟨i,u,v⟩ := mem_biUnion.mp h
    rwa [card_le_one.mp (l _ u) _ v _ (p.root _ u)]
  intro i j h
  obtain ⟨a,b,_⟩ := g i j h
  obtain ⟨k,u,w,v,r₀⟩ := t i j h
  rwa [card_le_one.mp (l _ a) _ u _ (p.root _ a),card_le_one.mp (l _ b) _ v _ (p.root _ b)] at r₀

lemma choose_amp (b : ℝ) (h : 0 ≤ b) (e : 0 < ε) : ∃ a : ℝ, 0 < a ∧ 60*b ≤ ε*a := by
  refine ⟨60*b/ε+1,by positivity,?_⟩
  rw [mul_add,mul_div_cancel₀ _ e.ne',mul_one]
  linarith

end Chiral
end Magnets
