import Magnets.Stock.Placement

/-! # Uniform strength of the exchange implementation -/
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


def initialCost (d : ℕ) (δ a : ℝ) :=
  |a^2| * (2 + |δ| * (AxisOrder.degreeBound d * (|(1/16:ℝ)| * fee coeffV)) +
    |δ^2| * (AxisOrder.degreeBound d * (|(1/32:ℝ)| * fee coeffW)))

lemma initial_nn (d : ℕ) (δ a : ℝ) : 0 ≤ initialCost d δ a := by
  have p := fee_nn coeffV
  have q := fee_nn coeffW
  unfold initialCost
  positivity

lemma Layout.source (p : Layout c S G p₀) (l : Core.Physical c (live c S) F₀)
    (q : ∀ x ∈ Q, QuadPort (p₀ x) (F₀ x)) (δ a : ℝ) :
    Stock c G 1 (initialCost d δ a) (Core.cubeSource Q F₀ δ a) := by
  have g := (((p.cores q).add ((p.transfers l q coeffV (1/16)).scale δ)).add
    ((p.transfers l q coeffW (1/32)).scale (δ^2))).scale (a^2)
  simpa only [initialCost,Core.cubeSource,ArrayModel.source,Dress.series,first,second,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using g

theorem initial (d : ℕ) (k : 0 < K) (e : 0 < ε) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {Q Λ : Region d} [Nonempty Λ] {c : Cells Λ Q}
      {S : Finset Λ} {G : Λ → Λ → Prop} {p₀ : Site d → Two → Λ},
      Q.Nonempty → Layout c S G p₀ →
      ∃ A : Op (Bits Λ), Step c c.pins (live c S) (model c K) A (ArrayModel.rangeCap d) ε ∧
        Stock c G 1 b A := by
  obtain ⟨δ,a,h⟩ := Core.tune d k e
  refine ⟨_,initial_nn d δ a,?_⟩
  intro Q Λ l c S G p₀ i p
  obtain ⟨F,l,q⟩ := p.ports i
  exact ⟨_,l.step h,p.source l q δ a⟩

end Chiral
end Magnets
