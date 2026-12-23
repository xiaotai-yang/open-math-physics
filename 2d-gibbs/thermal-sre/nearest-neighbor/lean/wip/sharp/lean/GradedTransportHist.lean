import GibbsDepth.GradedTransportAux

/-!
# Graded transport: the concrete objects, and the kept terms as clusters (Sections 17.5 and 18.7)

The objects of the graded transport on one patch, with all numbers of the levels fixed:
* `newCoef`, `xiS`: the coefficients of the graded new densities, and the product input as a series;
* `s8`, `wlen`, `lvlR`, `lvlN`: the numbers of the levels (`θ j = j ⌈X^(1/8)⌉`, clearing radii
  `X/4 + 5 C j ⌈X^(1/8)⌉`);
* `keptS`: the kept part `B(z)` of the transport, and `omegaS`, the corrected density
  `Ω(z) = Re((1 + B(z)) Ξ(z))`.
-/

noncomputable section
open Matrix Finset PowerSeries
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace GradedTransport
open Transport ProductLaws

section Objects
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*}

/-! ### The numbers of the levels -/

/-- `⌈X^(1/8)⌉`, at least one. -/
def s8 (X : ℕ) : ℕ := max 1 ⌈(X : ℝ) ^ (1 / 8 : ℝ)⌉₊

/-- The largest length of a gate of degree at most `d`. -/
def wlen (X d : ℕ) : ℕ := max (s8 X) d

/-- The clearing radius of the level `j`. -/
def lvlR (C : ℝ) (X j : ℕ) : ℝ := X / 4 + j * (5 * C * s8 X)

/-- The number of levels for the order `n₀`. -/
def lvlN (X n₀ : ℕ) : ℕ := n₀ / s8 X + 1

/-! ### The input and the kept part -/

/-- The coefficients of the graded new density at the site `x`: `P`, `0`, `τ' - P`, `σ' H_z` off the
storage sites, and `1/q` on the storage sites. -/
def newCoef (U I : Finset V) (v : V → Fin q) (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ)
    (z : I → Fin q × Fin q) (x : V) (n : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ U then (if n = 0 then (q : ℂ)⁻¹ • 1 else 0) else
    if h : x ∈ I then
      (if n = 0 then pureP v x else if n = 2 then τ' x - pureP v x else
        if n = 3 then (σ' : ℂ) • simplex (z ⟨x, h⟩) else 0)
    else if n = 0 then 1 else 0

/-- The product input on `I` as a power series. -/
def xiS (U I : Finset V) (v : V → Fin q) (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ)
    (z : I → Fin q × Fin q) : (Op V q)⟦X⟧ :=
  prodS (fun x => siteS x (newCoef U I v τ' σ' z x)) I.toList

variable [NeZero q]

/-- **The kept part** `B(z)` of the transport of `A₀ = F⁻¹ F₋ - 1`, with the fixed numbers. -/
def keptS (C : ℝ) (dist : V → V → ℕ) (X : ℕ) (gate : E → Gate V q) (len : E → ℕ) (l : List E)
    (mark : E → Prop) [DecidablePred mark] (D U I : Finset V) (v : V → Fin q)
    (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ) (n₀ : ℕ) (z : I → Fin q × Fin q) : (Op V q)⟦X⟧ :=
  kept (gramInvS gate (deg X len) l)
    (fun x => gramS gate (deg X len) (l.filter fun e => decide (x ∉ (gate e).supp)))
    (fun x => siteS x (newCoef U I v τ' σ' z x))
    (fun j => (I.filter fun y => depth dist D X y < lvlR C X j).toList) (fun j => j * s8 X) n₀
    (gramInvS gate (deg X len) l * gramS gate (deg X len) (l.filter fun e => decide (¬ mark e)) - 1)
    (lvlN X n₀)

/-- The corrected density before the Hermitian part, `(1 + B(z)) Ξ(z)`. -/
def omegaPre (C : ℝ) (dist : V → V → ℕ) (X : ℕ) (gate : E → Gate V q) (len : E → ℕ) (l : List E)
    (mark : E → Prop) [DecidablePred mark] (D U I : Finset V) (v : V → Fin q)
    (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ) (n₀ : ℕ) (z : I → Fin q × Fin q) : (Op V q)⟦X⟧ :=
  (1 + keptS C dist X gate len l mark D U I v τ' σ' n₀ z) * xiS U I v τ' σ' z

/-- **The corrected density** `Ω(z) = Re((1 + B(z)) Ξ(z))`, as a power series. -/
def omegaS (C : ℝ) (dist : V → V → ℕ) (X : ℕ) (gate : E → Gate V q) (len : E → ℕ) (l : List E)
    (mark : E → Prop) [DecidablePred mark] (D U I : Finset V) (v : V → Fin q)
    (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ) (n₀ : ℕ) (z : I → Fin q × Fin q) : (Op V q)⟦X⟧ :=
  (1 / 2 : ℂ) • (omegaPre C dist X gate len l mark D U I v τ' σ' n₀ z +
    Graded.adj (omegaPre C dist X gate len l mark D U I v τ' σ' n₀ z))

/-! ### The hypotheses on the patch -/

/-- The hypotheses of `GradedTransportStatement` on the geometry, the gates and the new densities. -/
structure PatchHyp (C c : ℝ) (dist : V → V → ℕ) (X : ℕ) (gate : E → Gate V q) (len : E → ℕ)
    (l : List E) (mark : E → Prop) (D U I : Finset V) (v : V → Fin q)
    (τ' : V → Matrix (Fin q) (Fin q) ℂ) (σ' : ℝ) : Prop where
  one_le_C : 1 ≤ C
  c_pos : 0 < c
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  growth : ∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2
  weak : WeakList dist C c X gate len l
  marked : ∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)
  near_sub : near dist D X ⊆ I
  card_le : (Fintype.card V : ℝ) ≤ C * X ^ 4
  storage : ∀ x ∈ U, x ∈ near dist D ((X : ℝ) / 8) ∨ x ∉ near dist D X
  herm : ∀ x ∈ I, (τ' x).IsHermitian
  trace_eq : ∀ x ∈ I, trace (τ' x) = 1
  close : ∀ x ∈ I, x ∉ U → ‖τ' x - pureP v x‖ ≤ (X : ℝ) ^ (-20 : ℝ)
  sig_nonneg : 0 ≤ σ'
  sig_le : σ' ≤ (X : ℝ) ^ (-20 : ℝ)

end Objects

end GradedTransport
end GibbsDepth
